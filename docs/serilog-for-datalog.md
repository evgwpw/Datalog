# Подготовка Serilog-логов к рассуждениям в Datalog

> Минимальный набор правок для воркеров `request.dev.rual.ru_ers` (RabbitMQ-консьюмеры:
> `InboxReceiver → InboxCreateRequestAction → KataWorker/FileProcessingInitializerWorker →
> HTTP IKataService → EF Core`), чтобы логи стали пригодны для извлечения фактов и
> построения причинных трасс (`docs/datalog-fact-sources.md`, секция про Serilog/CLEF).
>
> Разбор исходных логов (241 строка, 3 файла) показал: формат — JSON-по-строке, но
> **корреляции нет** (`CorrelationId=null`, `Operation="system"`, нет `TraceId/SpanId/ParentId`
> на всех строках), важные поля закопаны в строковый блоб `Fields` (одинарные кавычки, не JSON),
> исключения не логируются структурно, встречается антипаттерн шаблона-пустышки `{LogState:l}`.
> Причинные деревья (`caused/rootCause`) на таких данных построить нельзя — не из чего.

## Что именно блокирует

| Проблема | Следствие для Datalog |
|---|---|
| `CorrelationId` всегда `null`, нет `TraceId/SpanId/ParentId` | нечем склеить события одной обработки → ни трасс, ни деревьев |
| `Fields` — строка с псевдо-JSON (`{'SourceContext':'...'}`) | `SourceContext/ThreadId` не индексируемы ни Elastic, ни нами |
| нет `Exception` даже на `Error/Fatal` | `rootCause`/why-not по ошибкам не из чего строить |
| `MessageTemplate = "{LogState:l}"` | группировка по шаблону (`@i`) бесполезна; параметры потеряны |

## Минимальный diff (must-do: разблокирует трассы #1)

### 1. Телеметрия: `ActivitySource` + слушатель + формат W3C

Без `ActivityListener` метод `StartActivity` **возвращает `null`** и спаны не создаются — это
главная ловушка. Один раз на старте процесса (`Program.cs`):

```diff
+ using System.Diagnostics;
+
+ internal static class Telemetry
+ {
+     public static readonly ActivitySource Source = new("Rusal.Request.Inbox");
+ }
+
  // в composition root, ДО запуска хоста:
+ Activity.DefaultIdFormat = ActivityIdFormat.W3C;   // traceparent-совместимо
+ Activity.ForceDefaultIdFormat = true;
+ ActivitySource.AddActivityListener(new ActivityListener
+ {
+     ShouldListenTo = _ => true,
+     Sample = (ref ActivityCreationOptions<ActivityContext> _) => ActivitySamplingResult.AllData,
+     SampleUsingParentId = (ref ActivityCreationOptions<string> _) => ActivitySamplingResult.AllData,
+ });
```

> EF Core и `HttpClient` (`System.Net.Http.HttpClient.IKataService.*` уже видно в логах) заводят
> **дочерние** Activity автоматически — как только появился корневой спан и слушатель семплит,
> дерево `message-root → EF → HttpClient` собирается само.

### 2. Энричер: TraceId/SpanId/ParentId в каждое событие

```diff
+ using System.Diagnostics;
+ using Serilog.Core;
+ using Serilog.Events;
+
+ sealed class ActivityEnricher : ILogEventEnricher
+ {
+     public void Enrich(LogEvent e, ILogEventPropertyFactory f)
+     {
+         var a = Activity.Current;
+         if (a is null) return;
+         e.AddPropertyIfAbsent(f.CreateProperty("TraceId", a.TraceId.ToString()));
+         e.AddPropertyIfAbsent(f.CreateProperty("SpanId",  a.SpanId.ToString()));
+         if (a.ParentSpanId != default)
+             e.AddPropertyIfAbsent(f.CreateProperty("ParentId", a.ParentSpanId.ToString()));
+     }
+ }
```

```diff
  Log.Logger = new LoggerConfiguration()
      .Enrich.FromLogContext()
+     .Enrich.With<ActivityEnricher>()
      // ...
      .CreateLogger();
```

### 3. Корневой спан + корреляция на каждое consumed-сообщение

В обработчике консьюмера (там, где начинается обработка одного сообщения):

```diff
  public async Task HandleAsync(InboxMessage msg, CancellationToken ct)
  {
+     using var activity = Telemetry.Source.StartActivity("ProcessInboxRequest");
+     using (LogContext.PushProperty("CorrelationId", msg.Id))   // id сообщения = ключ единицы работы
+     using (LogContext.PushProperty("Operation", "ProcessInboxRequest"))
+     {
+         activity?.SetTag("inbox.id", msg.Id);
          // ... существующая обработка: EF, HttpClient(IKataService), бизнес-логика ...
+     }
  }
```

> Межсервисное дерево (если нужно сшивать с вызывающей стороной): положить `traceparent`
> в заголовки RabbitMQ-сообщения на стороне отправителя и восстановить контекст при приёме
> (`DistributedContextPropagator.Current.ExtractTraceIdAndState` → `new ActivityContext(...)`
> → `StartActivity(..., parentContext)`). Для одного воркера это не обязательно.

### 4. Плоский индексируемый формат (убрать блоб `Fields`)

Переключить файловый sink на CLEF — все свойства уезжают top-level, Elastic-friendly:

```diff
- // текущий кастомный форматтер даёт "Fields":"{'SourceContext':'...'}"
- .WriteTo.File(new JsonFormatter(), "log-....txt")
+ // пакет Serilog.Formatting.Compact
+ .WriteTo.File(new Serilog.Formatting.Compact.CompactJsonFormatter(), "log-....clef")
```

> Если envelope менять нельзя — минимум почините сериализацию `Fields` в **валидный JSON-объект**
> (двойные кавычки, вложенный объект, а не строка), чтобы `SourceContext` стал реальным полем.

## Should-do (дёшево, повышает ценность)

**Структурные исключения** — сейчас `Exception` нет даже на `Error/Fatal`:

```diff
- Log.Error("Failed to process {Queue}", queue);
+ Log.Error(ex, "Failed to process {Queue}", queue);   // @x: тип + стек
```

**Настоящие шаблоны вместо готовых строк** (убирает `{LogState:l}` и `@i`-бесполезность):

```diff
- logger.LogInformation($"Consumer for {queue} queue started on {host} host.");  // интерполяция → строка
+ logger.LogInformation("Consumer for {Queue} queue started on {Host} host.", queue, host);  // параметры-свойства
```

## Что получится на выходе (одна строка CLEF)

```json
{"@t":"2026-09-15T12:39:55.64+03:00","@mt":"Processing inbox {InboxId}","@l":"Information",
 "TraceId":"4bf92f...","SpanId":"00f067...","ParentId":"a1b2c3...",
 "CorrelationId":"INBOX-12345","Operation":"ProcessInboxRequest",
 "SourceContext":"Rusal.Request.InboxExternalWorker.Services.InboxReceiver",
 "ServiceId":"request.dev.rual.ru_ers","InboxId":"INBOX-12345"}
```

## Как это ложится на наши факты

Мост — `@clef`-импортёр по аналогии с `@csv` (newline-JSON → факты); до него годится `jq`:

```
event(Id, Ts, Level, Source, Tmpl).   % Id=SpanId, Source=SourceContext, Tmpl=@mt
prop(EventId, Key, Value).            % TraceId/ParentId/CorrelationId/InboxId/...
```
Разблокирует (из `docs/datalog-fact-sources.md`):
```
caused(E1,E2)   :- prop(E1,"SpanId",S), prop(E2,"ParentId",S).
causedTC(A,B)   :- caused(A,B).
causedTC(A,C)   :- causedTC(A,B), caused(B,C).
rootCause(Err,R):- event(Err,_,"Error",_,_), causedTC(R,Err), not caused(_,R).
```
И гигиенические гейты (сейчас «горят» на всех ошибках — это и есть текущий диагноз):
```
:- event(E,_,"Error",_,_), not prop(E,"CorrelationId",_).   % Error без корреляции
```

## Порядок внедрения

1. Шаги 1–2 (телеметрия + энричер) — поля появятся глобально, риск нулевой.
2. Шаг 3 (спан+scope в консьюмере) — появляется дерево на реальной обработке.
3. Шаг 4 (CLEF) — согласовать с пайплайном переноса в Elastic (имена полей ECS vs CLEF).
4. Should-do — по ходу, при правках соответствующих мест.
