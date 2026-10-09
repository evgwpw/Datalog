# Шов интеграции: `use datalog` внутри LLM Runtime

> Референс стыковки нашего Datalog-движка с проектом **LLM Runtime** (`C:\Work\L`,
> `AgentRuntime.PreMvp`) — агентной средой со stateful-воркспейсом (Hot State, ленивые
> хендлы, pipe-язык над одной таблицей, checkpoint/restore, транзакции, capabilities).
>
> Контекст и обоснование разделения ролей — см. обсуждение в истории и `docs/gpt.md`
> (разбор «памяти агента»). Коротко: **состояние живёт в Runtime, рассуждение — в Datalog**;
> нам НЕ нужно становиться stateful memory-store. Шов пока концептуальный: L — pre-MVP
> скелет (контракты, без реализаций), наш движок — готовый batch-reasoner.

## Идея одной строкой

`use datalog` = чистая функция **«отношения → отношение»** над воркспейсом: берёт один/несколько
слотов `Table<T>` как EDB (факты) + правила + запрос, возвращает новый `Table` (ответное отношение)
обратно в воркспейс. Это тот самый **cross-library join + рекурсия + отрицание + констрейнты**,
который L сознательно откладывает (pipe работает над одной таблицей, cross-library join — «сложный
query planner», отложен).

## 1. Двусторонний мост данных

### Table → факты (EDB на вход)

Каждый слот `Table<T>` → предикат. Арность = **выбранные колонки** (переиспользуем `select` L как
позиционную проекцию — иначе маппинг хрупок к изменению схемы):

```
src = scan "C:/repo" |> where extension == ".cs" |> select path, size
     -- Table<File> (path: Path, size: Bytes)  →  предикат file(Path, Size), арность 2
```

Маппинг `ScalarType → Term` — детерминированный, fail-closed (как авто-типизация `@csv`):

| L ScalarType | Datalog Term |
|---|---|
| Text / Path | `Str` (в кавычках) |
| Number (целое / дробь) | `Int` / `Dec` (наш decimal) |
| Bytes | `Int` |
| Boolean | `Const` `true`/`false` |
| DateTime | `Str` ISO8601 — наш ordinal `<`/`>` даёт корректный хронопорядок |
| Option/absent (null в колонке-ключе) | строка-факт **пропускается** (нельзя заземлить) |

### Результат запроса → Table (IDB на выход)

Переменные головы запроса → колонки Table; **тип колонки выводится** из EDB-колонки, с которой
переменная связана в правилах (fallback — Text):

```
ask: "risky(F)"   →   Table<Row> { F : Path }   state=materialized, точные rows/size
```

### Модель — за хендлом (фит с Hot State)

Datalog считает модель целиком (bottom-up), но она ложится в `Handle`, не в контекст. Агент платит
бюджетом только за показанное — решает проблему «фактов/логов слишком много для контекста»:

```
hot = datalog.query(...)      -- Table, materialized, в хендле; контекст +0
show hot |> limit 10          -- бюджет списывается только за 10 строк
```

## 2. Поверхность библиотеки (в терминах контрактов L)

Правила/запрос — **Text** (агент пишет Datalog-исходник, in-distribution для LLM):

```
datalog.query(edb: Map<Name,Table>, rules: Text, ask: Text) : Table            [pure]
datalog.gate (edb, rules) : GateResult                                          [pure]
      -- { passed: Boolean, violations: Table<Violation>{constraint, witness} }
datalog.explain(edb, rules, fact: Text) : { tree: Handle<Document>, edges: Table<ProofEdge> }   [pure]
datalog.whyNot (edb, rules, fact: Text) : Table<WhyNot>{reasonKind, barrier}    [pure]
datalog.check  (rules) : Outcome<Unit>                                          [pure]
```

- **Все функции `[pure]`** — рассуждение без сайд-эффектов → **capability не нужна** (не `[action]`).
- **Ошибки** — через `Outcome.Fail(RuntimeError)`: наши `checkProgram`/стратификация/parse уже в
  LLM-формате → ложатся на `IErrorFormatter` L (несовместимость типов в правиле → query-error-стиль).
- **Лимиты**: наш `Limits` (max-facts/iterations/timeout) → `Outcome.Fail(kind=resource_limit)`
  (L-стиль машинной ошибки, не зависание процесса).

## 3. Хедлайнер: несколько EDB = cross-library join

L не умеет cross-library join и работает над одной таблицей. Datalog с EDB-слотами из **разных**
библиотек — это он и есть, плюс рекурсия/отрицание, которых в pipe нет вообще:

```
use filesystem ; use git ; use datalog

src     = scan "C:/repo" |> where extension == ".cs" |> select path, size
commits = git.log |> select file, author, date |> where date > "2026-09-01"

risky = datalog.query(
  edb: { file: src,            -- file(Path, Size)
         touched: commits },   -- touched(Path, Author, Date)
  rules: """
    big(F)         :- file(F, S), S > 100000.
    changedBy(F,A) :- touched(F, A, _).
    risky(F)       :- big(F), changedBy(F, A1), changedBy(F, A2), A1 != A2.
  """,
  ask: "risky(F)")
     -- крупные .cs (filesystem), которые трогали ≥2 автора (git) — одним правилом

show risky |> limit 20
```

Гейт как значение воркспейса (fail-closed инвариант), на котором агент ветвится:

```
gate = datalog.gate(
  edb: { risky: risky, deployed: deployedTable },
  rules: ":- risky(F), deployed(F).")          -- «рискованное не выкатывается»
if not gate.passed:
    show gate.violations                        -- constraint + witness
```

И `explain`/`whyNot` — объяснимый контрпример обратно в воркспейс.

## 4. Технический фит и границы

- **In-process .NET**: L на C#, мы на F#/.NET → прямая ссылка на сборку, без IPC/сериализации;
  у нас уже чистый API (`query`/`explain`/`checkProgram`). (Либо через MCP для out-of-process.)
- **Чтение EDB — через провайдер L**: Datalog читает `ITableProvider.Enumerate` один раз в свой
  `HashSet<Atom>`+Index (материализация для джойнов нужна всё равно) — повторного скана источника нет.
- **Синергия provenance (будущее)**: fact-level source `(слот, row-id)` позволит `explain` дотянуться
  сквозь результат Datalog в конкретную строку воркспейса-источника. Продолжение provenance-трека.
- **Не в скоупе шва**: statefulness/транзакции/checkpoint — остаются у L (мы чистые); Watch/реактивность;
  потоковая инкрементальность — наш отложенный IVM-трек (зовётся по решению L-стороны, когда упрётся).

## 5. Статус

Оба проекта ранние: L — pre-MVP скелет (контракты, без реализаций), шов концептуальный. Но модели
стыкуются чисто: `Table ↔ предикат` детерминированно, результат — materialized Table за хендлом
(под Hot State), ошибки/лимиты L-совместимы, а многоEDB-запрос закрывает ту дыру (cross-library join +
рекурсия + констрейнты), которую L отложил. Реализовывать — когда L дорастёт до реализации провайдеров.
