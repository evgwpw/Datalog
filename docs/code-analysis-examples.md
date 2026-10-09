# Datalog как оракул анализа кода: три прикладных кейса

Три демонстратора показывают, что головоломки «кто есть кто» и промышленный
статический анализ — **один класс задач**: дедукция над отношениями. Меняется
только источник фактов (извлечены из AST программы) и то, что считать «плохим».

| Кейс | Файл | Факты о коде | Что ищем |
|------|------|--------------|----------|
| Taint-анализ | [`examples/taint.dl`](../examples/taint.dl) | `source`/`flows`/`sink`/`sanitized` | заражённый ввод дошёл до приёмника |
| Мёртвый код | [`examples/deadcode.dl`](../examples/deadcode.dl) | `func`/`entry`/`calls` | функции, недостижимые от точек входа |
| Циклы зависимостей | [`examples/depcycle.dl`](../examples/depcycle.dl) | `module`/`imports` | модуль транзитивно зависит от себя |

Общий приём каждого: **транзитивное замыкание** (рекурсивное правило) +
**стратифицированное отрицание** (`not`) + запрос/констрейнт. Всё это движок
умеет из коробки. И у каждого — доказательный вывод: `explain` даёт трассу
(«как получилось»), why-not — объяснение отсутствия факта («почему нет»). Это и
есть оракульный канал для neuro-symbolic-петли (см. `roadmap.md`, North star C).

> Во всех командах ниже `datalog` = `dotnet run --project src --` или собранный
> `Datalog.exe`. Пути даны от корня репозитория.

---

## 1. Taint-анализ (source → flow → sink)

**Модель.** Три потока данных: **A** — пользовательский ввод доходит до HTML без
очистки (XSS); **B** — ввод санируется перед SQL (безопасно); **C** — приёмник,
куда ничего заражённого не втекает.

**Правила.**
```prolog
tainted(X) :- source(X).                                 % источник заражён
tainted(Y) :- tainted(X), flows(X, Y), not sanitized(Y). % поток, санитайзер рвёт
vuln(S)    :- sink(S), tainted(S).                       % заражённый приёмник = баг
```

**Запуск и что получится.** Вывод дословный (после нормализации CRLF→LF) —
ровно то, что видит LLM/скрипт:

```
$ datalog ask examples/taint.dl "?- vuln(S)."
Ответы:
  vuln(html)  [S = html]
```

`vuln(html)` — единственная реальная уязвимость (XSS). `esc`/`query`/`path` в
ответе `tainted` отсутствуют: санитайзер оборвал цепочку B, у `path` нет источника:

```
$ datalog ask examples/taint.dl "?- tainted(X)."
Ответы:
  tainted(greeting)  [X = greeting]
  tainted(html)  [X = html]
  tainted(login)  [X = login]
  tainted(name)  [X = name]
  tainted(req)  [X = req]
```

Трасса заражения (контрпример для агента/разработчика) — дословно:

```
$ datalog explain examples/taint.dl "vuln(html)."
vuln(html) :- sink(html), tainted(html).
  sink(html)  % факт
  tainted(html) :- tainted(greeting), flows(greeting, html), not sanitized(html).
    tainted(greeting) :- tainted(name), flows(name, greeting), not sanitized(greeting).
      tainted(name) :- tainted(req), flows(req, name), not sanitized(name).
        tainted(req) :- source(req).
          source(req)  % факт
        flows(req, name)  % факт
      flows(name, greeting)  % факт
    flows(greeting, html)  % факт
```

Почему `query` безопасен (why-not; exit 1 — «факт не найден», текст дословный):

```
$ datalog explain examples/taint.dl "vuln(query)."
факт не найден в модели: vuln(query)
почему не выводится:
  vuln(S) :- sink(S), tainted(S) — стоп на tainted(query): ни один факт tainted/1 не унифицируется с tainted(query); до этого истинно: sink(query)
```

**Почему работает.** Заражение — это достижимость по графу потока данных
(`flows`), а санитайзер — стратифицированное `not sanitized(Y)`: оно точно
обрывает распространение на конкретном узле (`esc`), и всё, что построено из
очищенного значения, автоматически чистое. Точность: 1 реальный баг, 0 ложных
(`query` отсеян санитайзером, `path` — отсутствием источника).

---

## 2. Поиск мёртвого кода (reachability от точек входа)

**Модель.** Граф вызовов с точками входа (`main`, публичный `on_click`). Заложены
три случая, на которых наивное «нет входящих вызовов → мёртвая» ошибается.

**Правила.**
```prolog
reachable(F) :- entry(F).                    % точки входа достижимы
reachable(G) :- reachable(F), calls(F, G).   % транзитивно по вызовам
dead(F)      :- func(F), not reachable(F).   % объявлена, но недостижима
```

**Запуск и что получится** (дословно):

```
$ datalog ask examples/deadcode.dl "?- dead(F)."
Ответы:
  dead(format_legacy)  [F = format_legacy]
  dead(legacy_init)  [F = legacy_init]
  dead(old_export)  [F = old_export]
  dead(old_helper)  [F = old_helper]
```

`legacy_init` — одинокая: никто не вызывает; `old_export ↔ old_helper` — мёртвый
ЦИКЛ (вызывают друг друга, но снаружи в него не войти); `format_legacy` —
вызывается, НО только из мёртвого кода.

Трасса «почему живая» (дословно):

```
$ datalog explain examples/deadcode.dl "reachable(helper)."
reachable(helper) :- reachable(compute), calls(compute, helper).
  reachable(compute) :- reachable(run), calls(run, compute).
    reachable(run) :- reachable(main), calls(main, run).
      reachable(main) :- entry(main).
        entry(main)  % факт
      calls(main, run)  % факт
    calls(run, compute)  % факт
  calls(compute, helper)  % факт
```

И «почему мёртвая» (why-not; exit 1, дословно). Движок перебирает оба правила
`reachable` и для каждого показывает первый барьер: у транситивного правила —
недостижимое ребро `calls`, у базового — отсутствие точки входа:

```
$ datalog explain examples/deadcode.dl "reachable(format_legacy)."
факт не найден в модели: reachable(format_legacy)
почему не выводится:
  reachable(G) :- reachable(F), calls(F, G) — стоп на calls(compute, format_legacy): ни один факт calls/2 не унифицируется с calls(compute, format_legacy); до этого истинно: reachable(compute)
  reachable(F) :- entry(F) — стоп на entry(format_legacy): ни один факт entry/1 не унифицируется с entry(format_legacy)
```

**Почему работает.** Мёртвый код — это НЕ «нет входящих рёбер», а **недостижимость
от точек входа**. Поэтому: (а) взаимно-рекурсивный мёртвый кластер
(`old_export ↔ old_helper`) корректно отсеивается, хотя у каждой функции есть
вызывающий; (б) `format_legacy`, которую зовут, но только из мёртвого кода, —
тоже мёртвая. Ровно это теряют наивные «unreferenced symbol»-линтеры.

---

## 3. Циклы зависимостей модулей

**Модель.** Граф импортов: ацикличный костяк + два внедрённых цикла
(2-узловой `{db, models}` и 3-узловой `{cache, session, store}`).

**Правила.**
```prolog
depends(A, B) :- imports(A, B).                 % прямая зависимость
depends(A, C) :- depends(A, B), imports(B, C).  % транзитивно
inCycle(M)    :- depends(M, M).                 % зависит от себя = в цикле
cyclicPair(A, B) :- depends(A, B), depends(B, A), A != B.
```

**Запуск и что получится** (дословно):

```
$ datalog ask examples/depcycle.dl "?- inCycle(M)."
Ответы:
  inCycle(cache)  [M = cache]
  inCycle(db)  [M = db]
  inCycle(models)  [M = models]
  inCycle(session)  [M = session]
  inCycle(store)  [M = store]
```

Пять ответов — два цикла: `{db, models}` (2 узла) и `{cache, session, store}`
(3 узла); `app, ui, api, auth, utils, log, config` ацикличны, в ответе их нет.
Трасса `inCycle(db)` показывает маршрут db → models → db:

```
$ datalog explain examples/depcycle.dl "inCycle(db)."
inCycle(db) :- depends(db, db).
  depends(db, db) :- depends(db, models), imports(models, db).
    depends(db, models) :- depends(db, db), imports(db, models).
      imports(db, models)  % факт
    imports(models, db)  % факт
```

**Почему работает.** Цикл = модуль транзитивно зависит от самого себя
(`depends(M, M)`). Это ловит и взаимную зависимость двух модулей, и длинные циклы
любой длины — в отличие от проверки «есть ли прямой обратный импорт».

**Тай-ин с ядром движка.** Тот же поиск цикла живёт внутри интерпретатора как
`checkStratification`/`computeStrata` — только над рёбрами через `not`. Программа
с циклом зависимостей через отрицание отвергается движком самостоятельно —
уже на этапе статической проверки (`check`), до всякого вычисления:
```
$ printf 'a(x) :- not b(x).\nb(x) :- not a(x).\n' | datalog check -
Ошибка (check): a -> a -> b -> a: цикл в зависимостях через отрицание (not) — программа нестратифицируема, семантика не определена

$ printf 'a(x) :- not b(x).\nb(x) :- not a(x).\n' | datalog run -
Ошибка (check): a -> a -> b -> a: цикл в зависимостях через отрицание (not) — программа нестратифицируема, семантика не определена
```

(exit 2 — проблема в самой программе; вывод — одна строка; `run` и `ask`
получают ту же ошибку `kind=check` через общую точку загрузки `buildDatabase`.)
То есть детект циклов у движка в двух ролях: как пользовательский запрос
(`inCycle`) и как внутренний инвариант корректности (стратификация).

---

## Как это ложится на реальный код

В демонстраторах факты (`flows`/`calls`/`imports`) записаны руками. В боевом
применении их **извлекают из AST** (или из артефактов линкера/сборки), а правила
анализа остаются те же — 3–4 строки на кейс. Именно так устроены промышленные
Datalog-анализаторы (Doop, CodeQL, Glean, Soufflé): «фронтенд» превращает код в
факты, а логика анализа — это Datalog-правила.

Для агента (заявленная цель проекта) это детерминированный **оффлоад точного
вывода**: вместо галлюцинации «эта функция не используется» / «тут утечка» агент
выгружает факты в движок и получает проверяемый ответ **с доказательной трассой**
(`explain`) или объяснением отсутствия (`why-not`). См. `roadmap.md` →
North stars, раздел C (neuro-symbolic-цикл).
