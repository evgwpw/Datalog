# Предлагаемые расширения Datalog-движка

Цель: сохранить движок маленьким, детерминированным и предсказуемым, но сделать его полноценным reasoning-kernel для LLM-агента.

## 1. Stateful session

Добавить состояние между вызовами без необходимости полностью пересчитывать программу.

Пример:

```text
session_create()
session_load("rules.dl")

session_assert(user(alice))
session_assert(role(alice, admin))

session_ask("authorized(alice)")
```

Состояние должно отделяться от исходной программы:

```text
program = rules + static facts
state   = dynamic facts
```

Важно: правила остаются неизменными, изменяется только EDB.

---

## 2. Incremental evaluation

При добавлении/изменении фактов не пересчитывать всю модель.

```text
assert fact
    ↓
affected predicates
    ↓
incremental semi-naive propagation
    ↓
new derived facts
```

Минимальный вариант — поддержать insertion-only.

Позже добавить deletion/retraction.

Цель:

```text
100 000 существующих фактов
+ 1 новый факт
→ пересчитать только затронутую часть
```

---

## 3. Retraction / удаление фактов

Добавить:

```text
retract user(alice)
```

или API:

```text
datalog_retract(fact)
```

После удаления необходимо удалить только те derived facts, которые больше не имеют доказательства.

Можно реализовать через provenance/dependency tracking или DRed-подобный алгоритм.

---

## 4. Provenance для фактов

Каждый факт должен по возможности иметь источник:

```text
edge(a,b)
    source = "graph.csv:42"
```

или:

```text
service(foo)
    source = "Service.cs:125"
```

Для derived facts:

```text
path(a,c)
    derived_from:
        path(a,b)
        edge(b,c)
```

Это позволит `explain` возвращать не только логическое дерево, но и происхождение исходных данных.

Пример:

```text
WHY deploy_allowed(service42)?

deploy_allowed(service42)
 ├─ tests_passed(service42)
 │   └─ source: test-results.json:1842
 ├─ security_approved(service42)
 │   └─ source: security-report.csv:52
 └─ artifact_exists(service42)
     └─ source: build-123.json:17
```

Для coding-agent сценария это одна из наиболее ценных функций.

---

## 5. Улучшить explain / whyNot

Сохранить существующий `explain`, но сделать его полноценным reasoning trace.

Поддержать:

```text
why(fact)
why_not(fact)
```

и структурированный JSON:

```json
{
  "fact": "deploy_allowed(service42)",
  "result": false,
  "rule": "deploy_allowed",
  "conditions": [
    {
      "fact": "tests_passed(service42)",
      "result": true
    },
    {
      "fact": "security_approved(service42)",
      "result": true
    },
    {
      "fact": "artifact_exists(service42)",
      "result": false
    }
  ]
}
```

Особенно важно явно различать:

```text
CondFalse
CondTrue
NoProof
```

а не просто сообщать `false`.

---

## 6. Hypothetical / what-if queries

Добавить выполнение запроса с временно добавленными или удалёнными фактами.

Например:

```text
what_if {
    retract dependency(A, B).
    assert patched(A).
}
?- build_ok(A).
```

Или через MCP:

```text
datalog_what_if
```

с:

```json
{
  "assert": [...],
  "retract": [...],
  "query": "build_ok(X)"
}
```

Главное требование: исходная база не изменяется.

Это позволит агенту задавать вопросы вида:

> «Что произойдёт, если я внесу это изменение?»

---

## 7. Snapshot / restore

Добавить:

```text
snapshot()
restore(snapshot)
```

или MCP:

```text
datalog_snapshot
datalog_restore
```

Это особенно полезно для агента:

```text
snapshot
  ↓
несколько hypothetical изменений
  ↓
проверка
  ↓
restore
```

Также snapshot можно использовать как checkpoint длинного agent run.

---

## 8. Typed / structured provenance

Не ограничиваться строковым `source`.

Источник должен быть структурирован:

```text
source {
    type = "file"
    path = "Service.cs"
    line = 125
}
```

Возможные типы:

```text
file
csv
wiki
work_item
git
test
build
api
agent
```

Это позволит строить reasoning поверх реальных инженерных данных.

---

## 9. Stable fact IDs

Для динамической базы желательно иметь идентификатор факта:

```text
fact_id = F12345
```

Например:

```text
F12345: user(alice)
F12346: role(alice, admin)
```

Derived facts могут ссылаться на исходные fact IDs.

Это упростит:

* provenance;
* retract;
* explain;
* diff;
* incremental evaluation;
* debugging.

---

## 10. Model diff

Добавить сравнение состояний:

```text
diff(snapshot1, snapshot2)
```

Результат:

```text
added:
    authorized(bob)

removed:
    authorized(alice)

changed:
    role(alice, admin)
    → role(alice, user)
```

Для LLM это полезнее, чем возвращать две огромные модели.

---

## 11. Ограниченный temporal layer

Не делать полноценную temporal logic.

Достаточно возможности хранить время как обычный аргумент:

```text
status(service, healthy, 2026-10-02T12:00)
```

и добавить несколько стандартных операций:

```text
before(T1, T2)
after(T1, T2)
between(T, From, To)
```

Позже можно добавить temporal predicates.

Не стоит сразу превращать язык в temporal Datalog.

---

## 12. Query cost / execution diagnostics

Добавить диагностический режим:

```text
explain_query
```

который показывает:

```text
query
  ↓
selected indexes
  ↓
join order
  ↓
magic set
  ↓
number of facts scanned
  ↓
number of intermediate tuples
  ↓
execution time
```

Например:

```text
predicate edge: 120 000 facts
filtered edge: 1 842
join path: 1 842 × 37
magic sets: enabled
result: 225
time: 199 ms
```

Это особенно полезно при отладке поведения LLM.

---

## 13. Query budget / resource limits

Для агента обязательно предусмотреть защиту от плохого запроса.

Например:

```text
--max-facts 1000000
--max-derivations 5000000
--max-time 10s
--max-memory ...
```

Если лимит достигнут:

```text
kind=resource_limit
```

а не зависание процесса.

MCP должен возвращать машинно-разбираемую ошибку.

---

## 14. Transactional updates

После появления stateful режима добавить транзакции:

```text
begin
assert ...
assert ...
retract ...
check
commit
```

Если `check` обнаруживает нарушение:

```text
rollback
```

Это позволит агенту безопасно менять knowledge state.

---

# Приоритет реализации

## P0 — сделать в первую очередь

1. Stateful session
2. Incremental insertion
3. Provenance
4. Улучшенный `why/whyNot`
5. Resource limits
6. Snapshot/restore

## P1

7. Retraction
8. What-if
9. Fact IDs
10. Model diff
11. Query diagnostics
12. Transactional updates

## P2

13. Structured provenance
14. Temporal primitives

---

# Что НЕ добавлять

Не превращать движок в универсальный logic-programming language.

Пока сознательно не добавлять:

* полноценную type system;
* ADT;
* functors;
* списки;
* modules;
* дизъюнктивные головы;
* ASP semantics;
* weak constraints;
* optimization;
* SMT;
* RDF/SPARQL.

Для этих задач существуют специализированные движки.

Архитектурная цель:

```text
                 LLM Agent
                     │
              MCP / Typed API
                     │
             ┌───────▼───────┐
             │ Datalog       │
             │ reasoning     │
             │ kernel        │
             └───────┬───────┘
                     │
        ┌────────────┼────────────┐
        ▼            ▼            ▼
      facts       provenance    state
        │            │            │
        └────────────┼────────────┘
                     ▼
              deterministic
                reasoning
```

Главный принцип:

> Datalog-движок не должен становиться памятью, RAG-системой или планировщиком. Он должен оставаться маленьким deterministic reasoning kernel, который умеет безопасно работать с изменяющимся состоянием и объяснять свои выводы.
