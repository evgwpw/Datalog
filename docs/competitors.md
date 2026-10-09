# Конкуренты и аналоги (октябрь 2026)

Сравнение движка 2027 с главными аналогами. Позиционирование 2027: **простой,
предсказуемый Datalog-движок для LLM-агентов** — самодостаточные программы,
fail-fast проверки с адресными ошибками, интроспект схемы, инвариантная
корректность оптимизаций. Источники: souffle-lang.github.io, doc.flix.dev,
potassco.org, github.com/afogel/lemmalog (fork JordyZomer/lemmalog, ~327 звёзд).

## Сводная таблица

| Ось | **2027 (F#)** | **Lemmalog (Rust)** | **Soufflé** | **Flix** | **Clingo (ASP)** |
|---|---|---|---|---|---|
| Ниша | движок-инструмент для LLM: предсказуемость, внятные ошибки, MCP | LLM agent memory = дедуктивная БД + MCP | large-scale статанализ, скорость | ФП-язык с embedded first-class Datalog | комбинаторика/оптимизация |
| Отрицание | ✅ стратифицированное | ✅ negation-as-absence + neg-циклы отклоняются | ✅ | ✅ | ✅ (ASP-семантика) |
| Агрегаты | ✅ count/sum/min/max/avg в телах, стратификация через агрегат | ✅ count/min/max/sum в головах, group-by fold, value-change propagation | ✅ | ⚠️ через lattice | ✅ ASP-стиль |
| Арифметика | ✅ `+ - * mod` + Decimal (точные дроби) | ⚠️ только аддитивная в сравнениях (linear solving) | ✅ functors — Turing-complete, **может не завершиться** | ✅ внутри языка | ✅ в grounding |
| Magic sets | ✅ Pos/Neg/агрегаты/сравнения/Arith, инвариант answer==plain | ⚠️ ask_deep, all-free adornments алиасят материализованные | ✅ (отдельная продвинутая тема) | ❌ (не нужно — компиляция) | ❌ (не нужно) |
| Provenance | ⚠️ explain (дерево вывода), без аннотаций | ✅ **semiring: confidence × provenance-множество, merge при re-derivation** | ⚠️ provenance-режим | ❌ | ⚠️ |
| Temporal | ❌ | ✅ **би-темпоральность** (valid_from/valid_to/asserted_at + now()) | ❌ | ❌ | ❌ |
| Retraction | ❌ (база иммутабельна = пересборка) | ✅ **DRed-lite scoped recompute** (supersede чинит замыкание) | ❌ | ❌ | ⚠️ |
| Incremental между ходами | ⚠️ semi-naive на страте, без maintain | ✅ per-epoch deltas, streaming change feed, 1.5 мс/turn | ❌ (batch) | ❌ | ⚠️ |
| Hypotheticals | ❌ | ✅ what_if с byte-identical restore | ❌ | ⚠️ через lfp/gfp программы | ❌ |
| Entity resolution | ❌ | ✅ star-aliasing + canonical views + эскалация | ❌ | ❌ | ❌ |
| Семантика/поиск | ❌ (осознанно) | ✅ Embedder/BM25 hybrid, relevance diffusion | ❌ | ❌ | ❌ |
| Ввод данных | ✅ **@csv в программе, мульти-файлы** — программа самодостаточна | ⚠️ extractor/REPL-команды, программа не переносится как текст | ⚠️ -F каталог CSV вне программы | ✅ inject из языка | ⚠️ отдельный LP-файл |
| Интроспект для LLM | ✅ datalog_check (путь цикла, exit 2), datalog_schema, explain | ⚠️ ask/why/changes/context | ❌ | ❌ | ⚠️ Python API |
| Гарантия завершения | ✅ | ✅ | ❌ (Turing-complete functors) | ✅ (для Datalog-фрагмента) | ✅ |
| Тесты | **329** + golden + фаззинг-инварианты | 44 + differential (450 программ vs naive oracle) | — | — | — |

## Lemmalog — прямой конкурент в нашей нише

Тезис сильнее сформулирован, чем наш: «память агента = дедуктивная БД» —
полноценный агентный цикл (observe → policy → maintain → ask), extraction
boundary (LLM-extractor!), context assembler с бюджетом токенов, метрика
экономии 12.8x. Это продукт, а не движок.

**Где он объективно впереди** (наши пробелы, кандидаты в будущий «трек F:
изменяющаяся база»):
- provenance с confidence-аннотациями (semiring, merge при re-derivation);
- би-темпоральность фактов;
- **retraction с DRed-lite** — «пользователь передумал» у нас = пересборка;
- incremental maintenance между ходами сессии;
- what_if-гипотетика с byte-identical restore;
- entity resolution с эскалацией конфликтов.

**Где впереди мы:**
- дисциплина корректности: 329 тестов vs 44, фаззинг-инварианты на каждом
  шаге оптимизаций, magic sets на Neg/агрегатах/сравнениях/Arith (у них —
  all-free алиасинг, проще);
- self-contained программы: `@csv`/мульти-файлы — файл = полная задача;
  важно для LLM-паттерна «сгенерил → проверил → починил»;
- Decimal и полноценная арифметика;
- fail-fast для генерирующего клиента: `datalog_check` с адресными
  ошибками и путём цикла — у них аналога не видно.

Заметно: их лог найденных багов (swap_remove-коррупция в retraction,
predicate-granularity quadratic recompute) — словесные братья наших
`computeStrata`-фикса и O(n²)-промежуточных подстановок в D2. Класс ошибок
один и тот же — признак общего класса задач.

## Soufflé / Flix / Clingo — другие ниши

- **Soufflé**: скорость через компиляцию в параллельный C++, declared types,
  records, subsumption/choice. Плата: Turing-complete арифметика → программы
  могут не завершаться. Их UX-паттерн `.output rel` (управление выводом) —
  единственное, за чем стоит следить.
- **Flix**: Datalog как first-class значение языка (inject/query) — красиво,
  но требует хост-язык; у LLM-агента хост-языка нет, есть текст.
- **Clingo**: ASP — дизъюнкция, weak constraints, оптимизация решений.
  Единственное семантически новое, чего у нас нет вообще, но это выход за
  манифест простоты. Отложено (триггер пере-входа — в roadmap).

## Выводы для стратегии

1. Ниша «Datalog как сервис для LLM» **не свободна** — Lemmalog сидит в ней
   с более сильным продуктовым тезисом (память, а не инструмент).
2. Наш ответ — **корректность, переносимость программ, предсказуемость**:
   больше тестов, инварианты на оптимизациях, self-contained программы,
   fail-fast для генератора-LLM.
3. Разумно перенять у Lemmalog как **методы** (не фичи):
   - differential testing vs naive-oracle на полных программах (сильнее
     наших инвариантов слияния: сверяется вся модель, не только ответы);
   - честный статус-лог найденных багов в дизайн-доке.
4. Фичи Lemmalog (semiring-provenance, temporal, retraction, what_if) —
   кандидаты в отложенный «трек F», вход только по реальной агентской
   потребности (по образцу триггеров пере-входа IVM/компиляции).

## Отзывы о чужих находках

- Lemmalog: eval-харнесс поймал swap_remove-коррупцию в retraction —
  респект differential-подходу, подтверждение его ценности (пункт 3).
- Soufflé: их tutorial честно предупреждает о незавершаемости —
  подтверждение нашего консервативного дизайна (агрегат/Arith как строгие
  рёбра стратификации).
