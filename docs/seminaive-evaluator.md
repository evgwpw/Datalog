# Переход Evaluator на semi-naive с дельта-отношениями

Цель — снять ограничение по масштабу: наивный фикспойнт переоценивает **всю**
модель на каждой итерации, из-за чего вычисление на больших наборах фактов
(факты из Roslyn по кодовой базе — миллионы) становится квадратичным-кубическим.
Semi-naive делает работу, пропорциональную **приросту** (дельте), а не всей базе.

Документ описывает переделку `src/Evaluator.fs`. Публичная сигнатура
`materialize : Database -> Limits -> Result<Set<Atom>, EvalError>` **не меняется** —
переписывается только внутренняя реализация. `query`/`explain` продолжают работать
поверх итоговой модели.

---

## 1. Что именно медленно сейчас

В текущем `iterate` (внутри `materialize`) на каждой итерации страта:

1. `evalBody facts index rule.Body` заново джойнит тела **по всем фактам**, включая
   те, что были известны много раундов назад → массовое **повторное выведение** уже
   существующих фактов.
2. `factsByPred merged` **полностью переиндексирует** всю базу каждый раунд —
   O(|model|·log) на пустом месте.
3. `merged = facts` сравнивает два `Set` целиком — O(|model|) каждый раунд.

Для транзитивного замыкания цепочки длины *n* это ~O(n²–n³). Semi-naive сводит к
работе, пропорциональной числу выводимых фактов (амортизированно каждый факт
выводится ~один раз).

---

## 2. Идея semi-naive

**Принцип «хотя бы один новый факт».** Любой факт, впервые выводимый в раунде *k+1*,
обязан использовать в теле правила **хотя бы один факт, добавленный в раунде *k***
(иначе он был бы выведен раньше). Значит, вместо джойна по всей базе достаточно
для каждого правила потребовать, чтобы **одна** из положительных целей тела
матчилась против **дельты** (свежих фактов), а остальные — против полной базы.

Для правила с положительными целями `p₁ … pₘ` дельта-выражение:

```
Δhead = ⋃_i  eval( p₁_full, …, p_{i-1}_full, p_i_Δ, p_{i+1}_full, …, pₘ_full,  <неполож. литералы> )
```

т.е. **сумма по всем позициям**, где i-я цель берётся из дельты, а прочие — из полной
базы. Итоговый прирост — `Δnew = Δhead − known` (вычитание убирает повторы).

**Только рекурсивные позиции.** Внутри страта дельты появляются лишь у предикатов
**этого же страта**. Предикаты нижних стратов уже полностью вычислены и неизменны →
дельту по ним гонять бессмысленно. Поэтому дельта-позиции = положительные цели, чей
предикат ∈ текущему страту.

---

## 3. Алгоритм на страт

Обработка стратов остаётся прежней (снизу вверх, `computeStrata`); меняется тело
одного страта: **bootstrap (один наивный проход) + дельта-цикл**.

```
known := EDB ∪ (все факты нижних стратов)      // входит в страт неизменным

// --- BOOTSTRAP: разово прогнать ВСЕ правила страта по полной базе ---
// нужен, чтобы «завести» базовые правила (напр. path(X,Y):-edge(X,Y)),
// у которых нет положительной цели из текущего страта.
seed  := ⋃_{rule ∈ страт}  heads( evalBody(known) )
delta := seed − known
known := known ∪ delta

// --- ДЕЛЬТА-ЦИКЛ ---
while delta ≠ ∅:
    new := ∅
    for rule ∈ страт:
        for p ∈ deltaPositions(rule):          // положит. цели с предикатом ∈ страт
            new := new ∪ heads( evalBodyDelta(full = known, delta = delta, deltaPos = p, rule.Body) )
    new   := new − known
    known := known ∪ new
    delta := new
```

`deltaPositions(rule)` вычисляется **один раз на страт**, не в цикле.

Правила без положительной цели текущего страта участвуют только в bootstrap —
в дельта-цикле они ничего нового дать не могут, и их пропуск корректен и полезен.

---

## 4. Изменения в коде

### 4.1 Тип индекса и инкрементальное обновление

Оставляем ключ `(предикат, арность)`, но заводим помощники для инкремента (сейчас
`factsByPred` строится с нуля каждый раунд):

```fsharp
type Index = Map<Name * int, Atom list>

let private emptyIndex : Index = Map.empty

let private addToIndex (idx: Index) (a: Atom) : Index =
    let key = a.Predicate, a.Terms.Length
    let cur = Map.tryFind key idx |> Option.defaultValue []
    Map.add key (a :: cur) idx

let private indexOfSeq (facts: seq<Atom>) : Index =
    (emptyIndex, facts) ||> Seq.fold addToIndex

// полный индекс обновляем инкрементально дельтой, дельта-индекс строим заново (он мал)
```

`factsByPred` можно оставить как алиас `indexOfSeq` для `query`/`explain`.

### 4.2 `evalBodyDelta` — джойн с дельтой на одной позиции

Копия существующего `evalBody`, где для `Pos`-цели на позиции `deltaPos` берётся
`deltaIdx`, иначе `fullIdx`. Порядок слева-направо и безопасность `Neg`/сравнений
сохраняются без изменений (меняется только источник кандидатов для `Pos`).

```fsharp
let private evalBodyDelta
        (fullIdx: Index) (deltaIdx: Index) (deltaPos: int)
        (goals: Lit list) : Subst list =
    let initial = [ Map.empty ]
    (initial, List.indexed goals)
    ||> List.fold (fun substs (i, lit) ->
        substs
        |> List.collect (fun subst ->
            match lit with
            | Pos atom ->
                let idx = if i = deltaPos then deltaIdx else fullIdx
                match Map.tryFind (atom.Predicate, atom.Terms.Length) idx with
                | None -> []
                | Some cands -> cands |> List.choose (fun f -> unifyAtoms atom f subst)
            | Neg atom ->
                // отрицание читает нижний страт (стабилен) → всегда по full/known
                let ground = applyToAtom subst atom
                if ground.Terms |> List.exists isVar then []
                elif fullIdx |> Map.tryFind (ground.Predicate, ground.Terms.Length)
                             |> Option.defaultValue [] |> List.contains ground then []
                else [ subst ]
            | Eq (t1, t2) ->
                match unifyTerms (apply subst t1) (apply subst t2) subst with
                | Some s -> [ s ] | None -> []
            | Neq (t1, t2) ->
                if apply subst t1 <> apply subst t2 then [ subst ] else []
            | Lt _ | Gt _ | Le _ | Ge _ ->
                if compareOk subst lit then [ subst ] else []))
```

> Замечание: сейчас `Neg` проверяет `Set.contains ground facts` по `Set<Atom>`.
> Чтобы не тащить в дельта-путь ещё и `Set`, держите отдельный `knownSet: Set<Atom>`
> рядом с индексом и проверяйте отрицание/членство по нему (O(log n)) — это дешевле,
> чем `List.contains` по индексу. Ниже в `materialize` так и сделано.

Вынесите общую часть (`compareOk`, ветки `Neg/Eq/Neq/сравнения`) так, чтобы
исходный `evalBody` стал частным случаем `evalBodyDelta` (например, `evalBody = 
evalBodyDelta fullIdx fullIdx -1`, где `deltaPos = -1` никогда не совпадает с `i`, а
значит все позиции берут `fullIdx`). Это убирает дублирование.

### 4.3 Переписанный `materialize`

```fsharp
let materialize (db: Database) (limits: Limits) : Result<Set<Atom>, EvalError> =
    match computeStrata db.Rules with
    | None -> Error (NotStratifiable (checkStratification db.Rules))
    | Some strata ->
        let rulesByStratum =
            db.Rules
            |> List.groupBy (fun r -> strata.[r.Head.Predicate])
            |> List.sortBy fst

        let sw = System.Diagnostics.Stopwatch.StartNew()
        let mutable iterations = 0
        let mutable err : EvalError option = None

        // общий накопитель модели (факты всех стратов)
        let mutable knownSet = db.Facts
        let mutable fullIdx  = indexOfSeq db.Facts

        let inline guard (count: int) =
            iterations <- iterations + 1
            if iterations > limits.MaxIterations then
                err <- Some (LimitExceeded $"превышен лимит итераций ({limits.MaxIterations})"); false
            elif sw.ElapsedMilliseconds > int64 limits.TimeoutMs then
                err <- Some (LimitExceeded $"превышен лимит времени ({limits.TimeoutMs} мс)"); false
            elif count > limits.MaxFacts then
                err <- Some (LimitExceeded $"превышен лимит фактов ({limits.MaxFacts})"); false
            else true

        // добавить набор фактов в общую модель + полный индекс, вернуть реально новые
        let commit (cands: Atom seq) : Atom list =
            let fresh = cands |> Seq.filter (fun a -> not (Set.contains a knownSet)) |> Seq.distinct |> Seq.toList
            for a in fresh do
                knownSet <- Set.add a knownSet
                fullIdx  <- addToIndex fullIdx a
            fresh

        for (stratum, rules) in rulesByStratum do
            if err.IsNone then
                let stratumPreds = rules |> List.map (fun r -> r.Head.Predicate) |> Set.ofList
                // предвычисляем дельта-позиции каждого правила
                let deltaPos =
                    rules |> List.map (fun r ->
                        r,
                        r.Body |> List.indexed
                               |> List.choose (fun (i, lit) ->
                                    match lit with
                                    | Pos a when Set.contains a.Predicate stratumPreds -> Some i
                                    | _ -> None))

                // BOOTSTRAP: один наивный проход всех правил по полной базе
                let seed =
                    if guard knownSet.Count then
                        rules |> List.collect (fun r ->
                            evalBodyDelta fullIdx fullIdx -1 r.Body
                            |> List.map (applyToAtom >> (fun f -> f r.Head)))  // = groundHead r
                    else []
                let mutable delta = commit seed

                // ДЕЛЬТА-ЦИКЛ
                while err.IsNone && not (List.isEmpty delta) && guard knownSet.Count do
                    let deltaIdx = indexOfSeq delta        // мал → строить заново дёшево
                    let produced =
                        deltaPos |> List.collect (fun (r, positions) ->
                            positions |> List.collect (fun p ->
                                evalBodyDelta fullIdx deltaIdx p r.Body
                                |> List.map (fun s -> applyToAtom s r.Head)))
                    delta <- commit produced

        match err with
        | Some e -> Error e
        | None -> Ok knownSet
```

(`groundHead` = `fun s -> applyToAtom s r.Head` — используйте существующую функцию.)

---

## 5. Что НЕ меняется

- **Стратификация и порядок стратов** (`computeStrata`) — как есть.
- **Отрицание** читает нижний, уже стабильный страт → корректно оценивается по
  `knownSet`. Дельта-позиции по `Neg` не назначаются (это только `Pos`).
- **Семантические проверки** (`Checks`), **лимиты** (`Limits`/`EvalError`),
  **`query`** и **`explain`** — без изменений API. `explain` продолжает строить
  дерево по итоговой модели; его можно ускорить отдельно (см. §7).

---

## 6. Корректность и завершаемость

- **Полнота.** Любой новый факт использует ≥1 факт из предыдущей дельты; сумма по
  всем дельта-позициям покрывает все такие выводы → множество, вычисленное
  semi-naive, совпадает с наименьшей моделью наивного алгоритма.
- **Без пропусков на старте.** Базовые правила (без цели из страта) даёт bootstrap.
- **Дедупликация.** `commit` добавляет только факты, которых нет в `knownSet`, — это
  и защита от повторов, и признак завершения (пустая дельта).
- **Завершаемость.** `knownSet` монотонно растёт и ограничен `MaxFacts`; цикл встанет
  либо на пустой дельте (фикспойнт), либо на лимите. `guard` считает итерации/время.

**Обязательный тест-инвариант:** для всех программ (`examples/*.dl` + тестовые)
модель semi-naive **побитово равна** модели старого наивного вычислителя. Прогнать
оба и сравнить `Set<Atom>` — это главный критерий приёмки.

---

## 7. Необязательные усиления (по мере надобности)

1. **Индекс по связанному аргументу.** Ключ `(предикат, арность)` всё ещё сканирует
   все факты предиката. Для больших отношений заведите
   `Map<Name*int, Map<Term, Atom list>>` с ключом по первому (или выбранному
   компилятором) аргументу, чтобы джойн был сублинейным, когда этот аргумент связан.
2. **Триангулярная схема (без повторного вывода).** Чтобы не выводить один факт
   несколькими дельта-позициями в одном раунде, для позиции `p` используйте: цели
   `< p` — из «новой» базы (known с текущей дельтой), `> p` — из «старой» (known без
   текущей дельты). Убирает часть `− known`-отсева ценой усложнения. На практике
   простой вариант с `commit` обычно достаточно быстр.
3. **Ускорение `explain`.** Сейчас `justify`/`buildTree` вызывают `evalBody`
   несколько раз на факт. Стройте полный индекс один раз и передавайте внутрь;
   кэшируйте обоснования по факту.
4. **Semi-naive и на верхних стратах** — уже покрыто: каждый страт обрабатывается
   своим bootstrap+дельта-циклом поверх общей `knownSet`.

---

## 8. План миграции (чек-лист)

> **Реализовано 23.09.2026** — все пункты ниже закрыты (см. PLAN.md, раздел
> «Отложено»: инвариант-тесты «semi-naive == naive побитово» на всех
> `examples/*.dl` + синтетике, перф-дым на цепочках). NB: §4.1 выше — эскиз
> с `Index = Map<...>`; в продакшене индекс стал
> `Dictionary + ResizeArray` (оптимизация памяти 23.09, O(1)-добавление без
> копий), а накопитель модели — `HashSet<Atom>`; сигнатуры из §4 сохранены.

- [x] Добавить `Index`, `addToIndex`, `indexOfSeq`; `factsByPred := indexOfSeq`.
- [x] Ввести `evalBodyDelta`; выразить `evalBody` через него (`deltaPos = -1`).
- [x] Вынести `knownSet: Set<Atom>` для проверки `Neg`/членства (вместо `Set.contains … facts`).
- [x] Переписать `materialize` на bootstrap + дельта-цикл (§4.3), сохранив сигнатуру.
- [x] Предвычислять `deltaPositions` на страт.
- [x] Тест-инвариант: модель semi-naive == модель наивной версии на всех примерах и тестах.
- [x] Перф-тест: транзитивное замыкание цепочки из N рёбер (N = 1000–5000) —
      убедиться, что время растёт близко к линейному по числу выводимых фактов,
      а не квадратично; зафиксировать до/после.
- [x] Обновить `PLAN.md` (пункт «semi-naive» → `[x]`) и раздел «Как работает
      вычислитель» в `README.md`.

---

## 9. Ожидаемый эффект

- **Транзитивное замыкание** и другие рекурсивные запросы: с ~O(n²)–O(n³) до
  работы, пропорциональной числу выводимых фактов (амортизированно каждый факт —
  один раз).
- **Устранены** полная переиндексация и полное сравнение `Set` каждый раунд.
- Появляется реалистичный запас по `MaxFacts` — необходимое условие, чтобы натравить
  движок на факты из Roslyn по настоящей C#-кодовой базе.

---

## 10. Аддендум D2 — оптимизация горячего пути (02.10.2026)

Разделы 1–9 описывают переход на semi-naive (24.09). Позже трек **D2** ещё сильнее
ускорил горячий путь. Что изменилось относительно текста выше:

**Почему (профиль, см. `docs/d2-profiling.md`).** Бенчмарк после semi-naive показал, что
узкое место — **аллокация/GC, а НЕ строковые хеши**: на TC-цепочке 180k фактов — ~35 ГБ
аллокаций, суперлинейная деградация. Доминировали: промежуточные `Subst list` в джойне
(TC держал O(n²) подстановок разом), churn `Subst = Map<Name,Term>` на каждого кандидата,
аллокация `Atom`/термов.

**Что сделано (только `src/Evaluator.fs`, публичные сигнатуры не тронуты):**
- **Стриминговый джойн `evalBodyIter`** — заменил материализацию полного `Subst list`
  (`List.collect`): обходит тело в глубину и отдаёт каждую подстановку сразу в `emit`-sink,
  без промежуточного списка. Это снимает и суперлинейную память, и аллокацию. Описанный
  в §4.2 `evalBodyDelta` теперь выражен через `evalBodyIter`; `evalBodyFrom` — тонкая
  обёртка (возвращает список) для `explain`/why-not/`answerOnFacts`.
- **`matchAtom`/`matchTerms`** (`voption`, без `List.zip`/замыканий) вместо `unifyAtoms`
  в Pos-джойне + `precheck`/`applyNA` (избегают `Some`-аллокации на попадании `Map.tryFind`)
  — основная доля снижения аллокации. Семантика унификации та же.
- **Колоночный индекс** в `Index` (§4.1): ленивый `(предикат, арность, колонка) → значение
  → факты`; при ≥32 фактах и связанной колонке джойн берёт бакет вместо полного скана —
  это убрало остаточную кубичность TC. Отключается флагом `NonGround`, если встретился
  факт с переменной.

**Эффект (TC k=600):** аллокация 36.9 ГБ → **0.44 ГБ** (84×), время 18.3 с → **0.55 с**
(33×); фактов/с теперь растёт с размером (линейность). Боевой CDS-граф (232k SYM) +
magic sets: селективный `reach` со 120-секундного таймаута → ~200 мс.

**Корректность:** инвариант `semi-naive == naive` (§6) не менялся и зелёный — модель
побитово та же. Бенчмарк-харнесс и режим `datalog bench <k>` — `tools/bench-tc*`, `Program.fs`.
