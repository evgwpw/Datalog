module Datalog.Interp

// ============================================================
// Interp.fs
// ============================================================
// ИНТЕРПРЕТАТОР соединения (join) тела правила: подстановка Subst = Map,
// DFS по целям (evalBodyIter), шаги не-Pos литералов (stepLit), агрегаты,
// жадный порядок целей (reorderBody) и профилировщик правил. Это ЭТАЛОН:
// скомпилированный план (Plan.fs/Exec.fs) обязан давать побитово те же
// результаты (инвариант-тесты compiled == interpreted == naive).
// ============================================================

open System
open System.Globalization
open Datalog.Ast
open Datalog.Unification
open Datalog.Checks
open Datalog.FactIndex

/// Термы структурно различны? (для Neq)
let internal isVar = function Var _ -> true | _ -> false

/// Связать результат агрегата с термом-результатом (Var или Int).
/// Int-результат сравнивается с вычисленным значением (фильтр),
/// Var-результат — связывается. Несовпадение — литерал ложен.
/// Равенство двух заземлённых термов (как Eq интерпретатора).
let internal eqBound (a: Term) (b: Term) : bool =
    match a, b with
    | Int x, Int y -> x = y
    | Dec x, Dec y -> x = y
    | Int x, Dec y -> decimal x = y
    | Dec x, Int y -> x = decimal y
    | Str x, Str y -> x = y
    | Const x, Const y -> x = y
    | _ -> false

let internal bindAggResult (subst: Subst) (result: Term) (value: Term) : Subst list =
    match result with
    | Var v ->
        // Уже связанная переменная результата — СВЕРКА (равенство как у Eq: числовая
        // промоция Int/Dec), а не перезапись; свободная — связывание.
        (match applyNA subst result with
         | Var _ -> [ Map.add v value subst ]
         | bound -> if eqBound bound value then [ subst ] else [])
    | Int n -> if result = value then [ subst ] else []
    | _ -> []

/// Общий каркас агрегатов sum/min/max/avg: перебор фактов, унифицируемых
/// с шаблоном при текущей подстановке (связанные переменные шаблона играют
/// роль группировки — та же схема, что у Count), значения колонки Col
/// собираются в аккумулятор; finish превращает аккумулятор в результат
/// (None — литерал ложен). Не-числовое значение колонки хотя бы в одном
/// факте — литерал ложен для всех агрегатов. emptyOk=true разрешает пустую
/// группу (sum: finish от стартового аккумулятора = 0); для min/max/avg
/// пустая группа — литерал ложен. Читаем fullIdx: стратификация
/// гарантирует обращение к уже завершённому нижнему страту.
/// Обобщённый агрегат: работает с Int и Dec, с промоцией к Dec если нужно.
/// Возвращает Term (Int или Dec) либо ошибку (пустой список).
/// cands — кандидаты из aggCandidates (null — группа пуста).
let internal evalAggNumeric
        (cands: ResizeArray<Atom>)
        (subst: Subst)
        (pattern: Atom)
        (col: Term)
        (result: Term)
        (emptyOk: bool)
        (opInt: int64 list -> int64 option)          // операция для целых чисел
        (opDec: decimal list -> decimal option)      // операция для десятичных
        : Subst list =
    match Option.ofObj cands with
    | None ->
        // Пустая группа: sum даёт нейтральный элемент, остальные — ложь.
        if emptyOk then
            match opInt [] with
            | Some v -> bindAggResult subst result (Ast.Int v)
            | None -> []
        else []
    | Some cands ->
        // Сканируем значения и определяем, есть ли Dec.
        let values = ResizeArray<Term>()
        let mutable hasNumeric = true
        let mutable hasDec = false
        for fact in cands do
            match unifyAtoms pattern fact subst with
            | None -> ()
            | Some s ->
                match apply s col with
                | Ast.Int v -> values.Add (Ast.Int v)
                | Ast.Dec v -> values.Add (Ast.Dec v); hasDec <- true
                | _ -> hasNumeric <- false   // не число — агрегат не определён

        if not hasNumeric then []
        elif values.Count = 0 && not emptyOk then []
        else if hasDec then
            // Промоция к Decimal: преобразуем Int в Dec.
            let decValues =
                values
                |> Seq.map (function
                    | Ast.Int i -> decimal i
                    | Ast.Dec d -> d
                    | _ -> 0m)  // защита (уже проверили выше)
                |> List.ofSeq
            match opDec decValues with
            | Some v -> bindAggResult subst result (Ast.Dec v)
            | None -> []
        else
            // Все значения целые.
            let intValues =
                values
                |> Seq.map (function Ast.Int i -> i | _ -> 0L)
                |> List.ofSeq
            match opInt intValues with
            | Some v -> bindAggResult subst result (Ast.Int v)
            | None -> []
/// Сопоставить шаблон с ЗАЗЕМЛЁННЫМ фактом без промежуточных аллокаций
/// (замена unifyAtoms на горячем пути join: нет List.zip/Option/замыканий;
/// Map аллоцируется только при успешном связывании новой переменной).
/// Семантика строго та же, что у unifyTerms: Int/Dec/Str/Const различны.
let rec internal matchTerms (ps: Term list) (fs: Term list) (subst: Subst) : Subst voption =
    match ps with
    | [] -> (match fs with [] -> ValueSome subst | _ -> ValueNone)
    | p :: pt ->
        match fs with
        | [] -> ValueNone
        | f :: ft ->
            match f with
            | Var _ ->
                // Факт с переменной (не должно быть в модели) — общий путь.
                match unifyTerms p f subst with
                | Some s -> matchTerms pt ft s
                | None -> ValueNone
            | _ ->
                match applyNA subst p with
                | Var v -> matchTerms pt ft (Map.add v f subst)
                | Const a -> (match f with Const b when String.Equals(a, b) -> matchTerms pt ft subst | _ -> ValueNone)
                | Int a -> (match f with Int b when a = b -> matchTerms pt ft subst | _ -> ValueNone)
                | Dec a -> (match f with Dec b when a = b -> matchTerms pt ft subst | _ -> ValueNone)
                | Str a -> (match f with Str b when String.Equals(a, b) -> matchTerms pt ft subst | _ -> ValueNone)

/// Предпроверка без аллокаций: константы шаблона и УЖЕ связанные переменные
/// обязаны совпасть с фактом. Только отвергает (никогда не принимает лишнего:
/// полный matchTerms перепроверяет всё), но отсекает несовпадающих кандидатов
/// ДО аллокации Map на связывании свободных переменных.
let rec internal precheck (ps: Term list) (fs: Term list) (subst: Subst) : bool =
    match ps with
    | [] -> true
    | p :: pt ->
        match fs with
        | [] -> true
        | f :: ft ->
            let ok =
                match f with
                | Var _ -> true
                | _ ->
                    match applyNA subst p with
                    | Var _ -> true
                    | Const a -> (match f with Const b -> String.Equals(a, b) | _ -> false)
                    | Int a -> (match f with Int b -> a = b | _ -> false)
                    | Dec a -> (match f with Dec b -> a = b | _ -> false)
                    | Str a -> (match f with Str b -> String.Equals(a, b) | _ -> false)
            ok && precheck pt ft subst

let internal matchAtom (pattern: Atom) (fact: Atom) (subst: Subst) : Subst voption =
    if precheck pattern.Terms fact.Terms subst then matchTerms pattern.Terms fact.Terms subst
    else ValueNone

/// Один шаг тела для НЕ-Pos литералов: подстановка -> список подстановок.
let internal stepLit
        (fullIdx: Index)
        (isKnown: Atom -> bool)
        (lit: Lit)
        (subst: Subst) : Subst list =

    match lit with
    | Pos _ -> invalidOp "stepLit: Pos обрабатывается в evalBodyIter"
    | Neg atom ->
        // Отрицание: атом должен быть заземлён (безопасность
        // проверена Checks.fs) и ОТСУТСТВОВАТЬ в фактах.
        // Стратификация гарантирует: Neg читает только стабильные
        // (нижние) страты — поэтому проверяем по isKnown, не по дельте.
        let ground = applyToAtom subst atom
        if ground.Terms |> List.exists isVar then []
        elif isKnown ground then []
        else [ subst ]
    | Eq (t1, t2) ->
        // Eq: унификация если хоть один терм переменная; числовое сравнение с промоцией если оба константы.
        let a, b = apply subst t1, apply subst t2
        match a, b with
        // Унификация: если хоть один терм переменная
        | Var _, _ | _, Var _ ->
            (match unifyTerms a b subst with
            | Some s -> [ s ]
            | None -> [])
        // Числовое сравнение с промоцией: если оба числа
        | Int x, Int y when x = y -> [ subst ]
        | Dec x, Dec y when x = y -> [ subst ]
        | Int x, Dec y when decimal x = y -> [ subst ]
        | Dec x, Int y when x = decimal y -> [ subst ]
        // Строки
        | Str x, Str y when x = y -> [ subst ]
        // Константы
        | Const x, Const y when x = y -> [ subst ]
        // Остальное - ложь
        | _ -> []
    | Neq (t1, t2) ->
        // Defense in depth (третий слой после checkQuery на входах
        // и UnsafeQuery в query): обе стороны обязаны быть заземлены.
        // Если переменная всё ещё не связана — литерал ЛОЖЕН, а не
        // «структурно различны» (Var X <> Var Y давал бы ложное true).
        // Neq с численной промоцией: 5 != 5.0 ложно; 5 != 5.1 истинно.
        let a, b = apply subst t1, apply subst t2
        let grounded = function Var _ -> false | _ -> true
        if not (grounded a && grounded b) then []
        else
            let notEqual =
                match a, b with
                // Числа с промоцией
                | Int x, Int y -> x <> y
                | Dec x, Dec y -> x <> y
                | Int x, Dec y -> decimal x <> y
                | Dec x, Int y -> x <> decimal y
                // Строки
                | Str x, Str y -> x <> y
                // Константы
                | Const x, Const y -> x <> y
                // Структурно разные типы
                | _ -> true
            if notEqual then [ subst ] else []
    | Lt (t1, t2) | Gt (t1, t2) | Le (t1, t2) | Ge (t1, t2) ->
        // Сравнения: целые/десятичные числа — численно с промоцией Int->Dec,
        // строки — лексикографически (ordinal, без культуры — детерминированно).
        // Обе стороны должны быть заземлены (safety — Checks.fs; здесь
        // fail-closed: не числа/не строки/переменные → ложь).
        let a, b = apply subst t1, apply subst t2
        let cmp =
            match a, b with
            | Int x, Int y -> Some (compare x y)
            | Dec x, Dec y -> Some (compare x y)
            | Int x, Dec y -> Some (compare (decimal x) y)
            | Dec x, Int y -> Some (compare x (decimal y))
            | Str x, Str y -> Some (String.CompareOrdinal(x, y))
            | _ -> None
        let ok =
            match cmp with
            | None -> false
            | Some c ->
                match lit with
                | Lt _ -> c < 0
                | Gt _ -> c > 0
                | Le _ -> c <= 0
                | Ge _ -> c >= 0
                | _ -> false
        if ok then [ subst ] else []
    | Count (pattern, result) ->
        // Агрегат COUNT: считаем факты, унифицируемые с шаблоном
        // при ТЕКУЩЕЙ подстановке (связанные переменные фильтруют
        // группу, локальные переменные шаблона — «свободные» для
        // подсчёта). Читаем fullIdx: стратификация гарантирует,
        // что агрегат обращается к уже завершённому нижнему страту.
        // Кандидаты — через колоночный индекс по связанной колонке (см. candidates).
        let matches =
            match Option.ofObj (candidates fullIdx subst pattern) with
            | None -> 0
            | Some cands ->
                let mutable n = 0
                for fact in cands do
                    match unifyAtoms pattern fact subst with
                    | Some _ -> n <- n + 1
                    | None -> ()
                n
        bindAggResult subst result (Ast.Int (int64 matches))
    | Sum (pattern, col, result) ->
        // Агрегат SUM: сумма int64/decimal-значений переменной col по фактам,
        // унифицируемым с шаблоном. Не-числовое значение хотя бы
        // в одном факте — литерал ложен. Пустая группа даёт 0.
        evalAggNumeric (candidates fullIdx subst pattern) subst pattern col result true
            (fun vals -> Some (List.sum vals))
            (fun vals -> Some (List.sum vals))
    | Min (pattern, col, result) ->
        // Агрегат MIN: минимум значений колонки. Пустая группа —
        // литерал ложен (у минимума нет нейтрального элемента,
        // как 0 у суммы).
        evalAggNumeric (candidates fullIdx subst pattern) subst pattern col result false
            (fun vals -> if vals.IsEmpty then None else Some (List.min vals))
            (fun vals -> if vals.IsEmpty then None else Some (List.min vals))
    | Max (pattern, col, result) ->
        // Агрегат MAX: максимум значений колонки. Пустая группа —
        // литерал ложен.
        evalAggNumeric (candidates fullIdx subst pattern) subst pattern col result false
            (fun vals -> if vals.IsEmpty then None else Some (List.max vals))
            (fun vals -> if vals.IsEmpty then None else Some (List.max vals))
    | Avg (pattern, col, result) ->
        // Агрегат AVG: среднее — для целых считаем НАЦЕЛО (sum mod count = 0),
        // иначе литерал ложен (без тихого округления).
        // Для decimal: тоже fail-closed при неточном делении (результат не целое).
        // Пустая группа — ложь.
        evalAggNumeric (candidates fullIdx subst pattern) subst pattern col result false
            (fun vals ->
                if vals.IsEmpty then None
                else
                    let sum = List.sum vals
                    let count = int64 vals.Length
                    if sum % count = 0L then Some (sum / count) else None)
            (fun vals ->
                if vals.IsEmpty then None
                else
                    let sum = List.sum vals
                    let count = decimal vals.Length
                    // Проверяем точность деления: сумма * 1 == (сумма / count) * count
                    let avg = sum / count
                    if sum = avg * count then Some avg else None)
    | Arith (result, op, left, right) ->
        // Арифметика (assignment): оба операнда уже заземлены (safety);
        // здесь defense-in-depth — не-число/Var → литерал ложен.
        // Промоция: если хоть один операнд Dec, считаем в decimal, результат Dec.
        // Переполнение decimal или деление на 0 → ложь (fail-closed).
        let a, b = apply subst left, apply subst right
        match a, b with
        | Ast.Int x, Ast.Int y ->
            let tryOp (f: unit -> int64) : int64 option =
                try Some (f ()) with :? OverflowException -> None
            let valueOpt =
                match op with
                | Add -> tryOp (fun () -> Checked.op_Addition x y)
                | Sub -> tryOp (fun () -> Checked.op_Subtraction x y)
                | Mul -> tryOp (fun () -> Checked.op_Multiply x y)
                | Mod -> if y = 0L then None else Some (x % y)
            match valueOpt with
            | None -> []
            | Some v -> bindAggResult subst result (Ast.Int v)
        | Ast.Dec x, Ast.Dec y ->
            let valueOpt =
                try
                    match op with
                    | Add -> Some (x + y)
                    | Sub -> Some (x - y)
                    | Mul -> Some (x * y)
                    | Mod -> if y = 0m then None else Some (x % y)
                with :? OverflowException -> None
            match valueOpt with
            | None -> []
            | Some v -> bindAggResult subst result (Ast.Dec v)
        | Ast.Int x, Ast.Dec y ->
            let xd = decimal x
            let valueOpt =
                try
                    match op with
                    | Add -> Some (xd + y)
                    | Sub -> Some (xd - y)
                    | Mul -> Some (xd * y)
                    | Mod -> if y = 0m then None else Some (xd % y)
                with :? OverflowException -> None
            match valueOpt with
            | None -> []
            | Some v -> bindAggResult subst result (Ast.Dec v)
        | Ast.Dec x, Ast.Int y ->
            let yd = decimal y
            let valueOpt =
                try
                    match op with
                    | Add -> Some (x + yd)
                    | Sub -> Some (x - yd)
                    | Mul -> Some (x * yd)
                    | Mod -> if yd = 0m then None else Some (x % yd)
                with :? OverflowException -> None
            match valueOpt with
            | None -> []
            | Some v -> bindAggResult subst result (Ast.Dec v)
        | _ -> []

/// Потоковое (DFS) вычисление тела: подстановки не накапливаются в списках,
/// каждая полная подстановка сразу отдаётся в emit. Порядок результатов тот же,
/// что у прежнего List.collect-варианта (конкатенация в порядке обхода).
let rec internal evalBodyIter
        (fullIdx: Index)
        (deltaIdx: Index)
        (deltaPos: int)
        (isKnown: Atom -> bool)
        (i: int)
        (goals: Lit list)
        (subst: Subst)
        (emit: Subst -> unit) : unit =
    match goals with
    | [] -> emit subst
    | lit :: rest ->
        match lit with
        | Pos atom ->
            // Join: перебираем факты того же предиката/арности.
            // Semi-naive: цель на позиции deltaPos читает только дельту.
            let idx = if i = deltaPos then deltaIdx else fullIdx
            // Кандидаты: весь предикат или бакет колоночного индекса (см. candidates).
            let src = candidates idx subst atom
            if not (isNull src) then
                // Индексный цикл: ResizeArray растёт только в commit между раундами.
                let n = src.Count
                for j in 0 .. n - 1 do
                    match matchAtom atom src.[j] subst with
                    | ValueSome s -> evalBodyIter fullIdx deltaIdx deltaPos isKnown (i + 1) rest s emit
                    | ValueNone -> ()
        | _ ->
            for s in stepLit fullIdx isKnown lit subst do
                evalBodyIter fullIdx deltaIdx deltaPos isKnown (i + 1) rest s emit

/// Вычислить конъюнкцию литералов слева направо, стартуя с ДАННОГО
/// множества подстановок (why-not фиксирует голову правила).
let internal evalBodyFrom
        (fullIdx: Index)
        (deltaIdx: Index)
        (deltaPos: int)
        (isKnown: Atom -> bool)
        (initial: Subst list)
        (goals: Lit list) : Subst list =
    let acc = ResizeArray<Subst>()
    for s in initial do
        evalBodyIter fullIdx deltaIdx deltaPos isKnown 0 goals s acc.Add
    List.ofSeq acc


/// Вычислить конъюнкцию литералов слева направо (как раньше).
/// Стартовое множество подстановок — пустая подстановка.
let internal evalBodyDelta
        (fullIdx: Index)
        (deltaIdx: Index)
        (deltaPos: int)
        (isKnown: Atom -> bool)
        (goals: Lit list) : Subst list =
    evalBodyFrom fullIdx deltaIdx deltaPos isKnown [ Map.empty ] goals

/// Заземлить голову правила подстановкой.
/// Checks.fs гарантирует, что после тела все переменные головы связаны.
let internal groundHead (rule: Rule) (subst: Subst) : Atom =
    applyToAtom subst rule.Head

// ------------------------------------------------------------
// Join order: жадная перестановка целей по селективности
// ------------------------------------------------------------

/// Приоритет цели Pos при жадном выборе следующей в сегменте: БОЛЬШЕ — раньше
/// (кортеж сравнивается лексикографически):
/// (1) число связанных аргументов (константы + переменные, которые уже
///     связаны переставленным телом к моменту выбора) — «у этого join'а
///     уже есть ключ». Доминирующий фактор.
/// (2) селективность источника: МЕНЬШЕ фактов по (предикат, арность)
///     в полном индексе — раньше (маленькие источники уменьшают перебор).
/// (3) исходная позиция (стабильность, детерминизм) — финальный тай-брейк.
/// Кортеж вместо одной формулы «на глазок»: вычитание factCount и позиции
/// в один int давало ложные тай-ы (1 факт на позиции 1 == 2 факта на 0).
let internal posGoalPriorityBy (count: Name -> int -> int) (boundVars: Set<Name>) (i: int) (atom: Atom) : int * int * int =
    let boundArgs =
        atom.Terms
        |> List.sumBy (function
            | Const _ | Int _ | Dec _ | Str _ -> 1
            | Var v -> if Set.contains v boundVars then 1 else 0)
    let factCount = count atom.Predicate atom.Terms.Length
    (boundArgs, -factCount, -i)

/// Приоритет цели по полному индексу фактов (Atom-индекс интерпретатора).
let internal posGoalPriority (fullIdx: Index) (boundVars: Set<Name>) (i: int) (atom: Atom) : int * int * int =
    posGoalPriorityBy (fun p n -> match fullIdx.TryFind (p, n) with None -> 0 | Some arr -> arr.Count) boundVars i atom

/// Переменные терма (нужны join-order'у ниже и visibleVars запроса).
let internal varsOfTerm = function Var v -> [v] | _ -> []

/// Переменные атома.
let internal varsOfAtom (a: Atom) = a.Terms |> List.collect varsOfTerm

/// Переменные, связываемые литералом (учитываются приоритетом последующих
/// Pos-целей): Pos связывает все свои переменные; Eq — обе стороны; Arith —
/// результат; агрегаты — результат. Neg/Neq/сравнения ничего не связывают
/// (safety требует, чтобы их операнды были связаны ДО них).
let internal varsBoundByLit = function
    | Pos a -> varsOfAtom a
    | Eq (t1, t2) -> varsOfTerm t1 @ varsOfTerm t2
    | Arith (result, _, _, _) -> varsOfTerm result
    | Count (_, result) | Sum (_, _, result) | Min (_, _, result)
    | Max (_, _, result) | Avg (_, _, result) -> varsOfTerm result
    | _ -> []

/// Прочие переменные литерала, НЕ связываемые им (Neg-атом, операнды
/// Neq/сравнений, шаблон и колонка агрегатов, операнды Arith): нужны
/// только visibleVars (вопрос «какие X показывать в ответе»), не для
/// join-order'а.
let internal extraVarsOfLit = function
    | Neg a -> varsOfAtom a
    | Neq (t1, t2) | Lt (t1, t2) | Gt (t1, t2) | Le (t1, t2) | Ge (t1, t2)
        -> varsOfTerm t1 @ varsOfTerm t2
    | Count (a, t) -> varsOfAtom a @ varsOfTerm t
    | Sum (a, c, t) | Min (a, c, t) | Max (a, c, t) | Avg (a, c, t)
        -> varsOfAtom a @ varsOfTerm c @ varsOfTerm t
    | Arith (_, _, l, rr) -> varsOfTerm l @ varsOfTerm rr
    | _ -> []

/// Переставить цели тела для join'а: сегменты подряд идущих Pos-литералов
/// сортируются жадно по селективности, барьерные литералы (Neg, Neq,
/// сравнения, агрегаты, Arith) держат относительный порядок и позиции
/// сегментов. Почему только Pos: (а) safety Checks.fs чувствительна к порядку
/// (not/!=/сравнения/операнды арифметики обязаны быть связаны слева направо),
/// (б) семантика конъюнкции Pos-литералов коммутативна, поэтому модель
/// не меняется (инвариант semi-naive == naive это и проверяет).
/// Возвращает (переставленное тело, отображение old->new индексов).
let internal reorderBodyBy (count: Name -> int -> int) (body: Lit list) : Lit list * Map<int, int> =
    // 1. Сегментация: [Pos, Pos, барьер, Pos, ...] — Pos-блоки между
    //    барьерными литералами. Порядок барьеров и позиции блоков неизменны.
    let segments: int list list =
        let mutable cur: int list = []
        let mutable acc: int list list = []
        body
        |> List.iteri (fun i lit ->
            match lit with
            | Pos _ -> cur <- i :: cur
            | _ ->
                acc <- (List.rev cur) :: acc   // закрываем Pos-блок (может быть пустым)
                acc <- [ i ] :: acc             // барьер — отдельный сегмент
                cur <- [])
        if not cur.IsEmpty then acc <- (List.rev cur) :: acc
        acc |> List.rev
    // 2. Жадная перестановка внутри Pos-сегмента: на каждом шаге выбираем
    //    цель с наибольшим приоритетом (связанные аргументы → селективность
    //    → исходный порядок), обновляем связанные переменные и повторяем.
    let greedySegment (bound0: Set<Name>) (idxs: int list) : int list * Set<Name> =
        let mutable bound = bound0
        let mutable remaining = idxs
        let mutable out: int list = []
        while not remaining.IsEmpty do
            let best =
                remaining
                |> List.maxBy (fun i ->
                    match List.item i body with
                    | Pos a -> posGoalPriorityBy count bound i a
                    | _ -> (Int32.MinValue, Int32.MinValue, Int32.MinValue))
            match List.item best body with
            | Pos a -> bound <- Set.union bound (Set.ofList (varsOfAtom a))
            | _ -> ()
            out <- best :: out
            remaining <- remaining |> List.filter (fun i -> i <> best)
        List.rev out, bound
    // 3. Сборка: идём по сегментам; Pos-сегменты переставляются жадно
    //    (связанность нарастает по переставленному телу, барьеры тоже
    //    вносят связанные переменные), барьеры — на исходных местах.
    //    newOrder — индексы исходного тела в порядке переставленного.
    let mutable newOrder: int list = []
    let mutable bound = Set.empty<Name>
    let newBody =
        segments
        |> List.collect (fun segIdxs ->
            match segIdxs with
            | [] -> []
            | [ i ] when (match List.item i body with Pos _ -> false | _ -> true) ->
                // Барьер: на месте; Eq/Arith/агрегаты связывают свои
                // результаты — учитываем для приоритета следующих целей.
                newOrder <- newOrder @ [ i ]
                bound <- bound |> Set.union (Set.ofList (varsBoundByLit (List.item i body)))
                [ List.item i body ]
            | posIdxs ->
                let reordered, bound' = greedySegment bound posIdxs
                bound <- bound'
                newOrder <- newOrder @ reordered
                reordered |> List.map (fun i -> List.item i body))
    let mapping = newOrder |> List.indexed |> List.map (fun (newIdx, oldIdx) -> oldIdx, newIdx) |> Map.ofList
    newBody, mapping

/// Переставить цели по полному Atom-индексу фактов.
let internal reorderBody (fullIdx: Index) (body: Lit list) : Lit list * Map<int, int> =
    reorderBodyBy (fun p n -> match fullIdx.TryFind (p, n) with None -> 0 | Some arr -> arr.Count) body

// ------------------------------------------------------------
// Стратифицированная материализация модели
// ------------------------------------------------------------

// ------------------------------------------------------------
// Профиль по правилам (--profile-rules)
// ------------------------------------------------------------

/// Счётчики и таймеры одного правила за материализацию. Времена — в тиках
/// Stopwatch; «исключающие»: TCand/TMatch/TStep/TAgg/TEmit не пересекаются,
/// TTotal — всё время тела (включительно), остаток TTotal - сумма = накладные
/// расходы цикла/рекурсии/аллокаций подстановок вне перечисленных замеров.
[<AllowNullLiteral>]
type internal RuleProf(text: string, stratum: int) =
    member _.Text = text
    member _.Stratum = stratum
    [<DefaultValue>] val mutable Calls: int64        // вызовов тела (bootstrap + раунд × дельта-позиция)
    [<DefaultValue>] val mutable GoalEntries: int64  // заходов в Pos-цель (= поисков кандидатов)
    [<DefaultValue>] val mutable Cands: int64        // кандидатов просмотрено (Σ размеров бакетов)
    [<DefaultValue>] val mutable Matched: int64      // из них сопоставилось (подстановок дальше)
    [<DefaultValue>] val mutable Steps: int64        // заходов в не-Pos цели (сравнения/not/арифметика)
    [<DefaultValue>] val mutable Aggs: int64         // заходов в агрегаты
    [<DefaultValue>] val mutable Emits: int64        // полных подстановок (голов до дедупа)
    [<DefaultValue>] val mutable Fresh: int64        // из них новых фактов в модели
    [<DefaultValue>] val mutable TTotal: int64
    [<DefaultValue>] val mutable TBoot: int64        // из TTotal — bootstrap-проход
    [<DefaultValue>] val mutable TCand: int64
    [<DefaultValue>] val mutable TMatch: int64
    [<DefaultValue>] val mutable TStep: int64
    [<DefaultValue>] val mutable TAgg: int64
    [<DefaultValue>] val mutable TEmit: int64

/// Тот же обход, что evalBodyIter, со счётчиками и замерами (отдельная копия:
/// обычный путь остаётся без единой проверки флага на кортеж).
let rec internal evalBodyIterProf
        (p: RuleProf)
        (fullIdx: Index)
        (deltaIdx: Index)
        (deltaPos: int)
        (isKnown: Atom -> bool)
        (i: int)
        (goals: Lit list)
        (subst: Subst)
        (emit: Subst -> unit) : unit =
    match goals with
    | [] ->
        p.Emits <- p.Emits + 1L
        let t0 = Diagnostics.Stopwatch.GetTimestamp()
        emit subst
        p.TEmit <- p.TEmit + (Diagnostics.Stopwatch.GetTimestamp() - t0)
    | lit :: rest ->
        match lit with
        | Pos atom ->
            let idx = if i = deltaPos then deltaIdx else fullIdx
            p.GoalEntries <- p.GoalEntries + 1L
            let t0 = Diagnostics.Stopwatch.GetTimestamp()
            let src = candidates idx subst atom
            p.TCand <- p.TCand + (Diagnostics.Stopwatch.GetTimestamp() - t0)
            if not (isNull src) then
                let n = src.Count
                p.Cands <- p.Cands + int64 n
                for j in 0 .. n - 1 do
                    let t1 = Diagnostics.Stopwatch.GetTimestamp()
                    let r = matchAtom atom src.[j] subst
                    p.TMatch <- p.TMatch + (Diagnostics.Stopwatch.GetTimestamp() - t1)
                    match r with
                    | ValueSome s ->
                        p.Matched <- p.Matched + 1L
                        evalBodyIterProf p fullIdx deltaIdx deltaPos isKnown (i + 1) rest s emit
                    | ValueNone -> ()
        | _ ->
            let isAgg = match lit with Count _ | Sum _ | Min _ | Max _ | Avg _ -> true | _ -> false
            let t0 = Diagnostics.Stopwatch.GetTimestamp()
            let ss = stepLit fullIdx isKnown lit subst
            let dt = Diagnostics.Stopwatch.GetTimestamp() - t0
            if isAgg then
                p.Aggs <- p.Aggs + 1L
                p.TAgg <- p.TAgg + dt
            else
                p.Steps <- p.Steps + 1L
                p.TStep <- p.TStep + dt
            for s in ss do
                evalBodyIterProf p fullIdx deltaIdx deltaPos isKnown (i + 1) rest s emit

/// Накопитель профиля материализации: правила + строки по раундам.
type internal MatProf() =
    member val Rules = ResizeArray<RuleProf>()
    /// (страт, раунд, мс, размер дельты); раунд 0 — bootstrap.
    member val Rounds = ResizeArray<struct (int * int * float * int)>()
    member this.Report (title: string) (totalMs: int64) (info: string -> unit) =
        let ms (ticks: int64) = float ticks * 1000.0 / float Diagnostics.Stopwatch.Frequency
        let all = this.Rules |> Seq.toArray
        let sum f = all |> Array.sumBy (fun (r: RuleProf) -> f r)
        let tot = sum (fun r -> r.TTotal)
        let pct (a: int64) (b: int64) = if b = 0L then 0.0 else 100.0 * float a / float b
        info $"=== профиль правил: {title}; модель {totalMs} мс, тела правил {ms tot:F0} мс ({pct tot (int64 (float totalMs * float Diagnostics.Stopwatch.Frequency / 1000.0)):F0}%%); замеры внутри тел добавляют накладные расходы ==="
        info (sprintf "%-4s %-3s %9s %5s %6s %6s %6s %6s %6s %6s | %10s %10s %10s %10s %10s | %s"
                "№" "стр" "мс" "доля%" "cand%" "match%" "step%" "agg%" "emit%" "рест%" "вызовов" "поисков" "кандидат." "совпало" "голов" "(новых)  правило")
        let top = all |> Array.sortByDescending (fun r -> r.TTotal) |> Array.truncate 14
        for r in top do
            let rest = r.TTotal - r.TCand - r.TMatch - r.TStep - r.TAgg - r.TEmit
            let text = let t = r.Text in if t.Length > 100 then t.Substring(0, 100) + "..." else t
            info (sprintf "%-4d %-3d %9.0f %5.1f %6.1f %6.1f %6.1f %6.1f %6.1f %6.1f | %10d %10d %10d %10d %10d | (%d) %s"
                    (Array.IndexOf(all, r)) r.Stratum (ms r.TTotal) (pct r.TTotal tot)
                    (pct r.TCand r.TTotal) (pct r.TMatch r.TTotal) (pct r.TStep r.TTotal)
                    (pct r.TAgg r.TTotal) (pct r.TEmit r.TTotal) (pct rest r.TTotal)
                    r.Calls r.GoalEntries r.Cands r.Matched r.Emits r.Fresh text)
        info (sprintf "итого по правилам: cand %.1f%%, match %.1f%%, step %.1f%%, agg %.1f%%, emit %.1f%%, рест %.1f%% (рест = цикл/рекурсия/аллокация Map подстановок)"
                (pct (sum (fun r -> r.TCand)) tot) (pct (sum (fun r -> r.TMatch)) tot)
                (pct (sum (fun r -> r.TStep)) tot) (pct (sum (fun r -> r.TAgg)) tot)
                (pct (sum (fun r -> r.TEmit)) tot)
                (pct (tot - sum (fun r -> r.TCand + r.TMatch + r.TStep + r.TAgg + r.TEmit)) tot))
        // По стратам: число раундов, время, длинные хвосты.
        for g in this.Rounds |> Seq.groupBy (fun (struct (s, _, _, _)) -> s) do
            let rounds = snd g |> Seq.toArray
            let t = rounds |> Array.sumBy (fun (struct (_, _, m, _)) -> m)
            let deltas = rounds |> Array.map (fun (struct (_, _, _, d)) -> d)
            let shown = deltas |> Array.truncate 12 |> Array.map string |> String.concat ","
            let more = if deltas.Length > 12 then ",..." else ""
            info $"страт {fst g}: раундов {rounds.Length - 1} (+bootstrap), {t:F0} мс; размер дельты по раундам: {shown}{more}"

