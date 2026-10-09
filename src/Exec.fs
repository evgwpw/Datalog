module Datalog.Exec

// ============================================================
// Exec.fs
// ============================================================
// ИСПОЛНЕНИЕ скомпилированного плана (Plan.fs) над ИНТЕРНИРОВАННЫМИ фактами
// (Store.fs): DFS по операциям с ОДНИМ изменяемым массивом слотов int[] (id термов) —
// без Map-подстановки, без Term и списков на кандидата, без аллокаций на кортеж
// (голова пишется в буфер и сразу уходит в множество известных строк отношения).
//
// prepare превращает план над Term (Plan.fs) в план над id: константы сопоставления
// (Pos, not, Eq-связывание, голова) интернируются в таблице символов; операнды
// Eq/Neq/сравнений/арифметики остаются Term (они сравниваются по ЗНАЧЕНИЮ с числовой
// промоцией Int/Dec — не по id), поэтому такие константы в таблицу не попадают.
//
// Порядок обхода и результатов — как у Interp.evalBodyIter и прежнего Exec на Atom:
// кандидаты — те же (тот же выбор колонки индекса и порог 32), цели идут в том же
// порядке, голова собирается на каждой полной подстановке. Записи слотов Pos/Eq
// «мёртвы» до своей цели (статическая связанность), поэтому откат при возврате нужен
// только там, где операция может ПЕРЕЗАПИСАТЬ уже связанный слот (результат
// арифметики/агрегата — как Map.add в интерпретаторе).
// ============================================================

open System
open Datalog.Ast
open Datalog.Unification
open Datalog.Plan
open Datalog.Store

/// Источник значения: слот (Slot >= 0), константа (Slot = -1: Id — её id, если он нужен,
/// T — сам терм), Slot = -2 — переменная нигде не связана (только Col агрегата).
[<Struct>]
type internal XSrc = { Slot: int; Id: int; T: Term }

type internal XPos =
    { XPred: Name
      XArity: int
      XKinds: int[]
      XSlots: int[]
      XConsts: int[]
      XLookupCol: int
      XLookupCols: int[]
      XLookupSrcs: XSrc[] }

type internal XRes =
    | XSlot of slot: int
    | XCheck of slot: int
    | XFilter of result: Term

type internal XAgg =
    { AKind: int
      APat: XPos
      ACol: XSrc
      ARes: XRes }

type internal XOp =
    | XPosOp of XPos
    | XEqCheck of XSrc * XSrc
    | XEqBind of slot: int * XSrc
    | XNeq of XSrc * XSrc
    | XCmp of kind: int * XSrc * XSrc
    | XNeg of pred: Name * XSrc[]
    | XArith of ArithOp * XSrc * XSrc * XRes
    | XAggOp of XAgg
    | XFail

/// План над id: операции, число слотов, переменные тела (для запросов), голова.
type internal XPlan =
    { Ops: XOp[]
      NSlots: int
      Bound: (Name * int)[]
      HeadPred: Name
      HeadSrc: XSrc[] }

/// Превратить план (Plan.fs) в план над id таблицы символов. NoIntern — константа плана
/// (десятичная) равна значению в таблице, но другого масштаба: правило считает прежний путь.
let internal prepare (table: TermTable) (plan: RulePlan) : XPlan =
    let none = Unchecked.defaultof<Term>
    let termSrc (s: Src) : XSrc = { Slot = s.Slot; Id = -1; T = s.Const }
    let idSrc (s: Src) : XSrc =
        if s.Slot = -1 then { Slot = -1; Id = table.Intern s.Const; T = s.Const }
        else { Slot = s.Slot; Id = -1; T = none }
    let pos (p: PosOp) : XPos =
        { XPred = p.Pred
          XArity = p.Arity
          XKinds = p.Kinds
          XSlots = p.Slots
          XConsts = Array.init p.Arity (fun j -> if p.Kinds.[j] = 2 then table.Intern p.Consts.[j] else -1)
          XLookupCol = p.LookupCol
          XLookupCols = p.LookupCols
          XLookupSrcs = p.LookupSrcs |> Array.map idSrc }
    let res (r: ResKind) : XRes =
        match r with
        | RSlot s -> XSlot s
        | RCheck s -> XCheck s
        | RFilter c -> XFilter c
    let ops =
        plan.Ops
        |> Array.map (fun op ->
            match op with
            | OPos p -> XPosOp (pos p)
            | OEqCheck (a, b) -> XEqCheck (termSrc a, termSrc b)
            | OEqBind (slot, a) -> XEqBind (slot, idSrc a)
            | ONeq (a, b) -> XNeq (termSrc a, termSrc b)
            | OCmp (k, a, b) -> XCmp (k, termSrc a, termSrc b)
            | ONeg (pred, ss) -> XNeg (pred, ss |> Array.map idSrc)
            | OArith (o, a, b, r) -> XArith (o, termSrc a, termSrc b, res r)
            | OAgg g -> XAggOp { AKind = g.Kind; APat = pos g.Pat; ACol = termSrc g.Col; ARes = res g.Result }
            | OFail -> XFail)
    { Ops = ops
      NSlots = plan.NSlots
      Bound = plan.Bound
      HeadPred = (match plan.Head with Some h -> h.Predicate | None -> "")
      HeadSrc = plan.HeadSrc |> Array.map idSrc }

/// Eq двух связанных термов: числа — с промоцией, строки/константы — по виду.
let private eqValues (a: Term) (b: Term) : bool =
    match a, b with
    | Int x, Int y -> x = y
    | Dec x, Dec y -> x = y
    | Int x, Dec y -> decimal x = y
    | Dec x, Int y -> x = decimal y
    | Str x, Str y -> x = y
    | Const x, Const y -> x = y
    | _ -> false

/// Neq двух связанных термов (разные типы — «не равны»).
let private neqValues (a: Term) (b: Term) : bool =
    match a, b with
    | Int x, Int y -> x <> y
    | Dec x, Dec y -> x <> y
    | Int x, Dec y -> decimal x <> y
    | Dec x, Int y -> x <> decimal y
    | Str x, Str y -> x <> y
    | Const x, Const y -> x <> y
    | _ -> true

/// Сравнение: <, >, <=, >= (0..3); не числа/не строки — ложь.
let private cmpValues (kind: int) (a: Term) (b: Term) : bool =
    let inline test (c: int) =
        match kind with
        | 0 -> c < 0
        | 1 -> c > 0
        | 2 -> c <= 0
        | _ -> c >= 0
    match a, b with
    | Int x, Int y -> test (compare x y)
    | Dec x, Dec y -> test (compare x y)
    | Int x, Dec y -> test (compare (decimal x) y)
    | Dec x, Int y -> test (compare x (decimal y))
    | Str x, Str y -> test (String.CompareOrdinal(x, y))
    | _ -> false

/// Арифметика (как Arith в Interp.stepLit): промоция к decimal, переполнение и
/// деление на 0 — ложь (ValueNone).
let private arith (op: ArithOp) (a: Term) (b: Term) : Term voption =
    match a, b with
    | Int x, Int y ->
        let tryOp (f: unit -> int64) : Term voption =
            try ValueSome (Int (f ())) with :? OverflowException -> ValueNone
        match op with
        | Add -> tryOp (fun () -> Checked.op_Addition x y)
        | Sub -> tryOp (fun () -> Checked.op_Subtraction x y)
        | Mul -> tryOp (fun () -> Checked.op_Multiply x y)
        | Mod -> if y = 0L then ValueNone else ValueSome (Int (x % y))
    | Dec _, Dec _ | Int _, Dec _ | Dec _, Int _ ->
        let x = match a with Dec d -> d | Int i -> decimal i | _ -> 0m
        let y = match b with Dec d -> d | Int i -> decimal i | _ -> 0m
        try
            match op with
            | Add -> ValueSome (Dec (x + y))
            | Sub -> ValueSome (Dec (x - y))
            | Mul -> ValueSome (Dec (x * y))
            | Mod -> if y = 0m then ValueNone else ValueSome (Dec (x % y))
        with :? OverflowException -> ValueNone
    | _ -> ValueNone

/// Кандидаты цели: бакет колоночного индекса (Rows) либо диапазон строк набора (Rows = null).
[<Struct>]
type private Cands = { Rows: int[]; Start: int; N: int; Skip: int }

/// Один прогон плана: слоты, источники кандидатов по целям, обход.
type private Runner(plan: XPlan, store: Store, delta: DeltaSet, deltaPos: int, onSolution: int[] -> unit) =
    let table = store.Table
    let ops = plan.Ops
    let slots : int[] = Array.zeroCreate plan.NSlots
    /// Наборы строк целей (Pos — из дельты на deltaPos, иначе полное отношение; агрегат — полное); null — нет.
    let srcAll : RowSet[] = Array.zeroCreate ops.Length
    /// Брать бакет колоночного индекса (как candidates: >= 32 строк и есть связанная колонка).
    let useCol : bool[] = Array.zeroCreate ops.Length
    /// Колоночные индексы целей — лениво, один раз на прогон.
    let colMaps : ColIndex[] = Array.zeroCreate ops.Length
    /// Выбранная колонка бакета цели (номер в LookupCols) — самая селективная (больше всего ключей).
    let chosen : int[] = Array.zeroCreate ops.Length
    let negRel : Rel[] = Array.zeroCreate ops.Length
    let negBuf : int[][] = Array.zeroCreate ops.Length
    do
        for i in 0 .. ops.Length - 1 do
            match ops.[i] with
            | XPosOp p ->
                let rs : RowSet =
                    if i = deltaPos then (if isNull delta then null else delta.Find(p.XPred, p.XArity) :> RowSet)
                    else store.Find(p.XPred, p.XArity) :> RowSet
                srcAll.[i] <- rs
                useCol.[i] <- not (isNull rs) && rs.Size >= 32 && p.XLookupCol >= 0
            | XAggOp g ->
                // Агрегат читает полное отношение (как stepLit: fullIdx), дельта ему не нужна.
                let rs = store.Find(g.APat.XPred, g.APat.XArity) :> RowSet
                srcAll.[i] <- rs
                useCol.[i] <- not (isNull rs) && rs.Size >= 32 && g.APat.XLookupCol >= 0
            | XNeg (pred, ss) ->
                negRel.[i] <- store.Find(pred, ss.Length)
                negBuf.[i] <- Array.zeroCreate ss.Length
            | _ -> ()

    member private _.TermOf(s: XSrc) : Term = if s.Slot >= 0 then table.Term slots.[s.Slot] else s.T

    /// skip — колонка, по которой выбран бакет: её значение уже равно, сверка не нужна (-1 — нет).
    member private _.Match(p: XPos, data: int[], off: int, skip: int) : bool =
        let kinds = p.XKinds
        let mutable j = 0
        let mutable ok = true
        while ok && j < kinds.Length do
            let f = data.[off + j]
            match kinds.[j] with
            | 0 -> slots.[p.XSlots.[j]] <- f
            | 1 -> ok <- j = skip || slots.[p.XSlots.[j]] = f
            | _ -> ok <- j = skip || p.XConsts.[j] = f
            j <- j + 1
        ok

    /// Записать значение в слот результата, пройти дальше, вернуть прежнее значение.
    member private this.Assign(slot: int, v: int, pc: int) : unit =
        let old = slots.[slot]
        slots.[slot] <- v
        this.Step(pc + 1)
        slots.[slot] <- old

    /// Кандидаты цели pc (Pos или шаблон агрегата) — как candidates интерпретатора.
    member private _.Cand(pc: int, p: XPos, rs: RowSet) : Cands =
        if isNull rs then { Rows = null; Start = 0; N = 0; Skip = -1 }
        elif useCol.[pc] then
            let mutable m = colMaps.[pc]
            if isNull m then
                // Из связанных колонок берём самую селективную: больше различных значений —
                // короче бакеты (первая из равных — как у интерпретатора).
                let cols = p.XLookupCols
                m <- rs.Col cols.[0]
                for k in 1 .. cols.Length - 1 do
                    let m2 = rs.Col cols.[k]
                    if m2.Count > m.Count then
                        m <- m2
                        chosen.[pc] <- k
                colMaps.[pc] <- m
            let ls = p.XLookupSrcs.[chosen.[pc]]
            let key = if ls.Slot >= 0 then slots.[ls.Slot] else ls.Id
            let b = m.Bid key
            if b < 0 then { Rows = null; Start = 0; N = 0; Skip = -1 }
            else { Rows = m.RowsOf b; Start = 0; N = m.CountOf b; Skip = p.XLookupCols.[chosen.[pc]] }
        else { Rows = null; Start = rs.Lo; N = rs.Size; Skip = -1 }

    /// Результат агрегата -> слот/фильтр (bindAggResult интерпретатора).
    member private this.Finish(res: XRes, v: Term, pc: int) : unit =
        match res with
        | XSlot slot -> this.Assign(slot, table.Intern v, pc)
        | XCheck slot -> if eqValues (table.Term slots.[slot]) v then this.Step(pc + 1)
        | XFilter c -> if c = v then this.Step(pc + 1)

    /// Агрегат: перебор кандидатов шаблона, сбор значений колонки (evalAggNumeric интерпретатора).
    member private this.Aggregate(a: XAgg, pc: int) : unit =
        let p = a.APat
        let rs = srcAll.[pc]
        let c = this.Cand(pc, p, rs)
        let data = if isNull rs then null else rs.Data
        let arity = p.XArity
        let inline rowAt (j: int) = (if isNull c.Rows then c.Start + j else c.Rows.[j]) * arity
        if a.AKind = 0 then
            let mutable n = 0
            if not (isNull rs) then
                for j in 0 .. c.N - 1 do
                    if this.Match(p, data, rowAt j, c.Skip) then n <- n + 1
            this.Finish(a.ARes, Int (int64 n), pc)
        elif isNull rs then
            // Пустая группа: sum даёт 0, остальные агрегаты — ложь.
            if a.AKind = 1 then this.Finish(a.ARes, Int 0L, pc)
        else
            let values = ResizeArray<Term>()
            let mutable hasNumeric = true
            let mutable hasDec = false
            for j in 0 .. c.N - 1 do
                if this.Match(p, data, rowAt j, c.Skip) then
                    if a.ACol.Slot = -2 then hasNumeric <- false   // колонка — несвязанная переменная
                    else
                        match this.TermOf a.ACol with
                        | Int _ as t -> values.Add t
                        | Dec _ as t -> values.Add t; hasDec <- true
                        | _ -> hasNumeric <- false
            if hasNumeric && (values.Count > 0 || a.AKind = 1) then
                let n = values.Count
                if hasDec then
                    let dec (t: Term) = match t with Dec d -> d | Int i -> decimal i | _ -> 0m
                    match a.AKind with
                    | 1 ->
                        let mutable s = 0m
                        for t in values do s <- s + dec t
                        this.Finish(a.ARes, Dec s, pc)
                    | 2 ->
                        let mutable m = dec values.[0]
                        for k in 1 .. n - 1 do
                            let d = dec values.[k]
                            if d < m then m <- d
                        this.Finish(a.ARes, Dec m, pc)
                    | 3 ->
                        let mutable m = dec values.[0]
                        for k in 1 .. n - 1 do
                            let d = dec values.[k]
                            if d > m then m <- d
                        this.Finish(a.ARes, Dec m, pc)
                    | _ ->
                        let mutable s = 0m
                        for t in values do s <- s + dec t
                        let count = decimal n
                        let avg = s / count
                        if s = avg * count then this.Finish(a.ARes, Dec avg, pc)
                else
                    let iv (t: Term) = match t with Int i -> i | _ -> 0L
                    match a.AKind with
                    | 1 ->
                        let mutable s = 0L
                        for t in values do s <- s + iv t
                        this.Finish(a.ARes, Int s, pc)
                    | 2 ->
                        let mutable m = iv values.[0]
                        for k in 1 .. n - 1 do
                            let d = iv values.[k]
                            if d < m then m <- d
                        this.Finish(a.ARes, Int m, pc)
                    | 3 ->
                        let mutable m = iv values.[0]
                        for k in 1 .. n - 1 do
                            let d = iv values.[k]
                            if d > m then m <- d
                        this.Finish(a.ARes, Int m, pc)
                    | _ ->
                        let mutable s = 0L
                        for t in values do s <- s + iv t
                        let count = int64 n
                        if s % count = 0L then this.Finish(a.ARes, Int (s / count), pc)

    member this.Step(pc: int) : unit =
        if pc = ops.Length then onSolution slots
        else
            match ops.[pc] with
            | XPosOp p ->
                let rs = srcAll.[pc]
                if not (isNull rs) then
                    let c = this.Cand(pc, p, rs)
                    let data = rs.Data
                    let arity = p.XArity
                    if isNull c.Rows then
                        let mutable r = c.Start * arity
                        for _ in 0 .. c.N - 1 do
                            if this.Match(p, data, r, c.Skip) then this.Step(pc + 1)
                            r <- r + arity
                    else
                        let rows = c.Rows
                        for j in 0 .. c.N - 1 do
                            if this.Match(p, data, rows.[j] * arity, c.Skip) then this.Step(pc + 1)
            | XEqCheck (a, b) -> if eqValues (this.TermOf a) (this.TermOf b) then this.Step(pc + 1)
            | XEqBind (slot, a) ->
                slots.[slot] <- (if a.Slot >= 0 then slots.[a.Slot] else a.Id)
                this.Step(pc + 1)
            | XNeq (a, b) -> if neqValues (this.TermOf a) (this.TermOf b) then this.Step(pc + 1)
            | XCmp (kind, a, b) -> if cmpValues kind (this.TermOf a) (this.TermOf b) then this.Step(pc + 1)
            | XNeg (_, ss) ->
                let rel = negRel.[pc]
                let known =
                    if isNull rel then false
                    else
                        let buf = negBuf.[pc]
                        for k in 0 .. ss.Length - 1 do
                            let s = ss.[k]
                            buf.[k] <- (if s.Slot >= 0 then slots.[s.Slot] else s.Id)
                        rel.Contains buf
                if not known then this.Step(pc + 1)
            | XArith (op, a, b, res) ->
                match arith op (this.TermOf a) (this.TermOf b) with
                | ValueNone -> ()
                | ValueSome v ->
                    match res with
                    | XSlot slot -> this.Assign(slot, table.Intern v, pc)
                    | XCheck slot -> if eqValues (table.Term slots.[slot]) v then this.Step(pc + 1)
                    | XFilter c -> if c = v then this.Step(pc + 1)
            | XAggOp a -> this.Aggregate(a, pc)
            | XFail -> ()

/// Прогон плана правила: каждая полная подстановка -> голова (кортеж id) -> headRel.TryAdd
/// (дедупликация и пополнение сразу; видимость — по Commit). delta/deltaPos — как у
/// Interp.evalBodyIter. Возвращает (число голов, из них новых).
let internal run (plan: XPlan) (store: Store) (delta: DeltaSet) (deltaPos: int) (headRel: Rel) : struct (int64 * int64) =
    let hs = plan.HeadSrc
    let buf : int[] = Array.zeroCreate hs.Length
    let counts : int64[] = Array.zeroCreate 2
    Runner(plan, store, delta, deltaPos,
           fun slots ->
               for k in 0 .. hs.Length - 1 do
                   let s = hs.[k]
                   buf.[k] <- (if s.Slot >= 0 then slots.[s.Slot] else s.Id)
               counts.[0] <- counts.[0] + 1L
               if headRel.TryAdd buf then
                   store.OwnCount <- store.OwnCount + 1
                   counts.[1] <- counts.[1] + 1L).Step 0
    struct (counts.[0], counts.[1])

/// Прогон плана запроса/констрейнта (без головы): список подстановок в порядке обхода
/// (как Interp.evalBodyDelta): Map из переменных, связанных к концу тела.
let internal runSubsts (plan: XPlan) (store: Store) : Subst list =
    let acc = ResizeArray<Subst>()
    let bound = plan.Bound
    let table = store.Table
    Runner(plan, store, null, -1,
           fun slots ->
               let mutable m : Subst = Map.empty
               for (name, s) in bound do m <- Map.add name (table.Term slots.[s]) m
               acc.Add m).Step 0
    List.ofSeq acc
