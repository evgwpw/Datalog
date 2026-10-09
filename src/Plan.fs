module Datalog.Plan

// ============================================================
// Plan.fs
// ============================================================
// КОМПИЛЯТОР тела правила в ПЛАН (вариант 1 из roadmap: «RA-план»).
//
// Тело (УЖЕ переставленное reorderBody) один раз превращается в массив
// операций; переменные получают номера СЛОТОВ (массив Term вместо
// Map-подстановки). На каждую цель — ровно одна операция, поэтому индекс
// цели тела = индекс операции (semi-naive: deltaPos — номер операции).
//
// Что решается ПРИ КОМПИЛЯЦИИ (в интерпретаторе — на каждый кортеж):
//  * какие позиции Pos-цели связывают слот, какие сверяются со слотом/константой;
//  * по какой колонке брать колоночный индекс (первая константа/связанная
//    переменная — тот же выбор, что у candidates интерпретатора);
//  * какие Eq связывают переменную, а какие сравнивают; Neq/сравнения/Neg/
//    Arith с несвязанным операндом — заведомо ложь (OFail), как у интерпретатора.
// Статическая связанность: множество связанных переменных в каждой точке тела
// не зависит от пути вычисления (Pos связывает все свои переменные, Eq — одну,
// Arith/агрегат — результат), поэтому она известна при компиляции.
//
// Вне подмножества (compile возвращает null, правило считает интерпретатор):
//  * Eq двух ещё НЕ связанных переменных (алиасинг X -> Y в подстановке);
//  * небезопасная голова (переменная головы не связана телом).
// ============================================================

open System
open System.Collections.Generic
open Datalog.Ast

/// Источник значения: слот (Slot >= 0) или константа (Slot = -1).
/// Slot = -2 (только Col агрегата) — переменная нигде не связана.
[<Struct>]
type Src = { Slot: int; Const: Term }

/// Pos-цель (и шаблон агрегата). Kinds[j]: 0 — связать слот Slots[j] значением факта;
/// 1 — сверить со слотом Slots[j]; 2 — сверить с константой Consts[j].
type PosOp =
    { Pred: Name
      Arity: int
      Kinds: int[]
      Slots: int[]
      Consts: Term[]
      /// Колонка бакета колоночного индекса (первая константа/связанная переменная
      /// на входе в цель); -1 — таких нет, читаем весь предикат.
      LookupCol: int
      LookupSrc: Src
      /// ВСЕ связанные на входе колонки (константы/связанные переменные) и их источники:
      /// при выполнении можно взять бакет любой из них (результат тот же: подмножество в том же
      /// порядке вставки, остальное досверяет Match) — выбирается самая селективная.
      LookupCols: int[]
      LookupSrcs: Src[] }

/// Куда писать результат арифметики/агрегата.
type ResKind =
    /// Записать в слот (значение Var-результата; с откатом при возврате).
    | RSlot of slot: int
    /// Переменная результата УЖЕ связана на входе в литерал: сверка (равенство как у Eq).
    | RCheck of slot: int
    /// Результат — константа Int: сверка (фильтр), слот не пишется.
    | RFilter of result: Term

/// Агрегат: Kind 0 — count, 1 — sum, 2 — min, 3 — max, 4 — avg. Свободные переменные
/// шаблона получают ЛОКАЛЬНЫЕ слоты (после литерала они не связаны). Col — значение
/// колонки для sum/min/max/avg (Slot = -2: переменная нигде не связана — apply
/// оставляет Var, значение «не число»).
type AggOp =
    { Kind: int
      Pat: PosOp
      Col: Src
      Result: ResKind }

type Op =
    | OPos of PosOp
    /// Eq двух связанных: числовое сравнение с промоцией.
    | OEqCheck of Src * Src
    /// Eq: связать слот значением.
    | OEqBind of slot: int * Src
    | ONeq of Src * Src
    /// Сравнение: 0 — <, 1 — >, 2 — <=, 3 — >=.
    | OCmp of kind: int * Src * Src
    | ONeg of pred: Name * Src[]
    | OArith of op: ArithOp * Src * Src * ResKind
    | OAgg of AggOp
    /// Заведомо ложная цель.
    | OFail

/// Скомпилированный план тела правила (или запроса).
[<AllowNullLiteral>]
type RulePlan(body: Lit list, ops: Op[], nslots: int, bound: (Name * int)[], head: Atom option, headSrc: Src[]) =
    /// Тело (переставленное) — для отката на интерпретатор.
    member _.Body = body
    member _.Ops = ops
    member _.NSlots = nslots
    /// Переменные, связанные к концу тела: (имя, слот) — для сборки Subst запроса.
    member _.Bound = bound
    member _.Head = head
    member _.HeadSrc = headSrc

let private noSrc = { Slot = -2; Const = Unchecked.defaultof<Term> }

/// Скомпилировать тело (и голову, если она есть) в план. null — вне подмножества.
let compileBody (body: Lit list) (head: Atom option) : RulePlan =
    let slots = Dictionary<Name, int>()
    let order = ResizeArray<Name * int>()
    let mutable nslots = 0
    let mutable ok = true
    let newSlot () =
        let s = nslots
        nslots <- nslots + 1
        s
    let bindVar (v: Name) : int =
        match slots.TryGetValue v with
        | true, s -> s
        | _ ->
            let s = newSlot ()
            slots.[v] <- s
            order.Add((v, s))
            s
    /// Источник терма в области scope: None — несвязанная переменная.
    let srcIn (scope: Dictionary<Name, int>) (t: Term) : Src option =
        match t with
        | Var v ->
            (match scope.TryGetValue v with
             | true, s -> Some { Slot = s; Const = Unchecked.defaultof<Term> }
             | _ -> None)
        | c -> Some { Slot = -1; Const = c }
    let src (t: Term) = srcIn slots t
    let allSome (ts: Term list) : Src[] option =
        let arr = ts |> List.map src
        if arr |> List.forall Option.isSome then Some (arr |> List.map Option.get |> Array.ofList) else None
    let resKind (result: Term) : ResKind option =
        match result with
        | Var v ->
            (match slots.TryGetValue v with
             | true, s -> Some (RCheck s)
             | _ -> Some (RSlot (bindVar v)))
        | Int _ -> Some (RFilter result)
        | _ -> None   // Dec/Str/Const-результат: bindAggResult всегда ложен
    /// Скомпилировать шаблон атома в области scope. Новые переменные получают слоты
    /// через bindNew (он же регистрирует их в области).
    let pattern (atom: Atom) (scope: Dictionary<Name, int>) (bindNew: Name -> int) : PosOp =
        let n = atom.Terms.Length
        let terms = Array.ofList atom.Terms
        // Колонка индекса — по связанности НА ВХОДЕ в цель (до своих связываний).
        let mutable lookupCol = -1
        let mutable lookupSrc = noSrc
        let cols = ResizeArray<int>()
        let srcs = ResizeArray<Src>()
        for j in 0 .. n - 1 do
            match srcIn scope terms.[j] with
            | Some s ->
                if lookupCol < 0 then lookupCol <- j; lookupSrc <- s
                cols.Add j
                srcs.Add s
            | None -> ()
        let kinds = Array.zeroCreate n
        let sl = Array.zeroCreate n
        let cs : Term[] = Array.zeroCreate n
        for j in 0 .. n - 1 do
            match terms.[j] with
            | Var v ->
                (match scope.TryGetValue v with
                 | true, s -> kinds.[j] <- 1; sl.[j] <- s
                 | _ -> kinds.[j] <- 0; sl.[j] <- bindNew v)
            | c -> kinds.[j] <- 2; cs.[j] <- c
        { Pred = atom.Predicate; Arity = n; Kinds = kinds; Slots = sl; Consts = cs
          LookupCol = lookupCol; LookupSrc = lookupSrc
          LookupCols = cols.ToArray(); LookupSrcs = srcs.ToArray() }
    let ops = ResizeArray<Op>()
    for lit in body do
        if ok then
            match lit with
            | Pos atom -> ops.Add(OPos (pattern atom slots bindVar))
            | Neg atom ->
                (match allSome atom.Terms with
                 | Some ss -> ops.Add(ONeg (atom.Predicate, ss))
                 | None -> ops.Add OFail)   // переменная не связана: not ложно (как stepLit)
            | Eq (t1, t2) ->
                (match src t1, src t2 with
                 | Some a, Some b -> ops.Add(OEqCheck (a, b))
                 | None, Some b ->
                     (match t1 with Var v -> ops.Add(OEqBind (bindVar v, b)) | _ -> ok <- false)
                 | Some a, None ->
                     (match t2 with Var v -> ops.Add(OEqBind (bindVar v, a)) | _ -> ok <- false)
                 | None, None -> ok <- false)   // алиасинг двух свободных переменных
            | Neq (t1, t2) ->
                (match src t1, src t2 with
                 | Some a, Some b -> ops.Add(ONeq (a, b))
                 | _ -> ops.Add OFail)
            | Lt (t1, t2) | Gt (t1, t2) | Le (t1, t2) | Ge (t1, t2) ->
                let kind = match lit with Lt _ -> 0 | Gt _ -> 1 | Le _ -> 2 | _ -> 3
                (match src t1, src t2 with
                 | Some a, Some b -> ops.Add(OCmp (kind, a, b))
                 | _ -> ops.Add OFail)
            | Arith (result, op, l, r) ->
                (match src l, src r with
                 | Some a, Some b ->
                     (match resKind result with
                      | Some rk -> ops.Add(OArith (op, a, b, rk))
                      | None -> ops.Add OFail)
                 | _ -> ops.Add OFail)
            | Count (atom, result) | Sum (atom, _, result) | Min (atom, _, result)
            | Max (atom, _, result) | Avg (atom, _, result) ->
                // Шаблон — в КОПИИ области (свободные переменные локальны); результат — после.
                let scope = Dictionary<Name, int>(slots)
                let pat = pattern atom scope (fun v -> let s = newSlot () in scope.[v] <- s; s)
                let kind, colTerm =
                    match lit with
                    | Count _ -> 0, None
                    | Sum (_, c, _) -> 1, Some c
                    | Min (_, c, _) -> 2, Some c
                    | Max (_, c, _) -> 3, Some c
                    | Avg (_, c, _) -> 4, Some c
                    | _ -> 0, None
                let col =
                    match colTerm with
                    | None -> noSrc
                    | Some c -> (match srcIn scope c with Some s -> s | None -> noSrc)
                (match resKind result with
                 | Some rk -> ops.Add(OAgg { Kind = kind; Pat = pat; Col = col; Result = rk })
                 | None -> ops.Add OFail)
    if not ok then null
    else
        let headSrc =
            match head with
            | None -> Some [||]
            | Some h -> allSome h.Terms
        match headSrc with
        | None -> null   // небезопасная голова — вне подмножества
        | Some hs ->
            RulePlan(body, ops.ToArray(), nslots, order.ToArray(), head, hs)

/// Скомпилировать правило (тело УЖЕ переставлено). null — вне подмножества.
let compileRule (rule: Rule) : RulePlan = compileBody rule.Body (Some rule.Head)

/// Человекочитаемый дизассемблер плана (отладка).
let disassemble (plan: RulePlan) : string =
    let s (x: Src) = if x.Slot >= 0 then "r" + string x.Slot elif x.Slot = -1 then string x.Const else "?"
    let pos (p: PosOp) =
        let args =
            [ for j in 0 .. p.Arity - 1 ->
                match p.Kinds.[j] with
                | 0 -> "->r" + string p.Slots.[j]
                | 1 -> "=r" + string p.Slots.[j]
                | _ -> "=" + string p.Consts.[j] ] |> String.concat " "
        let idx = if p.LookupCol >= 0 then " index[" + string p.LookupCol + "]=" + s p.LookupSrc else ""
        p.Pred + "/" + string p.Arity + " " + args + idx
    let sb = Text.StringBuilder()
    plan.Ops |> Array.iteri (fun i op ->
        let line =
            match op with
            | OPos p -> "POS " + pos p
            | OEqCheck (a, b) -> "EQ " + s a + " " + s b
            | OEqBind (r, a) -> "BIND r" + string r + " := " + s a
            | ONeq (a, b) -> "NEQ " + s a + " " + s b
            | OCmp (k, a, b) ->
                let nm = (match k with 0 -> "<" | 1 -> ">" | 2 -> "<=" | _ -> ">=")
                "CMP" + nm + " " + s a + " " + s b
            | ONeg (p, ts) -> "NOT " + p + "(" + (ts |> Array.map s |> String.concat ", ") + ")"
            | OArith (o, a, b, _) -> "ARITH " + string o + " " + s a + " " + s b
            | OAgg a ->
                let nm = [| "COUNT"; "SUM"; "MIN"; "MAX"; "AVG" |].[a.Kind]
                nm + " " + pos a.Pat + (if a.Kind > 0 then " col=" + s a.Col else "")
            | OFail -> "FAIL"
        sb.AppendLine(string i + ": " + line) |> ignore)
    match plan.Head with
    | Some h -> sb.AppendLine("EMIT " + h.Predicate + "(" + (plan.HeadSrc |> Array.map s |> String.concat ", ") + ")") |> ignore
    | None -> ()
    sb.ToString()
