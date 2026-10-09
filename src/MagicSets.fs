module Datalog.MagicSets

// ============================================================
// MagicSets.fs
// ============================================================
// Magic sets (query-directed вычисление) — чистая трансформация
// Database × Query → Database для ПОЗИТИВНОГО рекурсивного фрагмента.
//
// Идея: вместо материализации всей модели переписываем программу так,
// чтобы bottom-up вычисление порождало только факты, релевантные запросу.
// SIPS — слева направо (как в вычислителе): переменные, связанные
// константами головы/запроса и предыдущими целями тела, считаются bound.
//
// Поддержан только фрагмент: запрос = ОДНА позитивная цель по
// IDB-предикату хотя бы с одной константой; все релевантные правила
// состоят из Pos/Neg-атомов и агрегатов count/sum/min/max/avg (стратифицированное
// отрицание/агрегаты: переписанная программа обязана остаться стратифицируемой,
// иначе None). Агрегат — как not, но с группировкой: связанные слева переменные
// шаблона = ключи группировки (адорнмент + magic-seed, так что p^ad содержит всю
// группу), свободные переменные/колонка локальны, результат связывается агрегатом.
// Сравнения и Arith
// кладутся в правило как есть, из magic-правил исключаются, связываемые ими
// переменные (Eq/Arith) считаются свободными (tainted). Всё остальное (факты у IDB-предиката, нестратифицируемость, неоднозначная
// арность, '$' в пользовательских именах) → None: вызывающая сторона
// обязана использовать обычную материализацию. Корректность важнее охвата.
//
// Имена: адорнированный предикат `p$bf`, magic-предикат `$magic$p$bf`.
// Символ '$' недопустим в пользовательских идентификаторах (проверяется).
// ============================================================

open Datalog.Ast
open Datalog.Checks

exception private Unsupported

let private adornedName (p: Name) (ad: string) : Name = p + "$" + ad
let private magicName (p: Name) (ad: string) : Name = "$magic$" + p + "$" + ad

let private isBound (t: Term) = match t with Var _ -> false | _ -> true

let private varsOf (terms: Term list) : Name list =
    terms |> List.choose (function Var v -> Some v | _ -> None)

/// Адорнмент атома при множестве bound-переменных: константа или
/// bound-переменная = 'b', иначе 'f'.
let private adornment (bound: Set<Name>) (terms: Term list) : string =
    terms
    |> List.map (function
        | Var v when not (Set.contains v bound) -> 'f'
        | _ -> 'b')
    |> Array.ofList
    |> System.String

let private boundArgs (ad: string) (terms: Term list) : Term list =
    List.zip (List.ofSeq ad) terms
    |> List.choose (fun (c, t) -> if c = 'b' then Some t else None)

let private hasDollar (s: string) = s.Contains '$'

/// Агрегат: (шаблон, колонка, результат). Count колонки не имеет.
let private aggParts (lit: Lit) : (Atom * Term option * Term) option =
    match lit with
    | Count (a, r) -> Some (a, None, r)
    | Sum (a, c, r) | Min (a, c, r) | Max (a, c, r) | Avg (a, c, r) -> Some (a, Some c, r)
    | _ -> None

/// Тот же агрегат с заменённым шаблоном.
let private withAggAtom (lit: Lit) (a': Atom) : Lit =
    match lit with
    | Count (_, r) -> Count (a', r)
    | Sum (_, c, r) -> Sum (a', c, r)
    | Min (_, c, r) -> Min (a', c, r)
    | Max (_, c, r) -> Max (a', c, r)
    | Avg (_, c, r) -> Avg (a', c, r)
    | l -> l

/// НЕЗАВИСИМАЯ строгая проверка стратифицируемости (Pos/Neg): нет цикла,
/// проходящего через отрицательное ребро. Не полагаемся на
/// Checks.computeStrata: её лимит раундов может пропустить длинные циклы
/// через отрицание (после переписывания циклы становятся длиннее).
/// Любой не-Pos/Neg литерал считаем нестратифицируемым (fallback).
let private strictlyStratifiable (rules: Rule list) : bool =
    let edges = System.Collections.Generic.Dictionary<Name, ResizeArray<Name>>()
    let negEdges = ResizeArray<Name * Name>()
    for r in rules do
        for lit in r.Body do
            match lit with
            | Eq _ | Neq _ | Lt _ | Gt _ | Le _ | Ge _ | Arith _ -> ()   // не предикатные: рёбер нет
            | Pos _ | Neg _ | Count _ | Sum _ | Min _ | Max _ | Avg _ ->
                let a =
                    match lit with
                    | Pos a | Neg a -> a
                    | _ -> (aggParts lit).Value |> (fun (a, _, _) -> a)
                match edges.TryGetValue r.Head.Predicate with
                | true, l -> l.Add a.Predicate
                | _ -> edges.[r.Head.Predicate] <- ResizeArray [ a.Predicate ]
                // not и агрегат — СТРОГИЕ рёбра (цикл через них недопустим).
                (match lit with Pos _ -> () | _ -> negEdges.Add((r.Head.Predicate, a.Predicate)))
    let reaches (src: Name) (dst: Name) =
        let seen = System.Collections.Generic.HashSet<Name>()
        let st = System.Collections.Generic.Stack<Name>()
        st.Push src
        let mutable found = false
        while not found && st.Count > 0 do
            let x = st.Pop()
            if x = dst then found <- true
            elif seen.Add x then
                match edges.TryGetValue x with
                | true, l -> for y in l do st.Push y
                | _ -> ()
        found
    // not q в правиле для h: цикл есть, если из q достижим h.
    negEdges |> Seq.forall (fun (h, q) -> not (reaches q h))

/// Переписать программу под запрос (magic sets). None — фрагмент не
/// поддержан (вызывающая сторона должна использовать обычную материализацию).
let rewrite (db: Database) (q: Query) : Database option =
    try
        match q.Goals with
        | [ Pos goal ] ->
            let idb = db.Rules |> List.map (fun r -> r.Head.Predicate) |> Set.ofList
            let rulesOf = db.Rules |> List.groupBy (fun r -> r.Head.Predicate) |> Map.ofList
            if not (Set.contains goal.Predicate idb) then raise Unsupported
            // '$' в пользовательских именах — риск конфликта имён.
            if db.Facts |> Seq.exists (fun a -> hasDollar a.Predicate) then raise Unsupported
            for r in db.Rules do
                if hasDollar r.Head.Predicate then raise Unsupported
                for lit in r.Body do
                    match lit with
                    | Pos a | Neg a -> if hasDollar a.Predicate then raise Unsupported
                    | l ->
                        match aggParts l with
                        | Some (a, _, _) -> if hasDollar a.Predicate then raise Unsupported
                        | None -> ()
            if hasDollar goal.Predicate then raise Unsupported
            // У IDB-предиката не должно быть явных фактов (иначе адорнированная
            // копия потеряла бы их): консервативный fallback.
            if db.Facts |> Seq.exists (fun a -> Set.contains a.Predicate idb) then raise Unsupported
            // Исходная программа обязана быть стратифицируемой (иначе plain
            // даст ошибку — пусть её и даст).
            if not (checkStratification db.Rules).IsEmpty then raise Unsupported

            let goalAd = adornment Set.empty goal.Terms
            if not (goalAd.Contains 'b') then raise Unsupported

            let generated = ResizeArray<Rule>()
            let visited = System.Collections.Generic.HashSet<Name * string>()
            let work = System.Collections.Generic.Stack<Name * string>()
            let enqueue (p: Name, ad: string) =
                if visited.Add((p, ad)) then work.Push((p, ad))
            enqueue (goal.Predicate, goalAd)

            while work.Count > 0 do
                let (p, ad) = work.Pop()
                for r in Map.find p rulesOf do
                    // Арность головы обязана совпадать с адорнментом.
                    if r.Head.Terms.Length <> ad.Length then raise Unsupported
                    if r.Body.IsEmpty then raise Unsupported
                    let guard =
                        { Predicate = magicName p ad
                          Terms = boundArgs ad r.Head.Terms }
                    let mutable bound = Set.ofList (varsOf guard.Terms)
                    // Переменные, связанные телом слева направо БЕЗ учёта guard'а
                    // (семантика исходного правила): нужны для локальных
                    // переменных агрегата.
                    let mutable origBound = Set.empty<Name>
                    // Результаты агрегатов: в magic-правила агрегаты не переносятся,
                    // поэтому там эти переменные НЕ связаны -> при адорнировании
                    // считаем их свободными (надмножество magic-множества — корректно).
                    let mutable tainted = Set.empty<Name>
                    let prefix = ResizeArray<Lit>()      // уже адорнированные цели
                    // Neg и агрегаты в magic-правила НЕ переносим: magic-множество
                    // от этого лишь расширяется (надмножество корректно), а
                    // зависимость magic от отрицания/агрегата не создаётся.
                    let magicPrefix () =
                        prefix
                        |> Seq.filter (function
                            | Neg _ | Count _ | Sum _ | Min _ | Max _ | Avg _ -> false
                            // Сравнения/Arith: связываемые ими переменные в magic-правилах
                            // не связаны (tainted); исключение = надмножество = безопасно.
                            | Eq _ | Neq _ | Lt _ | Gt _ | Le _ | Ge _ | Arith _ -> false
                            | _ -> true)
                        |> List.ofSeq
                    // Вызов IDB-предиката: адорнмент (по adBound), magic-правило,
                    // адорнированный атом.
                    let call (adBound: Set<Name>) (a: Atom) : Atom =
                        let rs = Map.find a.Predicate rulesOf
                        if rs |> List.exists (fun x -> x.Head.Terms.Length <> a.Terms.Length) then
                            raise Unsupported
                        let ad' = adornment adBound a.Terms
                        enqueue (a.Predicate, ad')
                        generated.Add
                            { Head = { Predicate = magicName a.Predicate ad'
                                       Terms = boundArgs ad' a.Terms }
                              Body = Pos guard :: magicPrefix ()
                              Source = None }
                        { Predicate = adornedName a.Predicate ad'; Terms = a.Terms }
                    // Терм связан телом слева (семантика исходного правила)?
                    let isBoundIn (t: Term) =
                        match t with
                        | Var v -> Set.contains v origBound
                        | Int _ | Dec _ | Str _ | Const _ -> true
                    // Присваивание: терм обязан быть Var, не связанной ни телом, ни guard'ом
                    // (иначе тип/значение могло бы разойтись с исходным правилом -> fallback).
                    // В magic-правила литерал не попадает -> переменная там свободна (tainted).
                    let bindVar (t: Term) =
                        match t with
                        | Var v when not (Set.contains v bound) ->
                            bound <- Set.add v bound
                            origBound <- Set.add v origBound
                            tainted <- Set.add v tainted
                        | _ -> raise Unsupported
                    for lit in r.Body do
                        match lit with
                        | Pos a | Neg a ->
                            let isNeg = (match lit with Neg _ -> true | _ -> false)
                            // Под not все переменные обязаны быть связаны слева.
                            if isNeg && (varsOf a.Terms |> List.exists (fun v -> not (Set.contains v bound))) then
                                raise Unsupported
                            if Set.contains a.Predicate idb then
                                let a' = call (Set.difference bound tainted) a
                                prefix.Add(if isNeg then Neg a' else Pos a')
                            else
                                prefix.Add lit
                            // Отрицание новых переменных не связывает.
                            if not isNeg then
                                let vs = Set.ofList (varsOf a.Terms)
                                bound <- Set.union bound vs
                                origBound <- Set.union origBound vs
                                // Pos в magic-префиксе связывает эти переменные.
                                tainted <- Set.difference tainted vs
                        | Count _ | Sum _ | Min _ | Max _ | Avg _ ->
                            let (a, col, res) = (aggParts lit).Value
                            let patVars = Set.ofList (varsOf a.Terms)
                            // Колонка — переменная шаблона.
                            (match col with
                             | Some (Var c) -> if not (Set.contains c patVars) then raise Unsupported
                             | Some _ -> raise Unsupported
                             | None -> ())
                            // Ключи группировки (связанные переменные шаблона) обязаны
                            // быть связаны ТЕЛОМ слева, а не только guard'ом головы:
                            // иначе переменная, локальная в исходном правиле, стала бы
                            // ключом группировки.
                            for v in patVars do
                                if Set.contains v bound && not (Set.contains v origBound) then
                                    raise Unsupported
                            // Результат: свежая переменная (не bound, не в шаблоне) или Int.
                            (match res with
                             | Var v ->
                                 if Set.contains v bound || Set.contains v patVars then raise Unsupported
                             | Int _ -> ()
                             | _ -> raise Unsupported)
                            if Set.contains a.Predicate idb then
                                // Адорнмент — по связанным ключам группировки; их bound-аргументы
                                // дают magic-seed, так что p^ad содержит ВСЮ группу.
                                let a' = call (Set.difference bound tainted) a
                                prefix.Add(withAggAtom lit a')
                            else
                                prefix.Add lit
                            // Результат агрегата связывается; локальные переменные шаблона — нет.
                            match res with
                            | Var v ->
                                bound <- Set.add v bound
                                origBound <- Set.add v origBound
                                tainted <- Set.add v tainted
                            | _ -> ()
                        | Neq (t1, t2) | Lt (t1, t2) | Gt (t1, t2) | Le (t1, t2) | Ge (t1, t2) ->
                            // Чистые тесты: обе стороны обязаны быть связаны телом слева.
                            if not (isBoundIn t1 && isBoundIn t2) then raise Unsupported
                            prefix.Add lit
                        | Eq (t1, t2) ->
                            // Обе связаны — тест; ровно одна несвязанная Var — присваивание.
                            if isBoundIn t1 && isBoundIn t2 then ()
                            elif isBoundIn t1 then bindVar t2
                            elif isBoundIn t2 then bindVar t1
                            else raise Unsupported
                            prefix.Add lit
                        | Arith (res, _, l, rr) ->
                            if not (isBoundIn l && isBoundIn rr) then raise Unsupported
                            // Результат: Var обязана быть СВЕЖЕЙ (вычислитель при Var-результате
                            // перезаписывает подстановку, а не тестирует: уже связанная
                            // переменная -> fallback); константа — тест.
                            (match res with
                             | Var _ -> bindVar res
                             | _ -> ())
                            prefix.Add lit
                    // Range restriction: все переменные головы связаны телом.
                    for v in varsOf r.Head.Terms do
                        if not (Set.contains v bound) then raise Unsupported
                    generated.Add
                        { Head = { Predicate = adornedName p ad; Terms = r.Head.Terms }
                          Body = Pos guard :: List.ofSeq prefix
                          Source = None }

            let seed =
                { Predicate = magicName goal.Predicate goalAd
                  Terms = goal.Terms |> List.filter isBound }
            let rules' = generated |> List.ofSeq |> List.distinct
            if not (checkStratification rules').IsEmpty then raise Unsupported
            if not (strictlyStratifiable rules') then raise Unsupported
            Some { db with Facts = Set.add seed db.Facts; Rules = rules' }
        | _ -> None
    with
    | Unsupported -> None
    | _ -> None   // любое неожиданное — fallback (корректность важнее)

/// Вернуть модель переписанной программы к исходным предикатам:
/// magic-факты отбрасываются, адорнированные `p$ad` переименовываются в `p`.
/// Все адорнированные факты — истинные факты p (правила лишь ограничены
/// guard'ами), поэтому объединение по адорнментам корректно.
let restore (facts: Set<Atom>) : Set<Atom> =
    facts
    |> Seq.choose (fun a ->
        let i = a.Predicate.IndexOf '$'
        if i < 0 then Some a
        elif i = 0 then None   // $magic$...
        else Some { a with Predicate = a.Predicate.Substring(0, i) })
    |> Set.ofSeq
