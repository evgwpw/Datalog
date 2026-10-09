module Datalog.FactIndex

// ============================================================
// FactIndex.fs
// ============================================================
// Индекс фактов (Index) и поиск кандидатов (candidates) — общая
// основа интерпретатора (Interp.fs), скомпилированных планов (Plan.fs/
// Exec.fs) и каркаса материализации (Evaluator.fs).
// ============================================================

open System
open Datalog.Ast
open Datalog.Unification

/// Индекс фактов по (предикат, арность) — это и есть «join»:
/// перебираем только факты нужного предиката, а не всё подряд.
/// Мутабельный (Dictionary + ResizeArray): добавление O(1) амортизированно,
/// копий списков нет. Оптимизация памяти: immutable Map со списками на
/// сотнях тысяч фактов порождал O(N^2) аллокаций ячеек и убивал GC.
///
/// Многоуровневый режим (batch, общий индекс EDB): parents — НЕИЗМЕНЯЕМЫЕ базовые
/// слои (по одному на CSV-файл; предикаты слоёв не пересекаются), свой слой хранит
/// только то, что добавила программа. Add никогда не пишет в базовые слои. Чтение:
/// ключ (предикат, арность), которого нет в своём слое, целиком читается из
/// базового слоя, владеющего ключом (его ResizeArray и колоночные индексы делятся
/// между программами); если программа добавила факт в предикат, который есть
/// в базовом слое (редко: собственные факты поверх CSV), ключ «поднимается» —
/// базовый список копируется в свой слой, и дальше он ведёт себя как обычный,
/// поэтому порядок (базовые факты, затем добавленные) тот же, что у единого
/// индекса, без перемешивания слоёв внутри одного списка.
[<AllowNullLiteral>]
type internal Index(parents: Index list) =
    let d = Collections.Generic.Dictionary<Name * int, ResizeArray<Atom>>()
    /// Ленивые колоночные индексы: (предикат, арность, колонка) -> значение -> факты
    /// (в порядке вставки). Строятся при первом обращении и поддерживаются в Add.
    let cols = Collections.Generic.Dictionary<struct (Name * int * int), Collections.Generic.Dictionary<Term, ResizeArray<Atom>>>()
    let addToCol (col: int) (m: Collections.Generic.Dictionary<Term, ResizeArray<Atom>>) (a: Atom) =
        let t = List.item col a.Terms
        match m.TryGetValue t with
        | true, arr -> arr.Add a
        | false, _ -> m.[t] <- ResizeArray [| a |]
    /// Был ли добавлен факт с переменной (тогда колоночный поиск небезопасен).
    let mutable nonGround = false
    // Маршрут ключа к базовому слою, владеющему им (null без базовых слоёв).
    let route : Collections.Generic.Dictionary<Name * int, Index> =
        if parents.IsEmpty then null
        else
            let r = Collections.Generic.Dictionary<Name * int, Index>()
            for p in parents do
                for k in p.Keys do r.[k] <- p
            r
    let parentOf (key: Name * int) : Index =
        if isNull route then null
        else
            match route.TryGetValue key with
            | true, p -> p
            | _ -> null
    new() = Index([])
    member _.Keys : seq<Name * int> = d.Keys :> seq<_>
    member _.NonGround = nonGround || (parents |> List.exists (fun p -> p.NonGround))
    /// Добавить факт в индекс (мутация на месте; базовые слои не затрагиваются).
    member _.Add(a: Atom) =
        if not nonGround && a.Terms |> List.exists (function Var _ -> true | _ -> false) then nonGround <- true
        let key = a.Predicate, a.Terms.Length
        match d.TryGetValue key with
        | true, arr -> arr.Add a
        | false, _ ->
            let par = parentOf key
            if isNull par then d.[key] <- ResizeArray [| a |]
            else
                // Подъём ключа из базового слоя: копия + новый факт.
                let baseArr = (par.TryFind key).Value
                let arr = ResizeArray<Atom>(baseArr.Count + 1)
                arr.AddRange baseArr
                arr.Add a
                d.[key] <- arr
        if cols.Count > 0 then
            for kv in cols do
                let struct (p, n, c) = kv.Key
                if n = a.Terms.Length && p = a.Predicate then addToCol c kv.Value a
    /// Факты по ключу (для join).
    member _.TryFind(key: Name * int) : ResizeArray<Atom> option =
        match d.TryGetValue key with
        | true, arr -> Some arr
        | false, _ ->
            let par = parentOf key
            if isNull par then None else par.TryFind key
    /// Факты предиката/арности с термом t в колонке col (в порядке вставки).
    /// Пустой ResizeArray-синглтон не нужен: возвращаем null при отсутствии.
    member this.Lookup(pred: Name, arity: int, col: int, t: Term) : ResizeArray<Atom> =
        match this.Column(pred, arity, col).TryGetValue t with
        | true, arr -> arr
        | false, _ -> null
    /// Колоночный словарь (значение -> факты) предиката/арности: строится при первом
    /// обращении; для ключа базового слоя — общий словарь этого слоя. Нужен
    /// скомпилированным планам: словарь берётся один раз на прогон правила, а не на
    /// каждый кортеж (Lookup = Column + поиск по значению).
    member this.Column(pred: Name, arity: int, col: int) : Collections.Generic.Dictionary<Term, ResizeArray<Atom>> =
        // Ключа нет в своём слое — читаем базовый (его колоночные индексы общие).
        let par = if isNull route || d.ContainsKey((pred, arity)) then null else parentOf (pred, arity)
        if not (isNull par) then par.Column(pred, arity, col)
        else
            let ck = struct (pred, arity, col)
            match cols.TryGetValue ck with
            | true, m -> m
            | false, _ ->
                let m = Collections.Generic.Dictionary<Term, ResizeArray<Atom>>()
                match d.TryGetValue((pred, arity)) with
                | true, arr -> for a in arr do addToCol col m a
                | _ -> ()
                cols.[ck] <- m
                m
    /// Факты по ключу или null (TryFind без аллокации Option).
    member _.FindArr(pred: Name, arity: int) : ResizeArray<Atom> =
        match d.TryGetValue((pred, arity)) with
        | true, arr -> arr
        | false, _ ->
            let par = parentOf (pred, arity)
            if isNull par then null else par.FindArr(pred, arity)
    member _.Count = d.Count

/// Пустой индекс — НЕ синглтон: Index мутабелен, каждый вызов даёт новый.
let internal emptyIndex () : Index = Index()

/// Построить индекс по последовательности фактов.
let internal indexOfSeq (facts: seq<Atom>) : Index =
    let idx = Index()
    for a in facts do idx.Add a
    idx

/// Индекс фактов по (предикат, арность). Используется в query/explain.
let internal factsByPred (facts: Set<Atom>) : Index = indexOfSeq facts


/// apply без аллокации Option (Map.tryFind на попадании аллоцирует Some).
let rec internal applyNA (subst: Subst) (term: Term) : Term =
    match term with
    | Var v ->
        (match subst.TryGetValue v with
         | true, t -> applyNA subst t
         | _ -> term)
    | _ -> term

/// Кандидаты для шаблона atom при подстановке subst: все факты предиката/арности,
/// а если в шаблоне есть константа/связанная переменная и источник велик — бакет
/// колоночного индекса по первой такой колонке (подмножество в том же порядке
/// вставки, поэтому порядок результатов не меняется). null — кандидатов нет.
/// Общий для join (evalBodyIter) и агрегатов: без индекса агрегат с группировкой
/// по связанной переменной сканировал всё отношение на каждую группу (O(групп × N)).
let internal candidates (idx: Index) (subst: Subst) (atom: Atom) : ResizeArray<Atom> =
    match idx.TryFind(atom.Predicate, atom.Terms.Length) with
    | None -> null
    | Some cands ->
        let mutable src = cands
        if cands.Count >= 32 && not idx.NonGround then
            let mutable col = 0
            let mutable found = false
            let mutable ts = atom.Terms
            while not found && not ts.IsEmpty do
                match applyNA subst ts.Head with
                | Var _ -> col <- col + 1; ts <- ts.Tail
                | bound ->
                    found <- true
                    src <- idx.Lookup(atom.Predicate, atom.Terms.Length, col, bound)
        src

