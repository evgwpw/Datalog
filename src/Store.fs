module Datalog.Store

// ============================================================
// Store.fs
// ============================================================
// ИНТЕРНИРОВАНИЕ ТЕРМОВ (вариант 2 из roadmap): таблица символов (TermTable)
// и хранилище фактов по кортежам id (Rel, Store).
//
// Идея: каждому различному терму (константа/число/строка) — целый id; факт
// внутри вычисления — строка из `arity` целых в плоском массиве `int[]`
// (без Atom, без списка термов, без строк на кандидата); хеш и равенство — по int;
// колоночные индексы — Dictionary<int, ...>; множество известных фактов
// (дедупликация, not) — открытая адресация по строкам этого же массива.
// Обратно в Term/Atom — только на границах: итоговая модель Set<Atom>, ответы
// запросов, explain, хеш модели.
//
// СЕМАНТИКА РАВЕНСТВА. Id различает ВИД и значение: Const "a" и Str "a" — разные id,
// Int 1 и Dec 1.0 — разные id (матчинг фактов, как termEq: вид совпадает и значение
// равно). Числовые сравнения/Eq/агрегаты промотируют Int -> Dec по ЗНАЧЕНИЯМ термов
// (TermTable.Term id), не по id (см. Exec.fs).
// Десятичные одного значения, но РАЗНОГО масштаба (1.0 и 1.00) — один и тот же факт
// для Set<Atom>/HashSet<Atom> (равны как decimal), но печатаются по-разному; чтобы
// не менять вывод (первый встреченный вариант), интернирование такие пары не берёт:
// NoIntern -> вычисление идёт прежним путём (Atom-индексы). То же — для фактов с
// переменными (вне допущения плана).
// ============================================================

open System
open System.Collections.Generic
open Datalog.Ast

/// Данные вне допущений интернирования (переменная в факте, десятичные одного значения
/// разного масштаба): вычисление повторяется прежним путём (Atom-индексы).
exception NoIntern of string

/// Таблица символов: терм <-> целый id. Не потокобезопасна (одна материализация/пакет
/// batch идут последовательно); живёт столько, сколько данные, ссылающиеся на её id.
[<AllowNullLiteral>]
type TermTable() =
    let mutable terms : Term[] = Array.zeroCreate 1024
    let mutable kinds : byte[] = Array.zeroCreate 1024
    let mutable texts : string[] = Array.zeroCreate 1024
    let mutable count = 0
    let ints = Dictionary<int64, int>()
    let decs = Dictionary<decimal, int>()
    let consts = Dictionary<string, int>(StringComparer.Ordinal)
    let strs = Dictionary<string, int>(StringComparer.Ordinal)
    let register (t: Term) (k: byte) : int =
        if count = terms.Length then
            let n = count * 2
            Array.Resize(&terms, n)
            Array.Resize(&kinds, n)
            Array.Resize(&texts, n)
        terms.[count] <- t
        kinds.[count] <- k
        count <- count + 1
        count - 1
    /// Число различных термов.
    member _.Count = count
    /// Терм по id.
    member _.Term(id: int) : Term = terms.[id]
    /// Вид терма: 0 — Const, 1 — Int, 2 — Dec, 3 — Str.
    member _.Kind(id: int) : int = int kinds.[id]
    /// Текст терма (Term.ToString), запоминается: хеш модели и рендер строк фактов.
    member _.Text(id: int) : string =
        let s = texts.[id]
        if isNull s then
            let s2 = terms.[id].ToString()
            texts.[id] <- s2
            s2
        else s
    /// id целого (регистрирует при отсутствии).
    member _.InternInt(x: int64) : int =
        match ints.TryGetValue x with
        | true, id -> id
        | _ ->
            let id = register (Int x) 1uy
            ints.[x] <- id
            id
    /// id терма (регистрирует при отсутствии). NoIntern: Var и десятичное того же
    /// значения с другим масштабом.
    member this.Intern(t: Term) : int =
        match t with
        | Int x -> this.InternInt x
        | Const s ->
            match consts.TryGetValue s with
            | true, id -> id
            | _ ->
                let id = register t 0uy
                consts.[s] <- id
                id
        | Str s ->
            match strs.TryGetValue s with
            | true, id -> id
            | _ ->
                let id = register t 3uy
                strs.[s] <- id
                id
        | Dec d ->
            match decs.TryGetValue d with
            | true, id ->
                match terms.[id] with
                | Dec d0 when d0.Scale <> d.Scale -> raise (NoIntern $"десятичные {d0} и {d} равны, но разного масштаба")
                | _ -> id
            | _ ->
                let id = register t 2uy
                decs.[d] <- id
                id
        | Var v -> raise (NoIntern $"переменная {v} в факте")
    /// id терма, если он уже в таблице, иначе -1 (без регистрации и без проверки масштаба).
    member _.TryFind(t: Term) : int =
        let inline get (ok: bool, id: int) = if ok then id else -1
        match t with
        | Int x -> get (ints.TryGetValue x)
        | Const s -> get (consts.TryGetValue s)
        | Str s -> get (strs.TryGetValue s)
        | Dec d -> get (decs.TryGetValue d)
        | Var _ -> -1

/// Хеш строки из n целых (с массива a, смещение off).
let inline internal hashInts (a: int[]) (off: int) (n: int) : int =
    let mutable h = 0x2545F491 + n
    for i in 0 .. n - 1 do
        h <- (h + a.[off + i]) * -1640531535
        h <- h ^^^ (h >>> 15)
    h ^^^ (h >>> 13)

/// Колоночный индекс: значение (id) -> строки с ним в колонке, в порядке вставки.
[<AllowNullLiteral>]
type internal ColIndex() =
    let map = Dictionary<int, int>()
    let mutable rows : int[][] = Array.zeroCreate 16
    let mutable cnt : int[] = Array.zeroCreate 16
    /// Число различных значений.
    member _.Count = map.Count
    /// Номер бакета значения или -1.
    member _.Bid(key: int) : int =
        match map.TryGetValue key with
        | true, b -> b
        | _ -> -1
    member _.RowsOf(b: int) : int[] = rows.[b]
    member _.CountOf(b: int) : int = cnt.[b]
    member _.Add(key: int, row: int) =
        match map.TryGetValue key with
        | true, b ->
            let a = rows.[b]
            let c = cnt.[b]
            if c = a.Length then
                let a2 = Array.zeroCreate (if c < 4 then 4 else c * 2)
                Array.Copy(a, a2, c)
                rows.[b] <- a2
                a2.[c] <- row
            else a.[c] <- row
            cnt.[b] <- c + 1
        | _ ->
            let b = map.Count
            if b = rows.Length then
                Array.Resize(&rows, b * 2)
                Array.Resize(&cnt, b * 2)
            map.[key] <- b
            let a = Array.zeroCreate 2
            a.[0] <- row
            rows.[b] <- a
            cnt.[b] <- 1

/// Набор строк для чтения соединением: плоский массив значений, диапазон строк и
/// колоночные индексы (полное отношение — его видимые строки; дельта — диапазон).
[<AbstractClass; AllowNullLiteral>]
type internal RowSet() =
    abstract Data : int[]
    abstract Arity : int
    /// Первая строка набора.
    abstract Lo : int
    /// Число строк набора.
    abstract Size : int
    /// Колоночный индекс (лениво).
    abstract Col : int -> ColIndex

/// Отношение (предикат/арность): строки-кортежи id + множество для дедупликации.
/// Строки добавляются сразу (TryAdd: дедуп виден немедленно, как knownSet), но
/// ВИДНЫ соединению только после Commit (Vis) — как полный индекс, пополняемый в
/// конце раунда. parent — НЕИЗМЕНЯЕМОЕ базовое отношение слоя EDB (batch): отношение
/// «подъёма» начинается с копии его строк, а принадлежность базовым строкам
/// проверяется через parent (собственное множество хранит только добавленное).
[<AllowNullLiteral>]
type internal Rel(pred: Name, arity: int, parent: Rel) =
    inherit RowSet()
    let mutable data : int[] = Array.zeroCreate (arity * 8)
    let mutable total = 0
    let mutable vis = 0
    let mutable tbl : int[] = Array.zeroCreate 16
    let mutable used = 0
    let cols : ColIndex[] = Array.zeroCreate arity
    do
        if not (isNull parent) then
            data <- Array.zeroCreate (max (arity * 8) (parent.Total * arity + arity * 8))
            Array.Copy(parent.Data, data, parent.Total * arity)
            total <- parent.Total
            vis <- parent.Vis
    let rowEq (r: int) (buf: int[]) : bool =
        let off = r * arity
        let mutable ok = true
        let mutable j = 0
        while ok && j < arity do
            if data.[off + j] <> buf.[j] then ok <- false
            j <- j + 1
        ok
    /// Своя таблица: слот строки buf — занятый (tbl[i] <> 0: строка найдена) либо свободный.
    let findSlot (buf: int[]) : int =
        let mask = tbl.Length - 1
        let mutable i = (hashInts buf 0 arity) &&& mask
        let mutable go = true
        while go do
            let e = tbl.[i]
            if e = 0 then go <- false
            elif rowEq (e - 1) buf then go <- false
            else i <- (i + 1) &&& mask
        i
    let rehash () =
        let old = tbl
        tbl <- Array.zeroCreate (old.Length * 2)
        let mask = tbl.Length - 1
        for e in old do
            if e <> 0 then
                let mutable i = (hashInts data ((e - 1) * arity) arity) &&& mask
                while tbl.[i] <> 0 do i <- (i + 1) &&& mask
                tbl.[i] <- e
    member _.Pred : Name = pred
    member _.Parent : Rel = parent
    /// Всего строк (включая ещё не видимые).
    member _.Total : int = total
    /// Видимых строк (закоммиченных).
    member _.Vis : int = vis
    /// Строк на момент начала вычисления (базовые + собственные факты программы).
    member val InitTotal = 0 with get, set
    override _.Data = data
    override _.Arity = arity
    override _.Lo = 0
    override _.Size = vis
    override _.Col(c: int) : ColIndex =
        match cols.[c] with
        | null ->
            let ci = ColIndex()
            for r in 0 .. vis - 1 do ci.Add(data.[r * arity + c], r)
            cols.[c] <- ci
            ci
        | ci -> ci
    /// Есть ли такая строка (включая невидимые).
    member _.Contains(buf: int[]) : bool =
        (not (isNull parent) && parent.Contains buf)
        || tbl.[findSlot buf] <> 0
    /// Добавить строку, если её нет: true — добавлена.
    member _.TryAdd(buf: int[]) : bool =
        if not (isNull parent) && parent.Contains buf then false
        else
            let slot = findSlot buf
            if tbl.[slot] <> 0 then false
            else
                if (total + 1) * arity > data.Length then Array.Resize(&data, data.Length * 2 + arity)
                Array.Copy(buf, 0, data, total * arity, arity)
                total <- total + 1
                tbl.[slot] <- total
                used <- used + 1
                if used * 2 > tbl.Length then rehash ()
                true
    /// Сделать добавленные строки видимыми (и внести их в уже построенные колоночные индексы).
    member _.Commit() =
        if vis < total then
            for c in 0 .. arity - 1 do
                match cols.[c] with
                | null -> ()
                | ci -> for r in vis .. total - 1 do ci.Add(data.[r * arity + c], r)
            vis <- total
    /// Строка r как Atom (граница: модель, ответы, explain).
    member _.AtomOf(t: TermTable, r: int) : Atom =
        let mutable l = []
        for j = arity - 1 downto 0 do l <- t.Term(data.[r * arity + j]) :: l
        { Predicate = pred; Terms = l }

/// Диапазон свежих строк отношения (дельта раунда): читается тем же соединением.
[<AllowNullLiteral>]
type internal Delta(rel: Rel, lo: int, hi: int) =
    inherit RowSet()
    let data = rel.Data   // строки [lo, hi) закоммичены; дальнейший рост rel их не меняет
    let arity = rel.Arity
    let cols : ColIndex[] = Array.zeroCreate arity
    member _.Rel = rel
    override _.Data = data
    override _.Arity = arity
    override _.Lo = lo
    override _.Size = hi - lo
    override _.Col(c: int) : ColIndex =
        match cols.[c] with
        | null ->
            let ci = ColIndex()
            for r in lo .. hi - 1 do ci.Add(data.[r * arity + c], r)
            cols.[c] <- ci
            ci
        | ci -> ci

/// Дельты раунда по (предикат, арность).
[<AllowNullLiteral>]
type internal DeltaSet() =
    let d = Dictionary<struct (Name * int), Delta>()
    member _.Add(rel: Rel, lo: int, hi: int) = d.[struct (rel.Pred, rel.Arity)] <- Delta(rel, lo, hi)
    member _.Find(pred: Name, arity: int) : Delta =
        match d.TryGetValue(struct (pred, arity)) with
        | true, x -> x
        | _ -> null
    member _.Values : seq<Delta> = d.Values :> seq<Delta>

/// Хранилище фактов вычисления: свои отношения + базовые слои EDB (общие, неизменяемые).
/// Отношение ключа, которого нет в своём слое, читается из базового; добавление в
/// предикат базового слоя «поднимает» ключ (копия строк в своё отношение).
[<AllowNullLiteral>]
type internal Store(table: TermTable, baseRels: Dictionary<struct (Name * int), Rel>) =
    let own = Dictionary<struct (Name * int), Rel>()
    let ownList = ResizeArray<Rel>()
    member _.Table : TermTable = table
    /// Собственные отношения (в порядке создания).
    member _.OwnRels : ResizeArray<Rel> = ownList
    /// Собственных фактов в хранилище (программа + выведенные, без базовых слоёв).
    member val OwnCount = 0 with get, set
    /// Отношение для чтения (своё, иначе базовое) или null.
    member _.Find(pred: Name, arity: int) : Rel =
        match own.TryGetValue(struct (pred, arity)) with
        | true, r -> r
        | _ ->
            if isNull baseRels then null
            else
                match baseRels.TryGetValue(struct (pred, arity)) with
                | true, r -> r
                | _ -> null
    /// Своё отношение для добавления (создаётся; из базового слоя — подъёмом копией).
    member _.GetOwn(pred: Name, arity: int) : Rel =
        match own.TryGetValue(struct (pred, arity)) with
        | true, r -> r
        | _ ->
            let par =
                if isNull baseRels then null
                else
                    match baseRels.TryGetValue(struct (pred, arity)) with
                    | true, r -> r
                    | _ -> null
            let r = Rel(pred, arity, par)
            own.[struct (pred, arity)] <- r
            ownList.Add r
            r
    /// Известна ли строка (в том числе ещё не видимая).
    member this.Contains(pred: Name, arity: int, buf: int[]) : bool =
        let r = this.Find(pred, arity)
        not (isNull r) && r.Contains buf
    /// Добавить Atom как факт (интернирование); true — факта не было.
    member this.AddAtom(a: Atom) : bool =
        let arity = a.Terms.Length
        let buf : int[] = Array.zeroCreate arity
        let mutable j = 0
        for t in a.Terms do
            buf.[j] <- table.Intern t
            j <- j + 1
        let r = this.GetOwn(a.Predicate, arity)
        if r.TryAdd buf then
            this.OwnCount <- this.OwnCount + 1
            true
        else false
    /// Закоммитить все собственные отношения.
    member _.CommitAll() =
        for r in ownList do r.Commit()
    /// Отметить текущее число строк как начальное (дальше — выведенные).
    member _.MarkInit() =
        for r in ownList do r.InitTotal <- r.Total
