// ============================================================
// LoadProfile — харнесс замера загрузки CSV-фактов (docs/load-profile.md)
// ============================================================
// Движок НЕ изменяется: используются только публичные функции Datalog.dll
// (Csv.parseCsv/csvTerm/csvAtoms, addFact, Cli.buildDatabaseIn,
// Checks.checkProgramWithConstraints, Evaluator.materializeWithStats/factsHash/
// answerOnFacts). Приватные кусочки (Index, knownSet) воспроизведены КОПИЕЙ кода
// из Evaluator.fs — они помечены "replica" и сверяются с реальным путём
// стадией `real`.
//
// Режимы:
//   stages <data-dir> <rel1,rel2,...> [--live]   поэтапный замер конвейера
//   real   <x.dl> <queries.q> [--live]           те же стадии на реальном Cli-пути
//   micro  <data-dir>                            микро-эксперименты M1-M5 (csvTerm, parseCsv,
//                                                уникальность колонок, интернирование, Atom, Set/HashSet)
//   intern <data-dir>                            M2b отдельно (живая память с интернированием и без)
//   ideas  <data-dir>                            M6-M7: оценки альтернатив (хеш, Index, knownSet, прототип конвейера)
//   hashlive / hashlive2 <data-dir>              M8: живая память вокруг factsHash / потокового хеша
// --live: после каждой стадии GC.GetTotalMemory(true) (искажает время/GC —
//         гонять отдельным прогоном).
// ============================================================
module LoadProfile

open System
open System.IO
open System.Text
open System.Diagnostics
open System.Collections.Generic
open Datalog.Ast

// ---------- инфраструктура стадий ----------
let mutable liveMode = false
let mb (b: int64) = float b / 1048576.0

type Row =
    { Name: string; Ms: float; CpuMs: float; PauseMs: float; AllocMb: float
      G0: int; G1: int; G2: int; HeapMb: float; LiveMb: float; WsMb: float }

let rows = ResizeArray<Row>()

let stage (name: string) (f: unit -> 'a) : 'a =
    let proc = Process.GetCurrentProcess()
    let cpu0 = proc.TotalProcessorTime
    let a0 = GC.GetTotalAllocatedBytes(true)
    let g0, g1, g2 = GC.CollectionCount 0, GC.CollectionCount 1, GC.CollectionCount 2
    let p0 = GC.GetTotalPauseDuration()
    let sw = Stopwatch.StartNew()
    let r = f ()
    sw.Stop()
    let a1 = GC.GetTotalAllocatedBytes(true)
    let p1 = GC.GetTotalPauseDuration()
    let g0', g1', g2' = GC.CollectionCount 0, GC.CollectionCount 1, GC.CollectionCount 2
    proc.Refresh()
    let cpu1 = proc.TotalProcessorTime
    let heap = GC.GetTotalMemory false
    let ws = proc.WorkingSet64
    let live = if liveMode then mb (GC.GetTotalMemory true) else nan
    rows.Add
        { Name = name; Ms = sw.Elapsed.TotalMilliseconds; CpuMs = (cpu1 - cpu0).TotalMilliseconds
          PauseMs = (p1 - p0).TotalMilliseconds; AllocMb = mb (a1 - a0)
          G0 = g0' - g0; G1 = g1' - g1; G2 = g2' - g2
          HeapMb = mb heap; LiveMb = live; WsMb = mb ws }
    r

let printTable () =
    let proc = Process.GetCurrentProcess()
    printfn "| Этап | Время, мс | CPU, мс | GC-пауза, мс | Аллок., МБ | GC 0/1/2 | Heap(false), МБ | Live(GC), МБ | WS, МБ |"
    printfn "|---|---:|---:|---:|---:|---|---:|---:|---:|"
    for r in rows do
        let live = if Double.IsNaN r.LiveMb then "-" else sprintf "%.0f" r.LiveMb
        printfn "| %s | %.0f | %.0f | %.0f | %.0f | %d/%d/%d | %.0f | %s | %.0f |"
            r.Name r.Ms r.CpuMs r.PauseMs r.AllocMb r.G0 r.G1 r.G2 r.HeapMb live r.WsMb
    let tot = rows |> Seq.sumBy (fun r -> r.Ms)
    let alloc = rows |> Seq.sumBy (fun r -> r.AllocMb)
    proc.Refresh()
    printfn "| **Итого** | %.0f | | %.0f | %.0f | %d/%d/%d | | | peak WS %.0f |"
        tot (rows |> Seq.sumBy (fun r -> r.PauseMs)) alloc
        (GC.CollectionCount 0) (GC.CollectionCount 1) (GC.CollectionCount 2) (mb proc.PeakWorkingSet64)

// ---------- replica: Index из Evaluator.fs (private) ----------
type Index() =
    let d = Dictionary<Name * int, ResizeArray<Atom>>()
    let cols = Dictionary<struct (Name * int * int), Dictionary<Term, ResizeArray<Atom>>>()
    let addToCol (col: int) (m: Dictionary<Term, ResizeArray<Atom>>) (a: Atom) =
        let t = List.item col a.Terms
        match m.TryGetValue t with
        | true, arr -> arr.Add a
        | false, _ -> m.[t] <- ResizeArray [| a |]
    let mutable nonGround = false
    member _.Add(a: Atom) =
        if not nonGround && a.Terms |> List.exists (function Var _ -> true | _ -> false) then nonGround <- true
        let key = a.Predicate, a.Terms.Length
        match d.TryGetValue key with
        | true, arr -> arr.Add a
        | false, _ -> d.[key] <- ResizeArray [| a |]
        if cols.Count > 0 then
            for kv in cols do
                let struct (p, n, c) = kv.Key
                if n = a.Terms.Length && p = a.Predicate then addToCol c kv.Value a
    /// Построить колоночный индекс (как Index.Lookup при первом обращении).
    member _.BuildCol(pred: string, arity: int, col: int) =
        let m = Dictionary<Term, ResizeArray<Atom>>()
        match d.TryGetValue((pred, arity)) with
        | true, arr -> for a in arr do addToCol col m a
        | _ -> ()
        cols.[struct (pred, arity, col)] <- m
        m.Count

let indexOfSeq (facts: seq<Atom>) =
    let idx = Index()
    for a in facts do idx.Add a
    idx

// ---------- режим stages ----------
let runStages (dir: string) (rels: string list) =
    let mutable db = Database.Empty
    for rel in rels do
        let path = Path.Combine(dir, rel + ".csv")
        let bytes = stage $"{rel}: File.ReadAllBytes" (fun () -> File.ReadAllBytes path)
        let text = stage $"{rel}: UTF8.GetString" (fun () -> Encoding.UTF8.GetString bytes)
        // После perf/load-opt: один потоковый проход с интернированием (Csv.csvAtomsArray);
        // прежние отдельные стадии parseCsv и «строки -> Atom» больше не существуют.
        let atoms =
            stage $"{rel}: Csv.csvAtomsArray (поток + интернирование)" (fun () ->
                match Datalog.Csv.csvAtomsArray rel None true text with
                | Ok r -> r
                | Error e -> failwith (string e))
        db <- stage $"{rel}: fold addFact (Set.add)" (fun () -> atoms |> Seq.fold Datalog.Evaluator.addFact db)
        // bytes/text/atoms держим живыми до этой точки (как applyCsvImport)
        GC.KeepAlive(bytes); GC.KeepAlive(text); GC.KeepAlive(atoms)
        stage $"{rel}: (конец импорта, временные становятся мусором)" (fun () -> ())
    let facts = db.Facts
    printfn "Фактов в Set: %d" facts.Count
    let errs =
        stage "check: db.Facts |> Seq.toList + checkProgramWithConstraints" (fun () ->
            Datalog.Checks.checkProgramWithConstraints [] (facts |> Seq.toList) [])
    if not errs.IsEmpty then printfn "check errors: %d" errs.Length
    // --- materializeWithStats (replica кусков) ---
    let known = stage "materialize[replica]: knownSet (HashSet) из Set.iter" (fun () ->
                    let h = HashSet<Atom>()
                    facts |> Set.iter (fun a -> h.Add a |> ignore)
                    h)
    let idx = stage "materialize[replica]: fullIdx = Index по db.Facts" (fun () -> indexOfSeq facts)
    // После perf/load-opt: итоговый Set = db.Facts + выведенные (здесь выведенных нет — их список пуст).
    let facts2 = stage "materialize[replica]: Seq.fold Set.add (db.Facts + выведенные)" (fun () ->
                    Seq.fold (fun acc a -> Set.add a acc) facts (Seq.empty<Atom>))
    GC.KeepAlive idx
    // factsHash теперь ленивый и потоковый: считается только при --stats; стадия показывает цену «по требованию».
    let h = stage "materialize[replica]: factsHash (потоковый, ТОЛЬКО по требованию)" (fun () -> Datalog.Evaluator.factsHash facts2)
    printfn "factsHash=%s" h
    GC.KeepAlive known
    let idx2 = stage "answerOnFacts[replica]: Index по модели (теперь один на пакет запросов)" (fun () -> indexOfSeq facts2)
    GC.KeepAlive idx2; GC.KeepAlive facts; GC.KeepAlive facts2
    printTable ()

// ---------- режим real ----------
let runReal (dl: string) (qfile: string) =
    let src = File.ReadAllText dl
    let db =
        stage "Cli.buildDatabaseIn (parse + @csv + checks + стратификация)" (fun () ->
            match Datalog.Cli.buildDatabaseIn (Some (Path.GetDirectoryName(Path.GetFullPath dl))) src with
            | Ok db -> db
            | Error (k, m) -> failwithf "%s: %s" k m)
    printfn "Фактов: %d" db.Facts.Count
    let lim = { Datalog.Evaluator.Limits.Default with MaxFacts = 50_000_000; TimeoutMs = 900_000 }
    let facts, stats =
        stage "Evaluator.materializeWithStats (целиком)" (fun () ->
            match Datalog.Evaluator.materializeWithStats db lim with
            | Ok r -> r
            | Error e -> failwithf "%O" e)
    printfn "stats: %O" stats
    let qline = File.ReadAllLines qfile |> Array.find (fun l -> l.Trim().Length > 0 && not (l.StartsWith "#") && not (l.StartsWith "%"))
    let q = match Datalog.Cli.parseQueryText qline with Ok q -> q | Error e -> failwith e
    let ans = stage "Evaluator.answerOnFacts (1-й запрос; включает factsByPred)" (fun () -> Datalog.Evaluator.answerOnFacts facts q)
    printfn "ответов: %d" ans.Length
    GC.KeepAlive db
    printTable ()

// ============================================================
// micro
// ============================================================
let timeIt (f: unit -> 'a) : 'a * float * float =
    GC.Collect(); GC.WaitForPendingFinalizers(); GC.Collect()
    let a0 = GC.GetTotalAllocatedBytes(true)
    let sw = Stopwatch.StartNew()
    let r = f ()
    sw.Stop()
    r, sw.Elapsed.TotalMilliseconds, mb (GC.GetTotalAllocatedBytes(true) - a0)

let liveMb () = mb (GC.GetTotalMemory true)

let loadText (dir: string) (rel: string) : string =
    Encoding.UTF8.GetString(File.ReadAllBytes(Path.Combine(dir, rel + ".csv")))

let loadAtoms (dir: string) (rel: string) : Atom[] =
    match Datalog.Csv.csvAtoms rel None true (loadText dir rel) with
    | Ok a -> List.toArray a
    | Error e -> failwith (string e)

let microSets (name: string) (atoms: Atom[]) =
    printfn "\n### M1. Построение множества фактов: %s (%d фактов)" name atoms.Length
    printfn "| Способ | Время, мс | Аллок., МБ | Живая добавка, МБ | байт/факт |"
    printfn "|---|---:|---:|---:|---:|"
    let measure (label: string) (build: unit -> obj) =
        let before = liveMb ()
        let r, ms, al = timeIt build
        let after = liveMb ()
        printfn "| %s | %.0f | %.0f | %.0f | %.0f |" label ms al (after - before) ((after - before) * 1048576.0 / float atoms.Length)
        GC.KeepAlive r
    let list = Array.toList atoms
    measure "fold Set.add (как сейчас)" (fun () -> box (atoms |> Array.fold (fun s a -> Set.add a s) Set.empty))
    measure "Set.ofArray" (fun () -> box (Set.ofArray atoms))
    measure "Set.ofList" (fun () -> box (Set.ofList list))
    measure "HashSet<Atom> (дефолтный компаратор)" (fun () -> let h = HashSet<Atom>() in (for a in atoms do h.Add a |> ignore); box h)
    measure "HashSet<Atom>(capacity=n)" (fun () -> let h = HashSet<Atom>(atoms.Length) in (for a in atoms do h.Add a |> ignore); box h)
    measure "HashSet<Atom> HashIdentity.Structural" (fun () -> let h = HashSet<Atom>(HashIdentity.Structural) in (for a in atoms do h.Add a |> ignore); box h)
    measure "Array.Sort(compare) копии (без дерева, без дедупа)" (fun () ->
        let c = Array.copy atoms
        Array.Sort(c, Comparison(fun (x: Atom) y -> compare x y))
        box c)
    measure "ResizeArray<Atom>.AddRange (без дедупа, нижняя граница)" (fun () -> let r = ResizeArray<Atom>(atoms.Length) in r.AddRange atoms; box r)
    GC.KeepAlive list

let colStats (dir: string) (rel: string) =
    let text = loadText dir rel
    let rowsP = match Datalog.Csv.parseCsv text with Ok r -> r | Error e -> failwith (string e)
    let header = snd rowsP.Head |> List.toArray
    let data = rowsP.Tail
    let n = data.Length
    let k = header.Length
    let sets = Array.init k (fun _ -> HashSet<string>(StringComparer.Ordinal))
    let lens = Array.zeroCreate<int64> k
    let uniqLens = Array.zeroCreate<int64> k
    for (_, cells) in data do
        cells |> List.iteri (fun i c ->
            lens.[i] <- lens.[i] + int64 c.Length
            if sets.[i].Add c then uniqLens.[i] <- uniqLens.[i] + int64 c.Length)
    printfn "\n### M2. Уникальность ячеек: %s (%d строк, %d колонок)" rel n k
    printfn "| Колонка | Ячеек | Уникальных | Доля уник., %% | Ср. длина | Строки всех, МБ | Строки уник., МБ |"
    printfn "|---|---:|---:|---:|---:|---:|---:|"
    // размер string в куче: 22 + 2*len (+нулевой символ), выравнивание 8
    let strBytes (len: int64) (cnt: int64) = float (cnt * ((22L + 2L * (len + 1L) + 7L) / 8L * 8L))
    let mutable totAll, totUniq = 0.0, 0.0
    for i in 0 .. k - 1 do
        let avg = float lens.[i] / float n
        let all = strBytes (int64 (Math.Round avg)) (int64 n) / 1048576.0
        let uq =
            strBytes (if sets.[i].Count = 0 then 0L else int64 (Math.Round(float uniqLens.[i] / float sets.[i].Count)))
                     (int64 sets.[i].Count) / 1048576.0
        totAll <- totAll + all; totUniq <- totUniq + uq
        printfn "| %s | %d | %d | %.2f | %.1f | %.0f | %.0f |" header.[i] n sets.[i].Count (100.0 * float sets.[i].Count / float n) avg all uq
    printfn "| **Итого** | %d | %d | | | %.0f | %.0f |" (n * k) (sets |> Array.sumBy (fun s -> s.Count)) totAll totUniq

/// Построить атомы с интернированием (Dictionary<string, Term>) либо без.
let buildAtoms (rel: string) (data: (int * string list) list) (intern: bool) : Atom[] =
    if intern then
        let d = Dictionary<string, Term>(StringComparer.Ordinal)
        let conv (c: string) =
            match d.TryGetValue c with
            | true, t -> t
            | _ -> let t = Datalog.Csv.csvTerm c in d.[c] <- t; t
        data |> List.map (fun (_, cells) -> { Predicate = rel; Terms = cells |> List.map conv }) |> List.toArray
    else
        data |> List.map (fun (_, cells) -> { Predicate = rel; Terms = cells |> List.map Datalog.Csv.csvTerm }) |> List.toArray

/// Временные (text/rows) живут только внутри этой функции.
[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let loadFull (dir: string) (rel: string) (intern: bool) : Atom[] * float =
    let text = loadText dir rel
    let data = match Datalog.Csv.parseCsv text with Ok r -> r.Tail | Error e -> failwith (string e)
    let sw = Stopwatch.StartNew()
    let a = buildAtoms rel data intern
    a, sw.Elapsed.TotalMilliseconds

[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let measureLoad (dir: string) (rel: string) (intern: bool) : float * float * int =
    GC.Collect()
    let before = liveMb ()
    let (atoms, ms) = loadFull dir rel intern
    let after = liveMb ()
    GC.KeepAlive atoms
    after - before, ms, atoms.Length

let microInternLive (dir: string) (rel: string) =
    printfn "
### M2b. Интернирование: живая память Atom[] после импорта, %s" rel
    printfn "| Вариант | build, мс | Живая память Atom[], МБ | байт/факт |"
    printfn "|---|---:|---:|---:|"
    for intern in [ false; true ] do
        let (delta, ms, n) = measureLoad dir rel intern
        printfn "| %s | %.0f | %.0f | %.0f |" (if intern then "intern Dictionary<string,Term>" else "как сейчас") ms delta (delta * 1048576.0 / float n)

let microCompare (dir: string) =
    printfn "\n### M3. Структурное сравнение/хеширование Atom (span)"
    let text = loadText dir "span"
    let data = match Datalog.Csv.parseCsv text with Ok r -> r.Tail |> List.truncate 200_000 | Error e -> failwith (string e)
    let a = buildAtoms "span" data false
    let b = buildAtoms "span" data false          // равные по значению, разные объекты
    let n = a.Length
    let iters = 5_000_000
    let run label (f: int -> int) =
        let _ = f 1000
        let r, ms, al = timeIt (fun () -> f iters)
        printfn "| %s | %.1f | %.0f |" label (ms * 1e6 / float iters) (al * 1048576.0 / float iters)
        GC.KeepAlive r
    printfn "| Операция | нс/оп | байт аллок./оп |"
    printfn "|---|---:|---:|"
    run "a.GetHashCode() (дефолт, структурный)" (fun it -> let mutable s = 0 in (for i in 0 .. it - 1 do s <- s ^^^ a.[i % n].GetHashCode()); s)
    run "hash a (F# generic)" (fun it -> let mutable s = 0 in (for i in 0 .. it - 1 do s <- s ^^^ hash a.[i % n]); s)
    run "a.Equals(b) равные, разные объекты" (fun it -> let mutable s = 0 in (for i in 0 .. it - 1 do (if a.[i % n].Equals(b.[i % n]) then s <- s + 1)); s)
    run "a = b (F# оператор) равные" (fun it -> let mutable s = 0 in (for i in 0 .. it - 1 do (if a.[i % n] = b.[i % n] then s <- s + 1)); s)
    run "compare a b равные (полный обход)" (fun it -> let mutable s = 0 in (for i in 0 .. it - 1 do s <- s + compare a.[i % n] b.[i % n]); s)
    run "compare a b' (различие в 1-м терме Trace)" (fun it -> let mutable s = 0 in (for i in 0 .. it - 1 do s <- s + compare a.[i % n] b.[(i * 7 + 13) % n]); s)
    let t1 = a.[5].Terms |> List.item 0
    let t2 = b.[5].Terms |> List.item 0
    run "Term.Equals Str/Str (32 симв.)" (fun it -> let mutable s = 0 in (for _ in 0 .. it - 1 do (if t1.Equals t2 then s <- s + 1)); s)
    let hs = HashSet<Atom>(a)
    run "HashSet<Atom>.Contains (попадание)" (fun it -> let mutable s = 0 in (for i in 0 .. it - 1 do (if hs.Contains b.[i % n] then s <- s + 1)); s)
    let distinctHash = a |> Array.map (fun x -> x.GetHashCode()) |> Array.distinct |> Array.length
    printfn "\nУникальных GetHashCode на %d атомов: %d (коллизий %d)" n distinctHash (n - distinctHash)
    // число сравнений на вставку при росте до 770k (RB-дерево SortedSet — оценка для AVL Set)
    let mutable cmpCount = 0L
    let cmp = { new IComparer<Atom> with member _.Compare(x, y) = cmpCount <- cmpCount + 1L; compare x y }
    let all = loadAtoms dir "span"
    let s = SortedSet<Atom>(cmp)
    let sw = Stopwatch.StartNew()
    for x in all do s.Add x |> ignore
    printfn "SortedSet (оценка числа сравнений для дерева): %d вставок, %d сравнений (%.1f на вставку), %.0f мс" all.Length cmpCount (float cmpCount / float all.Length) sw.Elapsed.TotalMilliseconds
    let attrs = typeof<Atom>.GetCustomAttributes(false) |> Array.map (fun o -> o.GetType().Name)
    printfn "Атрибуты Atom: %s" (String.Join(", ", attrs))
    printfn "Atom implements IEquatable: %b, IComparable: %b, IStructuralEquatable: %b" (typeof<IEquatable<Atom>>.IsAssignableFrom typeof<Atom>) (typeof<IComparable>.IsAssignableFrom typeof<Atom>) (typeof<System.Collections.IStructuralEquatable>.IsAssignableFrom typeof<Atom>)

let microCsvTerm (dir: string) =
    printfn "\n### M4. Стоимость csvTerm (ячейки span.csv)"
    let text = loadText dir "span"
    let data = match Datalog.Csv.parseCsv text with Ok r -> r.Tail | Error e -> failwith (string e)
    let cells = data |> List.collect snd |> List.toArray
    let byClass = Dictionary<string, ResizeArray<string>>()
    for c in cells do
        let k = match Datalog.Csv.csvTerm c with Int _ -> "Int" | Dec _ -> "Dec" | Const _ -> "Const" | Str _ -> "Str" | Var _ -> "Var"
        match byClass.TryGetValue k with
        | true, l -> l.Add c
        | _ -> byClass.[k] <- ResizeArray [ c ]
    printfn "Ячеек всего: %d" cells.Length
    printfn "| Класс | Ячеек в span | csvTerm нс/ячейку | байт/ячейку | оптим. разбор нс/ячейку | байт/ячейку |"
    printfn "|---|---:|---:|---:|---:|---:|"
    // ОЦЕНОЧНАЯ быстрая версия (только для потолка выигрыша; расхождения сверяются ниже)
    let fastTerm (s: string) : Term =
        let mutable i = 0
        if s.Length > 0 && (s.[0] = '-' || s.[0] = '+') then i <- 1
        let mutable allDigit = s.Length > i
        let mutable j = i
        while allDigit && j < s.Length do
            (if not (Char.IsDigit s.[j]) then allDigit <- false)
            j <- j + 1
        let mutable v = 0L
        if allDigit && Int64.TryParse(s, &v) then Int v
        else
            let mutable d = 0M
            if s.Contains '.' && Decimal.TryParse(s, Globalization.NumberStyles.Number ||| Globalization.NumberStyles.AllowLeadingSign, Globalization.CultureInfo.InvariantCulture, &d) then Dec d
            else
                let mutable ident = s.Length > 0 && Char.IsLower s.[0]
                let mutable k = 1
                while ident && k < s.Length do
                    (let c = s.[k] in if not (Char.IsLetter c || Char.IsDigit c || c = '_') then ident <- false)
                    k <- k + 1
                if ident then Const s else Str s
    let mutable mismatches = 0
    for c in cells do if Datalog.Csv.csvTerm c <> fastTerm c then mismatches <- mismatches + 1
    for kv in byClass do
        let arr = kv.Value.ToArray()
        let reps = max 1 (1_000_000 / arr.Length)
        let nOps = arr.Length * reps
        let _, ms, al = timeIt (fun () -> let mutable x = 0 in (for _ in 1 .. reps do for c in arr do (match Datalog.Csv.csvTerm c with Int _ -> x <- x + 1 | _ -> ())); x)
        let _, ms2, al2 = timeIt (fun () -> let mutable x = 0 in (for _ in 1 .. reps do for c in arr do (match fastTerm c with Int _ -> x <- x + 1 | _ -> ())); x)
        printfn "| %s | %d | %.0f | %.0f | %.0f | %.0f |" kv.Key arr.Length (ms * 1e6 / float nOps) (al * 1048576.0 / float nOps) (ms2 * 1e6 / float nOps) (al2 * 1048576.0 / float nOps)
    let _, msAll, alAll = timeIt (fun () -> let mutable x = 0 in (for c in cells do (match Datalog.Csv.csvTerm c with Int _ -> x <- x + 1 | _ -> ())); x)
    let _, msAll2, _ = timeIt (fun () -> let mutable x = 0 in (for c in cells do (match fastTerm c with Int _ -> x <- x + 1 | _ -> ())); x)
    printfn "\nВсе %d ячеек span.csv: csvTerm %.0f мс (%.0f МБ аллок.), оптимизированный разбор %.0f мс; расхождений: %d" cells.Length msAll alAll msAll2 mismatches

let microParse (dir: string) (rel: string) =
    printfn "\n### M5. parseCsv vs альтернативы (%s)" rel
    let bytes = File.ReadAllBytes(Path.Combine(dir, rel + ".csv"))
    let text = Encoding.UTF8.GetString bytes
    let _, ms1, al1 = timeIt (fun () -> Datalog.Csv.parseCsv text)
    let _, ms2, al2 = timeIt (fun () ->
        let mutable commas = 0
        let mutable lines = 0
        let mutable inq = false
        for c in text do
            if c = '"' then inq <- not inq
            elif not inq && c = ',' then commas <- commas + 1
            elif not inq && c = '\n' then lines <- lines + 1
        commas + lines)
    let _, ms3, al3 = timeIt (fun () ->
        let mutable cnt = 0
        let cells = ResizeArray<string>(16)
        let sb = StringBuilder()
        let mutable inq = false
        for c in text do
            if inq then
                (if c = '"' then inq <- false else sb.Append c |> ignore)
            else
                match c with
                | '"' -> inq <- true
                | ',' -> cells.Add(sb.ToString()); sb.Clear() |> ignore
                | '\n' -> cells.Add(sb.ToString()); sb.Clear() |> ignore; cnt <- cnt + cells.Count; cells.Clear()
                | '\r' -> ()
                | _ -> sb.Append c |> ignore
        cnt)
    let _, msd, ald = timeIt (fun () -> Encoding.UTF8.GetString bytes)
    printfn "| Вариант | мс | Аллок., МБ |"
    printfn "|---|---:|---:|"
    printfn "| Csv.parseCsv (как сейчас, список кортежей) | %.0f | %.0f |" ms1 al1
    printfn "| только проход по символам (потолок скорости) | %.0f | %.0f |" ms2 al2
    printfn "| автомат + ResizeArray на строку + string на ячейку (без списков/кортежей) | %.0f | %.0f |" ms3 al3
    printfn "| (для сравнения) UTF8.GetString | %.0f | %.0f |" msd ald

// ---------- идеи (эксперименты над оценкой выигрыша, не код движка) ----------
/// Потоковый хеш: те же строки и тот же порядок, но без String.concat и UTF8-копии целиком.
let hashStreaming (facts: seq<Atom>) : string =
    let strs = facts |> Seq.map (fun a -> a.ToString()) |> Seq.toArray
    Array.Sort(strs, StringComparer.Ordinal)
    use h = Security.Cryptography.IncrementalHash.CreateHash(Security.Cryptography.HashAlgorithmName.SHA256)
    let nl = [| 10uy |]
    let mutable buf = Array.zeroCreate<byte> 4096
    for i in 0 .. strs.Length - 1 do
        if i > 0 then h.AppendData nl
        let need = Encoding.UTF8.GetMaxByteCount strs.[i].Length
        if buf.Length < need then buf <- Array.zeroCreate need
        let n = Encoding.UTF8.GetBytes(strs.[i], 0, strs.[i].Length, buf, 0)
        h.AppendData(buf, 0, n)
    h.GetHashAndReset() |> Array.take 8 |> Array.map (fun b -> b.ToString "x2") |> String.concat ""

/// Index без кортежа-ключа на каждую вставку и без List.exists на каждый факт (оценка).
type FastIndex() =
    let d = Dictionary<struct (string * int), ResizeArray<Atom>>()
    member _.Add(a: Atom) =
        let key = struct (a.Predicate, (let mutable n = 0 in (for _ in a.Terms do n <- n + 1); n))
        match d.TryGetValue key with
        | true, arr -> arr.Add a
        | false, _ -> d.[key] <- ResizeArray [| a |]

let runIdeas (dir: string) =
    let span = loadAtoms dir "span"
    let ev = loadAtoms dir "ev"
    let all = Array.append span ev
    printfn "
### M6. Куски materialize/хеша: текущие vs альтернативы (span+ev = %d фактов)" all.Length
    printfn "| Вариант | Время, мс | Аллок., МБ |"
    printfn "|---|---:|---:|"
    let set = Set.ofArray all
    let line label f = let r, ms, al = timeIt f in printfn "| %s | %.0f | %.0f |" label ms al; r
    let h1 = line "factsHash (как сейчас)" (fun () -> Datalog.Evaluator.factsHash set)
    let h2 = line "хеш потоковый: массив строк + Array.Sort ordinal + IncrementalHash" (fun () -> hashStreaming set)
    printfn "| (результаты равны: %b; %s) | | |" (h1 = h2) h1
    line "Index (как сейчас, replica) по Set" (fun () -> indexOfSeq set) |> ignore
    line "Index со struct-ключом, без List.exists" (fun () -> let i = FastIndex() in (for a in set do i.Add a); i) |> ignore
    line "knownSet: HashSet<Atom> из Set.iter (как сейчас)" (fun () -> let h = HashSet<Atom>() in set |> Set.iter (fun a -> h.Add a |> ignore); h) |> ignore
    line "knownSet: HashSet<Atom>(capacity=n) из Set.iter" (fun () -> let h = HashSet<Atom>(set.Count) in set |> Set.iter (fun a -> h.Add a |> ignore); h) |> ignore
    line "Seq.fold Set.add Set.empty known (как сейчас, финал модели)" (fun () -> Seq.fold (fun acc a -> Set.add a acc) Set.empty (HashSet<Atom>(all))) |> ignore
    line "Set.add только для 100 000 выведенных к существующему Set" (fun () ->
        let derived = Array.init 100_000 (fun i -> { Predicate = "d"; Terms = [ Int (int64 i); Const "x" ] })
        derived |> Array.fold (fun s a -> Set.add a s) set) |> ignore
    line "Set.contains на каждый из 1.6М фактов (проверка членства)" (fun () -> let mutable c = 0 in (for a in all do if set.Contains a then c <- c + 1); c) |> ignore
    GC.KeepAlive set

/// Потолок «потоковый разбор + интернирование + HashSet» одним проходом по строке.
let microPipeline (dir: string) (rel: string) =
    printfn "\n### M7. Прототип конвейера (стрим-разбор + интернирование + HashSet<Atom>): %s" rel
    let sb = StringBuilder()
    let proto () =
        let bytes = File.ReadAllBytes(Path.Combine(dir, rel + ".csv"))
        let text = Encoding.UTF8.GetString bytes
        let intern = Dictionary<string, Term>(StringComparer.Ordinal)
        let atoms = ResizeArray<Atom>(1 <<< 20)
        let cells = ResizeArray<Term>(16)
        let finish () =
            let c = sb.ToString()
            sb.Clear() |> ignore
            let t = match intern.TryGetValue c with | true, t -> t | _ -> (let t = Datalog.Csv.csvTerm c in intern.[c] <- t; t)
            cells.Add t
        let mutable inq = false
        let mutable first = true
        let mutable rowStarted = false
        for c in text do
            if inq then (if c = '"' then inq <- false else sb.Append c |> ignore)
            else
                match c with
                | '"' -> inq <- true; rowStarted <- true
                | ',' -> finish (); rowStarted <- true
                | '\n' ->
                    if rowStarted then
                        finish ()
                        if first then first <- false
                        else
                            let mutable l = []
                            for i in cells.Count - 1 .. -1 .. 0 do l <- cells.[i] :: l
                            atoms.Add { Predicate = rel; Terms = l }
                        cells.Clear(); rowStarted <- false
                | '\r' -> ()
                | _ -> sb.Append c |> ignore; rowStarted <- true
        let hs = HashSet<Atom>(atoms.Count)
        for a in atoms do hs.Add a |> ignore
        hs.Count
    GC.Collect()
    let p0 = GC.GetTotalPauseDuration()
    let n, ms, al = timeIt proto
    printfn "%d фактов; время (read+decode+разбор+Term+интерн+HashSet) %.0f мс, аллок. %.0f МБ, GC-пауза (вкл. Collect) %.0f мс" n ms al (GC.GetTotalPauseDuration() - p0).TotalMilliseconds

let hashLiveStreamFirst (dir: string) =
    printfn "
### M8b. Живая память после ПОТОКОВОГО хеша (в чистом процессе)"
    let set = Set.ofArray (Array.append (loadAtoms dir "span") (loadAtoms dir "ev"))
    let h2 = hashStreaming set
    GC.Collect(2, GCCollectionMode.Forced, true, true)
    let gi2 = GC.GetGCMemoryInfo().GenerationInfo
    printfn "после hashStreaming (h=%s): gen2=%.0f LOH=%.0f МБ; GetTotalMemory(true)=%.0f МБ" h2 (mb gi2.[2].SizeAfterBytes) (mb gi2.[3].SizeAfterBytes) (liveMb ())
    GC.KeepAlive set

let hashLive (dir: string) =
    printfn "
### M8. Живая память вокруг factsHash (span+ev)"
    let set = Set.ofArray (Array.append (loadAtoms dir "span") (loadAtoms dir "ev"))
    let b = liveMb ()
    let p0 = Process.GetCurrentProcess().WorkingSet64
    let h = Datalog.Evaluator.factsHash set
    let a = GC.GetTotalMemory false |> mb
    let l1 = liveMb ()
    Runtime.GCSettings.LargeObjectHeapCompactionMode <- Runtime.GCLargeObjectHeapCompactionMode.CompactOnce
    GC.Collect(2, GCCollectionMode.Forced, true, true)
    let l2 = liveMb ()
    let info = GC.GetGCMemoryInfo()
    let gi = info.GenerationInfo
    printfn "gen0=%.0f gen1=%.0f gen2=%.0f LOH=%.0f POH=%.0f (МБ после)" (mb gi.[0].SizeAfterBytes) (mb gi.[1].SizeAfterBytes) (mb gi.[2].SizeAfterBytes) (mb gi.[3].SizeAfterBytes) (mb gi.[4].SizeAfterBytes)
    printfn "до: %.0f МБ; сразу после (без GC): %.0f МБ; после GetTotalMemory(true): %.0f МБ; после Collect+LOH compact: %.0f МБ; hash=%s; HeapSize=%.0f МБ Fragmented=%.0f МБ; WS до %.0f" b a l1 l2 h (mb info.HeapSizeBytes) (mb info.FragmentedBytes) (mb p0)
    // то же для потокового варианта (без String.concat по всей модели)
    let h2 = hashStreaming set
    GC.Collect(2, GCCollectionMode.Forced, true, true)
    let gi2 = GC.GetGCMemoryInfo().GenerationInfo
    printfn "после hashStreaming (h=%s): gen2=%.0f LOH=%.0f МБ; GetTotalMemory(true)=%.0f МБ" h2 (mb gi2.[2].SizeAfterBytes) (mb gi2.[3].SizeAfterBytes) (liveMb ())
    GC.KeepAlive set

let runMicro (dir: string) =
    microCsvTerm dir
    microParse dir "span"
    colStats dir "span"
    colStats dir "ev"
    microInternLive dir "span"
    microInternLive dir "ev"
    microCompare dir
    let span = loadAtoms dir "span"
    microSets "span" span
    let ev = loadAtoms dir "ev"
    microSets "ev" ev

[<EntryPoint>]
let main argv =
    liveMode <- Array.contains "--live" argv
    let args = argv |> Array.filter (fun a -> a <> "--live")
    match args with
    | [| "stages"; dir; rels |] -> runStages dir (rels.Split ',' |> Array.toList)
    | [| "real"; dl; q |] -> runReal dl q
    | [| "micro"; dir |] -> runMicro dir
    | [| "ideas"; dir |] -> runIdeas dir; microPipeline dir "span"; microPipeline dir "ev"
    | [| "hashlive"; dir |] -> hashLive dir
    | [| "hashlive2"; dir |] -> hashLiveStreamFirst dir
    | [| "pipe"; dir |] -> microPipeline dir "span"; microPipeline dir "ev"
    | [| "intern"; dir |] -> microInternLive dir "span"; microInternLive dir "ev"
    | _ -> eprintfn "usage: stages <dir> <rel,rel> [--live] | real <x.dl> <q> [--live] | micro <dir>"
    0
