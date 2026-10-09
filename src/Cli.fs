module Datalog.Cli

// ============================================================
// Cli.fs
// ============================================================
// Однострочный (неинтерактивный) режим для LLM и скриптов.
//
// Синтаксис:
//   datalog run <файл.dl | ->            вычислить модель, вывести факты
//   datalog ask <файл.dl | -?> <запрос>  выполнить запрос и вывести ответы
//   datalog explain <файл.dl | -> <факт> дерево вывода факта
//   datalog check <файл.dl | ->          только проверки (parse+checks), без вычисления
//   datalog batch <прог.dl> [флаги] ...  несколько программ в одном процессе (общий кэш @csv)
//   datalog --repl [файл.dl ...]            интерактивный REPL
//   datalog --help                       справка
//
// Коды выхода:
//   0 — успех (в т.ч. пустой ответ на запрос)
//   1 — ошибка использования/чтения файла (в explain — факт не найден)
//   2 — проблема в самой программе (parse/check) или вычисление
//       (лимиты, нарушение констрейнта)
// batch: итоговый код — максимум кодов заданий (0 < 1 < 2).
// ============================================================

open System
open Datalog.Ast
open Datalog.Parser
open Datalog.Evaluator
open Datalog.Store
open Datalog.Checks
open Datalog.Renderer

/// Разобранные аргументы командной строки.
type CliOptions =
    { Command: string          // "run" | "ask" | "explain" | "check" | "batch" | "repl" | "help"
      Files: string list       // пути к .dl (или ["-"] для stdin); C2: несколько
      Query: string option     // текст запроса (для ask)
      Fact: string option      // текст факта (для explain)
      QueryFile: string option // путь к файлу с текстом запроса (для ask)
      QueriesFile: string option // путь к файлу со списком запросов (для ask)
      FactFile: string option  // путь к файлу с текстом факта (для explain)
      Format: Format
      Limits: Limits
      Stats: bool              // печатать статистику вычисления (--stats)
      Gate: bool               // проверить констрейнты после ask --queries-file (--gate)
      Filter: string option    // пост-фильтр ответов одиночного ask (--filter)
      Engine: Engine option    // движок соединения (--engine compiled|interp); None - умолчание процесса
      Jobs: CliOptions list }  // batch: задания (каждое — разобранный ask), иначе []

let private usage =
    """Использование:
  datalog run <файл.dl ...| ->            вычислить модель, вывести факты
  datalog ask <файл.dl ...| -> <запрос>   выполнить запрос
  datalog ask <файл.dl> --query "?- p(X)."
  datalog ask <файл.dl> --query-file <путь>
  datalog ask <файл.dl> --queries-file <путь>
  datalog explain <файл.dl ...| -> <факт> дерево вывода факта
  datalog explain <файл.dl> --fact "p(a)."
  datalog explain <файл.dl> --fact-file <путь>
  datalog check <файл.dl ...| ->          только проверить (без вычисления)
  datalog --repl [файл.dl ...]            интерактивный REPL
Флаги: -q/--query <запрос>, --query-file <путь>, --queries-file <путь>,
        --fact <факт>, --fact-file <путь>, --filter <спецификация>,
        -f/--format text|json,
        --max-facts N, --max-iterations N, --timeout-ms N, --stats, --gate
См. datalog --help"""

/// Разбить строку манифеста на токены: разделитель — пробельные символы,
/// двойные кавычки группируют токен (путь с пробелами). Обратный слэш НЕ
/// экранирует (Windows-пути пишутся как есть). None — незакрытая кавычка.
let private tokenizeManifestLine (line: string) : string list option =
    let toks = ResizeArray<string>()
    let sb = Text.StringBuilder()
    let mutable inQuote = false
    let mutable has = false
    for c in line do
        if c = '"' then
            inQuote <- not inQuote
            has <- true
        elif Char.IsWhiteSpace c && not inQuote then
            if has then
                toks.Add(sb.ToString())
                sb.Clear() |> ignore
                has <- false
        else
            sb.Append c |> ignore
            has <- true
    if inQuote then None
    else
        if has then toks.Add(sb.ToString())
        Some (List.ofSeq toks)

/// Раскрыть `--manifest <файл>` в плоский список токенов (остальные токены
/// остаются как есть). Строка манифеста обязана начинаться с пути к программе.
let private expandManifests (argv: string[]) : Result<string list, string> =
    let tokens = ResizeArray<string>()
    let mutable err: string option = None
    let mutable i = 1
    while err.IsNone && i < argv.Length do
        let a = argv.[i]
        if a = "--manifest" then
            if i + 1 >= argv.Length then err <- Some "флаг --manifest требует значения"
            else
                i <- i + 1
                let path = argv.[i]
                let lines =
                    try Ok (IO.File.ReadAllLines path)
                    with ex -> Error $"batch --manifest: не удалось прочитать файл '{path}': {ex.Message}"
                match lines with
                | Error m -> err <- Some m
                | Ok lines ->
                    for n in 0 .. lines.Length - 1 do
                        let line = lines.[n].Trim().TrimStart(char 0xFEFF)
                        if err.IsNone && line.Length > 0 && not (line.StartsWith "#") && not (line.StartsWith "%") then
                            match tokenizeManifestLine line with
                            | None -> err <- Some $"batch --manifest {path}: строка {n + 1}: незакрытая кавычка"
                            | Some [] -> ()
                            | Some (first :: _ as toks) ->
                                if first.StartsWith "-" then
                                    err <- Some $"batch --manifest {path}: строка {n + 1}: строка должна начинаться с пути к программе, а не с флага ({first})"
                                else
                                    for t in toks do tokens.Add t
        else tokens.Add a
        i <- i + 1
    match err with
    | Some e -> Error e
    | None -> Ok (List.ofSeq tokens)


/// Разобрать аргументы. Возвращает Error с сообщением об использовании.
let rec parseArgs (argv: string[]) : Result<CliOptions, string> =
    if argv.Length = 0 then Error usage
    elif argv.[0] = "batch" then parseBatchArgs argv
    else
        let mutable limits = { MaxFacts = 100_000; MaxIterations = 10_000; TimeoutMs = 10_000 }
        let mutable cmd = ""
        let mutable query: string option = None
        let mutable fact: string option = None
        let mutable queryFile: string option = None
        let mutable queriesFile: string option = None
        let mutable factFile: string option = None
        let mutable fmt = Text
        let mutable stats = false
        let mutable gate = false
        let mutable filter: string option = None
        let mutable engine: Engine option = None
        let mutable positional: string list = []
        let mutable err: string option = None
        let i = ref 0
        // Первый аргумент — команда (run/ask/explain/check/--repl/--help) или файл для REPL.
        let first = argv.[0]
        let restStart =
            if first = "run" || first = "ask" || first = "explain" || first = "check" then
                cmd <- first; 1
            elif first = "--repl" then
                cmd <- "repl"; 1
            elif first = "--help" || first = "-h" then
                cmd <- "help"; 1
            else
                cmd <- "repl"; 0
        i := restStart
        while err.IsNone && !i < argv.Length do
            let a = argv.[!i]
            let nextArg () =
                if !i + 1 >= argv.Length then
                    err <- Some $"флаг {a} требует значения"; None
                else
                    i := !i + 1; Some argv.[!i]
            match a with
            | "-q" | "--query" ->
                match nextArg () with Some v -> query <- Some v | None -> ()
            | "--query-file" ->
                match nextArg () with Some v -> queryFile <- Some v | None -> ()
            | "--queries-file" ->
                match nextArg () with Some v -> queriesFile <- Some v | None -> ()
            | "--fact" ->
                match nextArg () with Some v -> fact <- Some v | None -> ()
            | "--fact-file" ->
                match nextArg () with Some v -> factFile <- Some v | None -> ()
            | "-f" | "--format" ->
                match nextArg () with
                | Some "text" -> fmt <- Text
                | Some "json" -> fmt <- Json
                | Some v -> err <- Some $"неизвестный формат: {v} (допустимы text|json)"
                | None -> ()
            | "--max-facts" ->
                match nextArg () with
                | Some v ->
                    match Int32.TryParse v with
                    | true, n -> limits <- { limits with MaxFacts = n }
                    | _ -> err <- Some $"--max-facts: не число: {v}"
                | None -> ()
            | "--max-iterations" ->
                match nextArg () with
                | Some v ->
                    match Int32.TryParse v with
                    | true, n -> limits <- { limits with MaxIterations = n }
                    | _ -> err <- Some $"--max-iterations: не число: {v}"
                | None -> ()
            | "--timeout-ms" ->
                match nextArg () with
                | Some v ->
                    match Int32.TryParse v with
                    | true, n -> limits <- { limits with TimeoutMs = n }
                    | _ -> err <- Some $"--timeout-ms: не число: {v}"
                | None -> ()
            | "-h" | "--help" -> cmd <- "help"
            | "--stats" -> stats <- true
            | "--gate" -> gate <- true
            | "--filter" ->
                match nextArg () with Some v -> filter <- Some v | None -> ()
            | "--engine" ->
                match nextArg () with
                | Some "compiled" -> engine <- Some Engine.Compiled
                | Some ("interp" | "interpreted") -> engine <- Some Engine.Interpreted
                | Some v -> err <- Some $"--engine: неизвестный движок: {v} (допустимы compiled|interp)"
                | None -> ()
            | "-" -> positional <- positional @ [a]   // "-" = программа из stdin
            | _ when a.StartsWith "-" -> err <- Some $"неизвестный флаг: {a}"
            | _ -> positional <- positional @ [a]
            i := !i + 1
        match err with
        | Some e -> Error(e + "\n" + usage)
        | None ->
            // Назначение позиционных аргументов зависит от команды.
            // C2: несколько файлов — все позиционные, когда запрос/факт
            // заданы флагами (-q/--query, --fact); без флага — прежний
            // расклад (первый файл, второй — запрос/факт) для совместимости.
            let files, query2, fact2 =
                match cmd, positional with
                | "run", fs -> fs, query, fact
                | "check", fs -> fs, None, None
                | "repl", fs -> fs, None, None
                | "ask", [] -> [], query, fact
                | "ask", f :: rest ->
                    match query, rest with
                    | Some q, _ -> f :: rest, Some q, fact
                    | None, q :: _ -> [f], Some q, fact
                    | None, [] -> [f], None, fact
                | "explain", [] -> [], query, fact
                | "explain", f :: rest ->
                    match fact, rest with
                    | Some fa, _ -> f :: rest, query, Some fa
                    | None, fa :: _ -> [f], query, Some fa
                    | None, [] -> [f], query, None
                | _ -> [], query, fact
            // Проверка конфликтов: не допускаем одновременно inline + file.
            // query2/fact2 (а не query/fact) — чтобы ловить и позиционный запрос/факт.
            if query2.IsSome && queryFile.IsSome then
                Error("укажите либо запрос (позиционный/--query/-q), либо --query-file (не оба)\n" + usage)
            elif query2.IsSome && queriesFile.IsSome then
                Error("укажите либо запрос (позиционный/--query/-q), либо --queries-file (не оба)\n" + usage)
            elif queryFile.IsSome && queriesFile.IsSome then
                Error("укажите либо --query-file, либо --queries-file (не оба)\n" + usage)
            elif fact2.IsSome && factFile.IsSome then
                Error("укажите либо --fact, либо --fact-file (не оба)\n" + usage)
            elif filter.IsSome && queriesFile.IsSome then
                Error("--filter применяется только к одиночному ask (--query/--query-file), не к --queries-file\n" + usage)
            else
                match cmd with
                | "ask" when query2.IsNone && queryFile.IsNone && queriesFile.IsNone ->
                    Error("ask: не задан запрос (позиционный аргумент или --query/-q или --query-file или --queries-file)\n" + usage)
                | "explain" when fact2.IsNone && factFile.IsNone ->
                    Error("explain: не задан факт (позиционный аргумент или --fact или --fact-file)\n" + usage)
                | _ ->
                    // stdin ("-") нельзя смешивать с файлами: у stdin нет каталога
                    // для резолва @csv и он может быть только один.
                    let stdinCount = files |> List.filter (fun f -> f = "-") |> List.length
                    if stdinCount > 1 then
                        Error("stdin ('-') можно указать только один раз\n" + usage)
                    elif stdinCount = 1 && files.Length > 1 then
                        Error("stdin ('-') нельзя смешивать с файлами\n" + usage)
                    else
                        Ok { Command = cmd; Files = files; Query = query2; Fact = fact2; QueryFile = queryFile; QueriesFile = queriesFile; FactFile = factFile; Format = fmt; Limits = limits; Stats = stats; Gate = gate; Filter = filter; Engine = engine; Jobs = [] }

/// Разобрать `datalog batch ...` (argv.[0] = "batch").
///
///   datalog batch [общие флаги] <прог1.dl> [флаги1] <прог2.dl> [флаги2] ...
///   datalog batch [общие флаги] --manifest <файл> [...]
///
/// Каждый токен без «-» начинает новое задание (программу). Флаги ПОСЛЕ
/// программы относятся к этому заданию, флаги ДО первой программы —
/// умолчания для всех (--max-facts/--max-iterations/--timeout-ms/--stats;
/// задание-флаги -q/--query/--query-file/--queries-file/--filter/--gate до
/// первой программы — ошибка). -f/--format — один на весь пакет, допустим где
/// угодно. Манифест (--manifest) — по строке на задание: `путь.dl [флаги]`
/// (пустые строки и строки с # или % в начале пропускаются); он раскрывается
/// на месте в обычные токены, относительные пути — от текущего каталога.
/// Каждое задание превращается в обычный `ask` и проходит ту же проверку
/// аргументов (parseArgs), так что сообщения об ошибках те же.
and parseBatchArgs (argv: string[]) : Result<CliOptions, string> =
    let valueFlags = set ["-q"; "--query"; "--query-file"; "--queries-file"; "--filter"
                          "--max-facts"; "--max-iterations"; "--timeout-ms"; "--engine"]
    let boolFlags = set ["--stats"; "--gate"]
    let jobOnly = set ["-q"; "--query"; "--query-file"; "--queries-file"; "--filter"; "--gate"]
    match expandManifests argv with
    | Error e -> Error (e + "\n" + usage)
    | Ok tokens ->
        // Разложить токены на умолчания и задания.
        let tokens = Array.ofList tokens
        let defaults = ResizeArray<string>()
        let jobs = ResizeArray<string * ResizeArray<string>>()
        let mutable fmt = "text"
        let mutable help = false
        let mutable err: string option = None
        let mutable j = 0
        while err.IsNone && j < tokens.Length do
            let t = tokens.[j]
            let target () = if jobs.Count = 0 then defaults else snd jobs.[jobs.Count - 1]
            if t = "-f" || t = "--format" then
                if j + 1 >= tokens.Length then err <- Some $"флаг {t} требует значения"
                else
                    j <- j + 1
                    match tokens.[j] with
                    | "text" | "json" as v -> fmt <- v
                    | v -> err <- Some $"неизвестный формат: {v} (допустимы text|json)"
            elif t = "-h" || t = "--help" then help <- true
            elif valueFlags.Contains t then
                if jobs.Count = 0 && jobOnly.Contains t then
                    err <- Some $"batch: флаг {t} относится к заданию — укажите его после программы"
                elif j + 1 >= tokens.Length then err <- Some $"флаг {t} требует значения"
                else
                    j <- j + 1
                    let tgt = target ()
                    tgt.Add t
                    tgt.Add tokens.[j]
            elif boolFlags.Contains t then
                if jobs.Count = 0 && jobOnly.Contains t then
                    err <- Some $"batch: флаг {t} относится к заданию — укажите его после программы"
                else (target ()).Add t
            elif t = "-" then err <- Some "batch: stdin ('-') не поддерживается — укажите файл"
            elif t.StartsWith "-" then err <- Some $"неизвестный флаг: {t}"
            else jobs.Add((t, ResizeArray<string>()))
            j <- j + 1
        match err with
        | Some e -> Error (e + "\n" + usage)
        | None when help ->
            Ok { Command = "help"; Files = []; Query = None; Fact = None; QueryFile = None; QueriesFile = None
                 FactFile = None; Format = Text; Limits = Limits.Default; Stats = false; Gate = false
                 Filter = None; Engine = None; Jobs = [] }
        | None when jobs.Count = 0 ->
            Error ("batch: не задано ни одной программы (путь к .dl или --manifest)\n" + usage)
        | None ->
            // Каждое задание — обычный ask с общими умолчаниями и своими флагами.
            let parsed =
                jobs
                |> Seq.map (fun (prog, flags) ->
                    let args = Array.concat [ [| "ask"; prog |]; Array.ofSeq defaults; Array.ofSeq flags; [| "-f"; fmt |] ]
                    match parseArgs args with
                    | Ok o -> Ok o
                    | Error e -> Error $"batch: задание '{prog}': {e}")
                |> List.ofSeq
            match parsed |> List.tryPick (function Error e -> Some e | _ -> None) with
            | Some e -> Error e
            | None ->
                let jobOpts = parsed |> List.choose (function Ok o -> Some o | _ -> None)
                Ok { Command = "batch"; Files = jobOpts |> List.collect (fun o -> o.Files)
                     Query = None; Fact = None; QueryFile = None; QueriesFile = None; FactFile = None
                     Format = (if fmt = "json" then Json else Text)
                     Limits = Limits.Default
                     Stats = jobOpts |> List.exists (fun o -> o.Stats)
                     Gate = false; Filter = None; Engine = None; Jobs = jobOpts }

/// Прочитать программу из файла или stdin ("-").
let readProgramSource (path: string) : Result<string, string> =
    if path = "-" then
        try
            use reader = new IO.StreamReader(Console.OpenStandardInput())
            Ok(reader.ReadToEnd())
        with ex -> Error $"не удалось прочитать stdin: {ex.Message}"
    else
        try
            let s = IO.File.ReadAllText path
            // BOM срезаем порядковым сравнением (см. PLAN.md: ловушка культуры!).
            if s.Length > 0 && s.[0] = '\uFEFF' then s.Substring(1) else s
            |> Ok
        with ex -> Error $"не удалось прочитать файл '{path}': {ex.Message}"

/// Прочитать текст из файла (для --fact-file, --query-file). С срезом BOM и триммингом.
let readTextFileArg (label: string) (path: string) : Result<string, string> =
    try
        let s = IO.File.ReadAllText path
        let noBom = if s.Length > 0 && s.[0] = '﻿' then s.Substring 1 else s
        Ok (noBom.Trim())
    with ex -> Error $"{label}: не удалось прочитать файл '{path}': {ex.Message}"

/// Сырой результат чтения+разбора одного CSV-файла (без привязки к тексту
/// директивы: сообщение собирается при каждом использовании со СВОИМ путём
/// из программы, поэтому кэшированная ошибка даёт тот же текст, что и
/// отдельный запуск).
type CsvRaw =
    | CsvAtomsOk of ResizeArray<Atom>
    | CsvBom                     // UTF-16 BOM
    | CsvParseError of Csv.CsvError
    | CsvReadError of string     // исключение ввода-вывода (message)

/// Запись кэша: результат + отметка файла на момент ПЕРВОГО чтения.
type CsvEntry =
    { Id: int                          // уникален в пределах кэша; перечитанный файл — новый Id
      Raw: CsvRaw
      Stamp: (int64 * int64) option }  // (размер, mtime UTC в тиках); None — файла нет/недоступен

/// Кэш импорта @csv на процесс (режим batch). Ключ записи — (полный
/// нормализованный путь, предикат, header, ожидаемая арность): при другой
/// арности/предикате разбор даёт другие атомы. Атомы/Term неизменяемы, поэтому
/// делятся между программами без копирования. При каждом обращении файл
/// сверяется с отметкой (размер, mtime): изменился — перечитывается (так же,
/// как это сделали бы отдельные запуски `ask`), старая запись заменяется.
/// Дополнительно кэшируется готовый Set<Atom> для НАБОРА импортов (см. FactsFor).
/// Не потокобезопасен: используется последовательно.
type ImportCache() =
    let entries = Collections.Generic.Dictionary<struct (string * string * bool * int), CsvEntry>()
    // Кэш наборов: (множество Id записей, итоговый Set, число фактов).
    let sets = ResizeArray<Set<int> * Set<Atom> * int>()
    // Базовые слои EDB (множество фактов + индекс) по Id CSV-записи; см. EdbFor.
    let edbLayers = Collections.Generic.Dictionary<int, EdbLayer>()
    // Общая таблица символов слоёв EDB пакета: id термов сравнимы между слоями и программами.
    let termTable = TermTable()
    let mutable nextId = 0
    let importSw = Diagnostics.Stopwatch()
    let setSw = Diagnostics.Stopwatch()

    static member private Stamp (full: string) : (int64 * int64) option =
        try
            let fi = IO.FileInfo full
            if fi.Exists then Some (fi.Length, fi.LastWriteTimeUtc.Ticks) else None
        with _ -> None

    static member private NormKey (full: string) : string =
        let f = try IO.Path.GetFullPath full with _ -> full
        if OperatingSystem.IsWindows() then f.ToUpperInvariant() else f

    /// Сколько раз файл реально читался и разбирался (включая перечитывания).
    member val FilesRead = 0 with get, set
    /// Обращений, обслуженных из кэша без чтения.
    member val Hits = 0 with get, set
    /// Перечитано из-за изменения файла между заданиями (входит в FilesRead).
    member val Reloads = 0 with get, set
    /// Сколько наборов Set<Atom> собрано / взято из кэша целиком.
    member val SetBuilds = 0 with get, set
    member val SetHits = 0 with get, set
    /// Сколько общих слоёв EDB (по CSV-файлу) создано / переиспользовано между программами.
    member val EdbBuilds = 0 with get, set
    member val EdbHits = 0 with get, set
    /// Время чтения+разбора файлов, мс.
    member _.ImportMs = importSw.ElapsedMilliseconds
    /// Время сборки Set<Atom> из импортированных атомов, мс.
    member _.SetMs = setSw.ElapsedMilliseconds

    /// Найти запись или загрузить (load) и запомнить.
    member this.Lookup (full: string, pred: Name, hasHeader: bool, arity: int option, load: unit -> CsvRaw) : CsvEntry =
        let key = struct (ImportCache.NormKey full, pred, hasHeader, defaultArg arity -1)
        let stamp = ImportCache.Stamp full
        let fresh (isReload: bool) =
            importSw.Start()
            let raw = try load () finally importSw.Stop()
            let e = { Id = nextId; Raw = raw; Stamp = stamp }
            nextId <- nextId + 1
            this.FilesRead <- this.FilesRead + 1
            if isReload then this.Reloads <- this.Reloads + 1
            entries.[key] <- e
            e
        match entries.TryGetValue key with
        | true, e when e.Stamp = stamp ->
            this.Hits <- this.Hits + 1
            e
        | true, old ->
            // Файл изменился: наборы со старым Id больше не нужны.
            sets.RemoveAll(fun (ids, _, _) -> Set.contains old.Id ids) |> ignore
            edbLayers.Remove old.Id |> ignore
            fresh true
        | _ -> fresh false

    /// Set<Atom> для набора успешно разобранных записей. Точное совпадение
    /// набора — из кэша; иначе берётся самый крупный закэшированный
    /// поднабор и доливаются только недостающие записи (Set неизменяем —
    /// кэшированный остаётся нетронутым).
    member this.FactsFor (imports: CsvEntry list) : Set<Atom> =
        let atomsOf (e: CsvEntry) = match e.Raw with CsvAtomsOk a -> a | _ -> ResizeArray()
        let ids = imports |> List.map (fun e -> e.Id) |> Set.ofList
        if ids.IsEmpty then Set.empty
        else
            match sets |> Seq.tryFind (fun (k, _, _) -> k = ids) with
            | Some (_, s, _) ->
                this.SetHits <- this.SetHits + 1
                s
            | None ->
                setSw.Start()
                try
                    let baseSet, baseIds, baseCount =
                        sets
                        |> Seq.filter (fun (k, _, _) -> Set.isSubset k ids)
                        |> Seq.sortByDescending (fun (_, _, n) -> n)
                        |> Seq.tryHead
                        |> function Some (k, s, n) -> s, k, n | None -> Set.empty, Set.empty, 0
                    let mutable acc = baseSet
                    let mutable count = baseCount
                    for e in imports do
                        if not (Set.contains e.Id baseIds) then
                            let atoms = atomsOf e
                            for a in atoms do acc <- Set.add a acc
                            count <- count + atoms.Count
                    sets.Add((ids, acc, count))
                    this.SetBuilds <- this.SetBuilds + 1
                    acc
                finally setSw.Stop()

    /// Общий неизменяемый базовый слой EDB для набора импортов. Тяжёлые структуры
    /// (множество фактов + индекс) строятся ОДИН РАЗ на CSV-запись (EdbLayer) и
    /// делятся между программами с разными наборами импортов; перечитанный файл
    /// даёт новую запись (новый Id) — слой со старой записью отбрасывается.
    /// None — фактов нет или слои не удалось разделить по предикатам (тогда
    /// материализация идёт по обычному пути).
    member this.EdbFor (imports: CsvEntry list) : BaseEdb option =
        let layers =
            imports
            |> List.choose (fun e ->
                match e.Raw with
                | CsvAtomsOk atoms when atoms.Count > 0 ->
                    match edbLayers.TryGetValue e.Id with
                    | true, l ->
                        this.EdbHits <- this.EdbHits + 1
                        Some l
                    | _ ->
                        let l = EdbLayer(atoms.[0].Predicate, atoms, termTable)
                        edbLayers.[e.Id] <- l
                        this.EdbBuilds <- this.EdbBuilds + 1
                        Some l
                | _ -> None)
        if layers.IsEmpty then None
        elif (layers |> List.distinctBy (fun l -> l.Pred)).Length <> layers.Length then None
        else Some (BaseEdb layers)

/// Загрузить и разобрать один @csv (с кэшем или без). Возвращает полный
/// путь и запись; сообщение об ошибке собирает вызывающий (csvErrorMessage).
let private loadCsv (cache: ImportCache option) (baseDir: string option) (pred: Name) (path: string)
                    (hasHeader: bool) (expectedArity: int option) : string * CsvEntry =
    let full =
        if IO.Path.IsPathRooted path then path
        else
            match baseDir with
            | Some d -> IO.Path.Combine(d, path)
            | None -> path
    let load () : CsvRaw =
        try
            let bytes = IO.File.ReadAllBytes full
            // Детект UTF-16 BOM: FF FE (little-endian) или FE FF (big-endian).
            if bytes.Length >= 2 &&
               ((bytes.[0] = 0xFFuy && bytes.[1] = 0xFEuy) ||
                (bytes.[0] = 0xFEuy && bytes.[1] = 0xFFuy)) then
                CsvBom
            else
                let text = Text.Encoding.UTF8.GetString bytes
                // Потоковый разбор + интернирование ячеек (Csv.csvAtomsArray):
                // без промежуточных списков строк/атомов.
                match Csv.csvAtomsArray pred expectedArity hasHeader text with
                | Error e -> CsvParseError e
                | Ok atoms -> CsvAtomsOk atoms
        with ex -> CsvReadError ex.Message
    let entry =
        match cache with
        | Some c -> c.Lookup(full, pred, hasHeader, expectedArity, load)
        | None -> { Id = -1; Raw = load (); Stamp = None }
    full, entry

/// Текст ошибки импорта (None — разбор удался).
let private csvErrorMessage (pred: Name) (path: string) (full: string) (raw: CsvRaw) : string option =
    match raw with
    | CsvAtomsOk _ -> None
    | CsvBom -> Some $"@csv {pred} from \"{path}\": неожиданный UTF-16 BOM — сохраните CSV в UTF-8"
    | CsvParseError e -> Some $"@csv {pred} from \"{path}\": {e}"
    | CsvReadError m -> Some $"@csv {pred} from \"{path}\": не удалось прочитать файл '{full}': {m}"

/// Импортировать факты по директиве @csv (roadmap P3, C1) прямо в базу
/// (REPL `:load`; сборка программы использует loadCsv + ImportCache.FactsFor).
/// baseDir — каталог .dl-файла (от него резолвится относительный путь;
/// None = текущий каталог, т.е. stdin/MCP/REPL-ввод).
/// expectedArity — ожидаемая арность предиката (из программы), None если не вычисляли.
/// Ошибки — kind=csv.
let private applyCsvImport (baseDir: string option) (pred: Name) (path: string) (hasHeader: bool)
                           (expectedArity: int option) (db: Database) (imported: Name list) : Result<Database * Name list, string> =
    if List.contains pred imported then
        Error $"@csv: предикат {pred} уже импортирован из другого файла — один предикат, один CSV"
    else
        let full, entry = loadCsv None baseDir pred path hasHeader expectedArity
        match csvErrorMessage pred path full entry.Raw, entry.Raw with
        | Some msg, _ -> Error msg
        | None, CsvAtomsOk atoms -> Ok (atoms |> Seq.fold addFact db, pred :: imported)
        | None, _ -> Ok (db, pred :: imported)

/// Каталог .dl-файла для резолва относительных путей @csv.
/// stdin ("-") — текущий каталог (None).
let private baseDirOfFile (path: string) : string option =
    if path = "-" then None
    else Some (IO.Path.GetDirectoryName(IO.Path.GetFullPath path))

/// Вычислить арность всех предикатов из программы (факты + головы правил + атомы в телах).
/// Результат — Map<Name, int> для быстрого поиска ожидаемой арности при CSV-импорте.
let private computePredicateArities (stmts: Statement list) : Map<Name, int> =
    let arities = ResizeArray<Name * int>()
    let addArity pred arity = arities.Add(pred, arity)
    let addAtom atom = addArity atom.Predicate (List.length atom.Terms)
    let addLit (lit: Lit) =
        match lit with
        | Pos a | Neg a -> addAtom a
        | Count (a, _) | Sum (a, _, _) | Min (a, _, _) | Max (a, _, _) | Avg (a, _, _) ->
            addAtom a
        | _ -> ()  // Eq, Neq, Lt, Gt, Le, Ge, Arith не содержат атомов
    stmts |> List.iter (fun stmt ->
        match stmt with
        | Fact a -> addAtom a
        | RuleStmt r ->
            addAtom r.Head
            r.Body |> List.iter addLit
        | _ -> ())
    // Построить Map: если одна пара встречается несколько раз — OK (возьмём первое значение),
    // если одно имя с разными арностями — OK (checks поймет), берём любое (Map.ofList берёт первое).
    arities
    |> Seq.distinctBy (fun (name, _) -> name)
    |> Seq.map (fun (name, arity) -> name, arity)
    |> Map.ofSeq

/// Загрузить НЕСКОЛЬКО программ в ОДНУ базу (roadmap P3, C2):
///   buildDatabaseMulti [(метка, baseDir, исходник); ...]
/// Файлы объединяются; safety/стратификация проверяются по ОБЪЕДИНЁННОЙ
/// программе (цикл через not, замкнутый между файлами, ловится здесь).
/// Метка (имя файла) добавляется к parse-ошибке, когда файлов > 1 —
/// иначе в мульти-загрузке непонятно, какой файл чинить. @csv-конфликты
/// между файлами ловятся общим списком импортированных предикатов.
/// cache = Some — режим batch: разобранные CSV и собранные Set<Atom> делятся
/// между вызовами (см. ImportCache); результат тот же, что без кэша.
/// defer = true (batch): CSV-факты не вливаются в db.Facts (Set<Atom> на миллионы фактов собирается
/// секундами и нужен лишь границе API) — в db.Facts только собственные факты программы, а полный набор
/// отдаёт третий элемент (лениво); если слой EDB недоступен, база всё равно полная.
let internal buildDatabaseSharedDeferred (cache: ImportCache option) (defer: bool) (files: (string * string option * string) list)
        : Result<Database * (BaseEdb * Set<Atom>) option * Lazy<Set<Atom>>, string * string> =
    let multi = List.length files > 1
    let parseOne (label: string, baseDir: string option, source: string) =
        match parseProgram source with
        | Error errs ->
            let msg = errs |> List.map string |> String.concat "; "
            Error (if multi && label <> "" then $"файл {label}: {msg}" else msg)
        | Ok stmts -> Ok (label, baseDir, stmts)
    let parsed = files |> List.map parseOne
    match parsed |> List.tryFind (fun r -> match r with Error _ -> true | _ -> false) with
    | Some (Error msg) -> Error("parse", msg)
    | _ ->
        // CsvImport — единственное утверждение с I/O; выполняем в проходе
        // сборки базы, чтобы все входы (CLI/MCP/REPL) получили его одинаково.
        // Состояние — Result: первая ошибка останавливает импорты (но парсим
        // все stmts — ошибки parse/check остаются целостными).
        let parsedOk = parsed |> List.choose (fun r -> match r with Ok x -> Some x | _ -> None)
        // Вычислить арность всех предикатов перед обработкой CSV (нужна для expectedArity).
        let allStmts = parsedOk |> List.collect (fun (_, _, stmts) -> stmts)
        let arityMap = computePredicateArities allStmts
        // Состояние: база (БЕЗ CSV-фактов — только факты/правила/ограничения
        // из текста программ), имена импортированных предикатов, записи импорта.
        // CSV-факты вливаются в Set один раз в конце (из кэша набора, если есть).
        let stepStmt (state: Result<Database * Name list * CsvEntry list, string>) (label: string) (baseDir: string option) stmt =
            match state with
            | Error _ -> state
            | Ok (db, imported, entries) ->
                match stmt with
                | Fact a -> Ok (addFact db a, imported, entries)
                | RuleStmt r ->
                    // Проставить File в Source если Source существует
                    let r' = match r.Source with
                             | Some src -> { r with Source = Some { src with File = label } }
                             | None -> r
                    Ok (addRule db r', imported, entries)
                | Constraint (body, limit) -> Ok (addConstraint db body limit, imported, entries)
                | CsvImport (pred, path, hasHeader) ->
                    if List.contains pred imported then
                        Error $"@csv: предикат {pred} уже импортирован из другого файла — один предикат, один CSV"
                    else
                        let expectedArity = Map.tryFind pred arityMap
                        let full, entry = loadCsv cache baseDir pred path hasHeader expectedArity
                        match csvErrorMessage pred path full entry.Raw with
                        | Some msg -> Error msg
                        | None -> Ok (db, pred :: imported, entry :: entries)
                | _ -> Ok (db, imported, entries)
        let stepFile state (label, baseDir, stmts) =
            stmts |> List.fold (fun st stmt -> stepStmt st label baseDir stmt) state
        match List.fold stepFile (Ok (Database.Empty, [], [])) parsedOk with
        | Error msg -> Error("csv", msg)
        | Ok (ownDb, _, entriesRev) ->
            // Проверка фактов (checkFact) — «нет переменных»; csvTerm никогда не
            // даёт Var, поэтому CSV-факты не проверяем (−1 с на 1,9 млн): ошибок
            // они не порождали. Порядок ошибок прежний — по Set собственных фактов.
            let errs = checkProgramWithConstraints ownDb.Rules (ownDb.Facts |> Seq.toList) ownDb.Constraints
            if not errs.IsEmpty then Error("check", errs |> List.map string |> String.concat "; ")
            else
                // Стратификация — тоже статическая проверка (roadmap P3, B3):
                // нестратифицируемость (цикл через not/агрегат) обязана ловиться
                // уже в check, а не только на run/ask как eval-ошибка NotStratifiable.
                // Иначе агентная петля «проверил → починил» получает OK от check
                // на программе, которая всё равно упадёт при вычислении.
                let stratErrs = checkStratification ownDb.Rules
                if not stratErrs.IsEmpty then
                    Error("check", stratErrs |> List.map string |> String.concat "; ")
                else
                    let entries = List.rev entriesRev
                    // Базовый Set из CSV: из кэша набора (batch) либо сборка с нуля.
                    // Собственные факты программы (обычно единицы) — Set.add поверх.
                    let allFacts =
                        lazy (
                            let csvFacts =
                                match cache with
                                | Some c -> c.FactsFor entries
                                | None ->
                                    let mutable acc = Set.empty
                                    for e in entries do
                                        match e.Raw with
                                        | CsvAtomsOk atoms -> for a in atoms do acc <- Set.add a acc
                                        | _ -> ()
                                    acc
                            ownDb.Facts |> Set.fold (fun acc f -> Set.add f acc) csvFacts)
                    // batch: общий слой EDB по CSV-фактам + собственные факты программы
                    // (materializeShared; db.Facts = слой + собственные).
                    let shared =
                        match cache with
                        | Some c -> c.EdbFor entries |> Option.map (fun e -> e, ownDb.Facts)
                        | None -> None
                    if defer && shared.IsSome then Ok (ownDb, shared, allFacts)
                    else Ok ({ ownDb with Facts = allFacts.Value }, shared, allFacts)

/// Загрузить программы в одну базу (см. buildDatabaseSharedDeferred; полный db.Facts).
let buildDatabaseShared (cache: ImportCache option) (files: (string * string option * string) list)
        : Result<Database * (BaseEdb * Set<Atom>) option, string * string> =
    buildDatabaseSharedDeferred cache false files |> Result.map (fun (d, s, _) -> d, s)

let buildDatabaseMultiWith (cache: ImportCache option) (files: (string * string option * string) list) : Result<Database, string * string> =
    buildDatabaseShared cache files |> Result.map fst

let buildDatabaseMulti (files: (string * string option * string) list) : Result<Database, string * string> =
    buildDatabaseMultiWith None files

/// Загрузить программу в базу данных: parse + csv-импорт + checks.
/// Ошибка возвращается с "kind" (parse/csv/check) для JSON-вывода.
/// baseDir — каталог программы (резолв относительных путей @csv);
/// buildDatabase (без каталога) — stdin/MCP/REPL, там путь от cwd.
let buildDatabaseIn (baseDir: string option) (source: string) : Result<Database, string * string> =
    buildDatabaseMulti [("", baseDir, source)]


/// Прочитать и загрузить ВСЕ файлы из opts.Files в одну базу (C2).
/// Ошибки чтения — kind=usage (exit 1); parse/csv/check — exit 2.
let private loadAllSharedDeferred (cache: ImportCache option) (opts: CliOptions) : Result<Database * (BaseEdb * Set<Atom>) option * Lazy<Set<Atom>>, (string * string)> =
    let readOne path =
        readProgramSource path
        |> Result.map (fun src -> (path, baseDirOfFile path, src))
    let rec traverse acc = function
        | [] -> Ok(List.rev acc)
        | p :: rest ->
            match readOne p with
            | Error e -> Error e
            | Ok f -> traverse (f :: acc) rest
    match traverse [] opts.Files with
    | Error e -> Error("usage", e)
    | Ok files -> buildDatabaseSharedDeferred cache true files

let private loadAll (cache: ImportCache option) (opts: CliOptions) : Result<Database, (string * string)> =
    loadAllSharedDeferred cache opts |> Result.map (fun (d, s, all) -> if s.IsSome then { d with Facts = all.Value } else d)


/// Загрузить программу без базового каталога (stdin/MCP/REPL):
/// относительные пути @csv резолвятся от текущего каталога.
let buildDatabase (source: string) : Result<Database, string * string> =
    buildDatabaseIn None source

/// Импортировать один @csv в СУЩЕСТВУЮЩУЮ базу (REPL `:load` поверх
/// текущего состояния). Дубликаты предиката не отслеживаются между
/// вызовами — Set фактов сам схлопывает одинаковые строки одного файла.
let csvImportInto (baseDir: string option) (pred: Name) (path: string) (hasHeader: bool) (db: Database) : Result<Database, string> =
    // В REPL expectedArity не вычисляется — используем None (проверка по первой строке данных).
    match applyCsvImport baseDir pred path hasHeader None db [] with
    | Ok (db2, _) -> Ok db2
    | Error msg -> Error msg

/// Разобрать текст запроса ("?- q(X)." или "q(X)").
/// Точку и "?-" можно опустить — LLM часто их забывает.
let parseQueryText (text: string) : Result<Query, string> =
    let t = text.Trim()
    let withPrefix = if t.StartsWith "?-" then t else "?- " + t
    let withDot = if withPrefix.EndsWith "." then withPrefix else withPrefix + "."
    match parseStatement withDot with
    | Ok (QueryStmt q) -> Ok q
    | Ok _ -> Error $"не удалось разобрать запрос: {text}"
    | Error errs -> Error(errs |> List.map string |> String.concat "; ")

/// Разобрать текст факта ("p(a)." или "p(a)") — для explain.
/// Факт обязан быть полностью конкретизированным (без переменных).
let parseFactText (text: string) : Result<Atom, string> =
    let t = text.Trim()
    let withDot = if t.EndsWith "." then t else t + "."
    match parseStatement withDot with
    | Ok (Fact a) when a.Terms |> List.forall (function Var _ -> false | _ -> true) -> Ok a
    | Ok (Fact _) -> Error $"explain: факт содержит переменные: {text}"
    | Ok _ -> Error $"не удалось разобрать факт: {text}"
    | Error errs -> Error(errs |> List.map string |> String.concat "; ")

/// Спецификация фильтра: переменная, оператор (==|!=), список значений.
type private FilterSpec =
    { Variable: string
      Operator: string  // "==" или "!="
      Values: string list }

/// Разобрать спецификацию фильтра: "<Var> <op> <val>[, <val>...]".
/// Результат: (переменная, оператор, список значений) или ошибка.
let private parseFilterSpec (spec: string) : Result<FilterSpec, string> =
    let s = spec.Trim()
    if s.Length = 0 then Error "фильтр пуст"
    else
        // Найти оператор (== или !=)
        let opPos =
            if s.Contains "==" then
                let idx = s.IndexOf("==")
                if idx > 0 then Some (idx, "==", 2) else None
            elif s.Contains "!=" then
                let idx = s.IndexOf("!=")
                if idx > 0 then Some (idx, "!=", 2) else None
            else None
        match opPos with
        | None -> Error "фильтр должен содержать оператор (== или !=)"
        | Some (opIdx, op, opLen) ->
            let varPart = s.Substring(0, opIdx).Trim()
            let valPart = s.Substring(opIdx + opLen).Trim()

            if varPart.Length = 0 then Error "не указана переменная"
            elif not (Char.IsLetter varPart.[0]) then Error "переменная должна начинаться с буквы"
            elif valPart.Length = 0 then Error "не указаны значения"
            else
                // Разделить значения по запятой; снять окружающие кавычки, чтобы
                // `X == "F-FR"` и `X == F-FR` работали одинаково (сравнение идёт
                // по значению терма, а не по его строковому виду с кавычками).
                let unquote (v: string) =
                    if v.Length >= 2 && v.StartsWith "\"" && v.EndsWith "\"" then v.Substring(1, v.Length - 2)
                    else v
                let values =
                    valPart.Split(',')
                    |> Array.map (fun v -> v.Trim() |> unquote)
                    |> Array.filter (fun v -> v.Length > 0)
                    |> Array.toList
                if values.IsEmpty then Error "нет ни одного значения в фильтре"
                else Ok { Variable = varPart; Operator = op; Values = values }

/// Значение терма для сравнения в фильтре: у строковой константы — без кавычек
/// (Term.ToString у Str добавляет кавычки), у остальных — обычный вид.
let private termFilterValue (t: Term) : string =
    match t with
    | Str s -> s
    | other -> string other

/// Применить фильтр к списку ответов.
/// Фильтр применяется по привязке переменной в каждом ответе.
let private applyFilter (filterSpec: FilterSpec) (answers: QueryAnswer list) : QueryAnswer list =
    answers |> List.filter (fun answer ->
        match List.tryFind (fun (name, _) -> name = filterSpec.Variable) answer.Bindings with
        | None ->
            // Переменная не привязана в этом ответе — исключить
            false
        | Some (_, term) ->
            let termStr = termFilterValue term
            match filterSpec.Operator with
            | "==" ->
                // Оставить только если значение совпадает с одним из перечисленных
                filterSpec.Values |> List.exists (fun v -> String.CompareOrdinal(termStr, v) = 0)
            | "!=" ->
                // Оставить только если значение не совпадает ни с одним из перечисленных
                filterSpec.Values |> List.forall (fun v -> String.CompareOrdinal(termStr, v) <> 0)
            | _ -> false  // Невозможно (парсер должен был отклонить)
    )

/// Получить переменные запроса: имена переменных из целей.
let private getQueryVariables (q: Query) : string list =
    let varSet = Collections.Generic.HashSet<string>()
    let rec extractVars (t: Term) : unit =
        match t with
        | Var v when not (v.StartsWith "_") -> varSet.Add v |> ignore
        | _ -> ()
    q.Goals |> List.iter (fun goal ->
        match goal with
        | Pos a | Neg a ->
            a.Terms |> List.iter extractVars
        | Count (a, t) | Sum (a, _, t) | Min (a, _, t) | Max (a, _, t) | Avg (a, _, t) ->
            a.Terms |> List.iter extractVars
            extractVars t
        | Eq (t1, t2) | Neq (t1, t2) | Lt (t1, t2) | Gt (t1, t2) | Le (t1, t2) | Ge (t1, t2) ->
            extractVars t1; extractVars t2
        | Arith (t1, _, t2, t3) ->
            extractVars t1; extractVars t2; extractVars t3)
    varSet |> Seq.toList

/// Текст справки.
let helpText () : string =
    """datalog — интерпретатор Datalog на F#

Использование:
  datalog run <файл.dl ...| ->          вычислить наименьшую модель, вывести факты
  datalog ask <файл.dl ...| -> <запрос>   выполнить запрос
  datalog ask <файл.dl> --query "?- p(X)."
  datalog ask <файл.dl> --query-file <путь>
  datalog ask <файл.dl> --queries-file <путь>  пакетный режим (N запросов)
  datalog ask <файл.dl> --queries-file <путь> --gate  пакетный режим с проверкой гейта
  datalog explain <файл.dl ...| -> <факт> дерево вывода: как был выведен факт;
                                       если факта нет — «why not»: первый
                                       недостижимый под-цель по каждому правилу
  datalog explain <файл.dl> --fact "p(a)."
  datalog explain <файл.dl> --fact-file <путь>
  datalog check <файл.dl ...| ->          только проверить программу (без вычисления)
  datalog batch [общие флаги] <прог.dl> [флаги] <прог2.dl> [флаги] ...
  datalog batch [общие флаги] --manifest <файл>
                                       несколько программ в одном процессе:
                                       каждая — в своей базе, CSV (@csv)
                                       читаются один раз на пакет
  datalog --repl [файл.dl ...]            интерактивный REPL
  datalog --help                       эта справка

Флаги:
  -q, --query <запрос>                 текст запроса (для ask)
      --query-file <путь>              путь к файлу с текстом запроса (для ask, UTF-8)
      --queries-file <путь>            путь к файлу со списком запросов (для ask, UTF-8)
      --filter <спецификация>          пост-фильтр ответов одиночного ask (--filter "Var op val,...")
      --gate                           проверить констрейнты (гейт) после ask --queries-file
      --fact <факт>                    текст факта (для explain)
      --fact-file <путь>               путь к файлу с текстом факта (для explain, UTF-8)
  -f, --format text|json               формат вывода (по умолчанию text)
      --max-facts <n>                  лимит фактов модели (100000)
      --max-iterations <n>             лимит итераций фикспойнта (10000)
      --timeout-ms <n>                 таймаут вычисления, мс (10000)
      --stats                          статистика вычисления (страты/итерации/
                                       факты/время; в json — поле stats)
      --engine compiled|interp         движок соединения тела правил: compiled - скомпилированный
                                       план (умолчание), interp - интерпретатор (эталон;
                                       результат побитово тот же); в batch - общий и на задание

«-» означает чтение программы из stdin. В ask с stdin используйте --query или --query-file.
В explain с stdin используйте --fact или --fact-file.

Файловый ввод (--fact-file, --query-file) решает проблему с PowerShell 5.1, которая
искажает вложенные кавычки в аргументах: запишите запрос/факт в файл (с кавычками,
если нужны строки) и передайте путь флагом.

Пост-фильтр ответов (--filter для одиночного ask):
  Синтаксис: datalog ask <файл.dl> --query "?- p(X)." --filter "X == a, b, c"
  Спецификация: <Var> <op> <val>[, <val>...]
  Операторы: == (оставить совпадающие), != (исключить перечисленные)
  Примеры:
    --filter "C != GridField, PhoneField"   исключить элементы
    --filter "Status == active"             оставить только активные

Метки в queries-file (#label:):
  Синтаксис: #label: <имя>
  Строка метки перед запросом привязывает имя к результату (в JSON — поле results[i].label):
    #label: check1
    ?- violation(C).
    #label: check2
    ?- warning(W).
  Метка применяется к первому следующему непустому/не-комментарию запросу.
  Дубликат имени метки → error (exit 1).
  Без меток файл работает как обычно (обратная совместимость).

Констрейнты (пороги):
  :- body.                    старая форма: целостное ограничение (нарушение при любом решении)
  constraint p(X) <= N.       новая форма: пороговое ограничение (нарушение если решений > N)
  ask --queries-file --gate   проверить все констрейнты программы после пакетного запроса
                              (в JSON: поле gate.violations с count/limit; exit 2 при нарушениях)

Пакетный режим (batch):
  Каждая программа — отдельный `ask`: свои правила/факты/ограничения (одинаковые
  имена производных предикатов в разных файлах не конфликтуют), свои лимиты
  (--max-facts/--max-iterations/--timeout-ms применяются к каждой отдельно).
  Общий только кэш импорта @csv: файл с тем же путём/предикатом/header/арностью
  читается и разбирается один раз (если файл изменился между программами —
  перечитывается), готовый набор фактов переиспользуется.
  Флаги после программы относятся к ней (--queries-file, --query, --query-file,
  --filter, --gate, а также лимиты и --stats); флаги до первой программы —
  умолчания для всех (лимиты, --stats). -f text|json — на весь пакет.
  Манифест: --manifest <файл>, по строке на программу: `путь.dl --queries-file q.q --gate`
  (пробелы в путях — в двойных кавычках; # и % — комментарии; пути от текущего каталога).
    datalog batch --max-facts 50000000 --stats a.dl --queries-file qa.q b.dl --queries-file qb.q --gate
  Вывод (text): «######## <программа>», затем дословно вывод `ask`; в конце «######## итого»
  и «<программа>: exit=<код>, <время> мс». -f json:
  {"jobs":[{"program","exit","elapsedMs","result"}],"exit",...}.
  Ошибка программы не прерывает остальные. Код выхода пакета — максимум кодов
  программ (0 < 1 < 2). С --stats в stderr — сводка кэша (прочитано файлов, попаданий, время).

Коды выхода: 0 — успех; 1 — ошибка использования/файла (в explain — факт не найден); 2 — проблема в программе (parse/check) или вычисление (лимиты/констрейнты)."""

/// Выполнить run: модель -> все факты. Возвращает (код выхода, текст вывода).
let private cmdRun (opts: CliOptions) : int * string =
    if opts.Files.IsEmpty then 1, renderError opts.Format "usage" "run: не задан файл (или - для stdin)"
    else
        match loadAll None opts with
        | Error ("usage", e) -> 1, renderError opts.Format "usage" e
        | Error (kind, msg) -> 2, renderError opts.Format kind msg
        | Ok db ->
                match materializeWithStats db opts.Limits with
                | Error e -> 2, renderError opts.Format "eval" (string e)
                | Ok (facts, stats) ->
                    // Integrity constraints: нарушение = тело истинно на модели.
                    // Печать всех нарушений + exit 2 (программа невалидна),
                    // 0 — только если всё чисто. Факты всё равно печатаем:
                    // по ним LLM видит, что именно противоречит.
                    let violations = checkConstraints db facts
                    let statsOpt = if opts.Stats then Some stats else None
                    if violations.IsEmpty then
                        0, renderFacts opts.Format (facts |> Seq.toList) statsOpt
                    else
                        let body =
                            match opts.Format with
                            | Text ->
                                let lines =
                                    violations
                                    |> List.map (fun v ->
                                        let bodyStr = v.Body |> List.map string |> String.concat ", "
                                        $"нарушение: :- {bodyStr} — решений {v.Count}, порог {v.Limit}")
                                String.concat "\n" lines + "\n" + renderFacts opts.Format (facts |> Seq.toList) statsOpt
                            | Json ->
                                let ms = new IO.MemoryStream()
                                (use w = new Text.Json.Utf8JsonWriter(ms, Text.Json.JsonWriterOptions(Indented = true))
                                 w.WriteStartObject()
                                 w.WriteBoolean("ok", false)
                                 w.WriteStartArray("violations")
                                 for v in violations do
                                     w.WriteStartObject()
                                     w.WriteString("constraint", ":- " + (v.Body |> List.map string |> String.concat ", ") + ".")
                                     w.WriteNumber("count", v.Count)
                                     w.WriteNumber("limit", v.Limit)
                                     w.WriteStartArray("witnesses")
                                     for witness in v.Witnesses do
                                         w.WriteStringValue(witness |> List.map string |> String.concat ", ")
                                     w.WriteEndArray()
                                     w.WriteEndObject()
                                 w.WriteEndArray()
                                 w.WriteEndObject())
                                Text.Encoding.UTF8.GetString(ms.ToArray())
                        2, body

/// Выполнить ask: запрос -> ответы.
let private cmdAsk (cache: ImportCache option) (opts: CliOptions) : int * string =
    if opts.Files.IsEmpty then 1, renderError opts.Format "usage" "ask: не задан файл (или - для stdin)"
    else
        match loadAllSharedDeferred cache opts with
        | Error ("usage", e) -> 1, renderError opts.Format "usage" e
        | Error (kind, msg) -> 2, renderError opts.Format kind msg
        | Ok (db0, shared, allFacts) ->
            // Полная база (с CSV-фактами) нужна только одиночному запросу; пакет запросов идёт по слою EDB.
            let db = if opts.QueriesFile.IsNone && shared.IsSome then { db0 with Facts = allFacts.Value } else db0
            // Если задан --queries-file: пакетный режим
            match opts.QueriesFile with
            | Some path ->
                match readTextFileArg "ask --queries-file" path with
                | Error msg -> 1, renderError opts.Format "usage" msg
                | Ok content ->
                    // Разбить по строкам. Строки вида "#label: <имя>" задают метку
                    // для СЛЕДУЮЩЕГО непустого/не-% запроса.
                    // Пустые строки и "%-комментарии" игнорируются везде.
                    let allLines = content.Split('\n') |> Array.map (fun s -> s.Trim()) |> Array.toList

                    // Распознать #label: строки и привязать их к запросам
                    let mutable currentLabel: string option = None
                    let mutable queryResults: (string * Query * string option) list = []  // (queryText, query, label)
                    let mutable labelsSeen = Collections.Generic.HashSet<string>()
                    let mutable lineNum = 0
                    let mutable err: (int * string) option = None

                    for line in allLines do
                        lineNum <- lineNum + 1
                        if err.IsNone then
                            if line.Length > 0 && line.StartsWith "#label:" then
                                // Это строка метки
                                let labelPart = line.Substring(7).Trim()  // после "#label:"
                                if labelPart.Length = 0 then
                                    err <- Some(1, renderError opts.Format "usage" $"строка {lineNum}: #label: требует имя")
                                else
                                    // Проверить дубликат
                                    if labelsSeen.Contains labelPart then
                                        err <- Some(1, renderError opts.Format "usage" $"дубликат метки: {labelPart}")
                                    else
                                        labelsSeen.Add labelPart |> ignore
                                        currentLabel <- Some labelPart
                            elif line.Length = 0 || line.StartsWith "%" then
                                // Пустая строка или комментарий — игнорируем, метка сохраняется
                                ()
                            else
                                // Это запрос
                                match parseQueryText line with
                                | Error msg ->
                                    let errMsg = sprintf "строка %d: %s" lineNum msg
                                    err <- Some(1, renderError opts.Format "parse" errMsg)
                                | Ok q ->
                                    let qErrs = checkQuery q
                                    if not qErrs.IsEmpty then
                                        let errMsg = sprintf "строка %d: %s" lineNum (qErrs |> List.map string |> String.concat "; ")
                                        err <- Some(2, renderError opts.Format "check" errMsg)
                                    else
                                        queryResults <- queryResults @ [(line, q, currentLabel)]
                                        currentLabel <- None  // Метка применена, сброс

                    match err with
                    | Some (code, msg) -> code, msg
                    | None ->
                        // Материализовать модель один раз
                        let mat =
                            match shared with
                            | Some (edb, own) -> materializeSharedOwn edb own db allFacts opts.Limits
                            | None ->
                                materializePreparedLazy db opts.Limits
                        match mat with
                        | Error e -> 2, renderError opts.Format "eval" (string e)
                        | Ok (stats, prepared) ->
                            // Индекс модели — один раз на ВСЕ запросы пакета (раньше —
                            // дважды на каждый запрос, ~1,7 с на 3 млн фактов); это полный
                            // индекс материализации (не строится заново). Строим
                            // до замера: elapsedMs — время вычисления запроса.
                            prepared.Prepare ()
                            // Для каждого запроса: вычислить ответы с замером времени
                            let sw = Diagnostics.Stopwatch()
                            let results =
                                queryResults
                                |> List.map (fun (queryText, q, label) ->
                                    sw.Restart()
                                    let answers = answerOnPrepared prepared q
                                    sw.Stop()
                                    { BatchQueryResult.Query = queryText
                                      Answers = answers
                                      ElapsedMs = sw.ElapsedMilliseconds
                                      Label = label })

                            // Флаг --gate: проверить констрейнты .dl-программы после
                            // материализации. Единый сериализатор (renderQueriesBatch) —
                            // форма results одинакова при pass/fail; отличается лишь
                            // объект gate и exit-код.
                            let gateViolations =
                                if opts.Gate then Some (checkConstraintsOn db prepared) else None
                            let exitCode =
                                match gateViolations with
                                | Some (_ :: _) -> 2   // есть нарушения — гейт провален
                                | _ -> 0
                            exitCode, renderQueriesBatch opts.Format results stats opts.Stats gateViolations

            | None ->
                // Одиночный запрос (старая логика)
                let queryTextResult =
                    match opts.Query with
                    | Some q -> Ok q
                    | None ->
                        match opts.QueryFile with
                        | Some path -> readTextFileArg "ask --query-file" path
                        | None -> Error "ask: не задан запрос (позиционный аргумент или --query/-q или --query-file)"
                match queryTextResult with
                | Error msg -> 1, renderError opts.Format "usage" msg
                | Ok qText ->
                    match parseQueryText qText with
                    | Error msg -> 1, renderError opts.Format "parse" msg
                    | Ok q ->
                        // Safety-проверка целей запроса — симметрично телу правила:
                        // небезопасный not/!=/сравнение должны давать диагностику,
                        // а не тихий неверный ответ (docs/query-safety-bug.md).
                        let qErrs = checkQuery q
                        if not qErrs.IsEmpty then
                            2, renderError opts.Format "check" (qErrs |> List.map string |> String.concat "; ")
                        else
                            match queryWithStats db q opts.Limits with
                            | Error e -> 2, renderError opts.Format "eval" (string e)
                            | Ok (answers, stats) ->
                                // Применить фильтр, если задан
                                match opts.Filter with
                                | None ->
                                    0, renderAnswers opts.Format answers (if opts.Stats then Some stats else None)
                                | Some filterStr ->
                                    match parseFilterSpec filterStr with
                                    | Error msg -> 1, renderError opts.Format "usage" msg
                                    | Ok filterSpec ->
                                        // Проверить, что переменная существует в запросе
                                        let queryVars = getQueryVariables q
                                        if not (List.contains filterSpec.Variable queryVars) then
                                            1, renderError opts.Format "usage" $"фильтр: переменная {filterSpec.Variable} отсутствует в запросе"
                                        else
                                            let filteredAnswers = applyFilter filterSpec answers
                                            0, renderAnswers opts.Format filteredAnswers (if opts.Stats then Some stats else None)

/// Выполнить explain: факт -> дерево вывода.
let private cmdExplain (opts: CliOptions) : int * string =
    if opts.Files.IsEmpty then 1, renderError opts.Format "usage" "explain: не задан файл (или - для stdin)"
    else
        match loadAll None opts with
        | Error ("usage", e) -> 1, renderError opts.Format "usage" e
        | Error (kind, msg) -> 2, renderError opts.Format kind msg
        | Ok db ->
                // Получить текст факта из inline или из файла
                let factTextResult =
                    match opts.Fact with
                    | Some f -> Ok f
                    | None ->
                        match opts.FactFile with
                        | Some path -> readTextFileArg "explain --fact-file" path
                        | None -> Error "explain: не задан факт (позиционный аргумент или --fact или --fact-file)"
                match factTextResult with
                | Error msg -> 1, renderError opts.Format "usage" msg
                | Ok fText ->
                    match parseFactText fText with
                    | Error msg -> 1, renderError opts.Format "parse" msg
                    | Ok atom ->
                        match explain db atom ExplainDefaultDepth opts.Limits with
                        | Error (FactNotFound (f, whyNot)) ->
                            1, renderWhyNot opts.Format f whyNot
                        | Ok tree -> 0, renderExplain opts.Format tree

/// Выполнить check: parse + семантические проверки, БЕЗ вычисления.
/// Для CI и петли LLM «сгенерил → проверил → починил»: быстрая валидация
/// без материализации модели (roadmap P1 «инструменты и UX»).
let private cmdCheck (opts: CliOptions) : int * string =
    if opts.Files.IsEmpty then 1, renderError opts.Format "usage" "check: не задан файл (или - для stdin)"
    else
        match loadAll None opts with
        | Error ("usage", e) -> 1, renderError opts.Format "usage" e
        | Error (kind, msg) -> 2, renderError opts.Format kind msg
        | Ok db ->
                0,
                (match opts.Format with
                 | Text -> $"OK: {db.Facts.Count} фактов, {db.Rules.Length} правил."
                 | Json ->
                    // Симметрично другим командам: ok:true + счётчики.
                    let ms = new IO.MemoryStream()
                    (
                        use w = new Text.Json.Utf8JsonWriter(ms, Text.Json.JsonWriterOptions(Indented = true))
                        w.WriteStartObject()
                        w.WriteBoolean("ok", true)
                        w.WriteNumber("facts", db.Facts.Count)
                        w.WriteNumber("rules", db.Rules.Length)
                        w.WriteEndObject()
                    )
                    ms.ToArray() |> Text.Encoding.UTF8.GetString)

// ---------------- batch: несколько программ в одном процессе ----------------

/// Строка JSON-строки (кириллица — как есть, без \uXXXX).
let private jsonString (s: string) : string =
    let opts = Text.Json.JsonSerializerOptions(Encoder = System.Text.Encodings.Web.JavaScriptEncoder.UnsafeRelaxedJsonEscaping)
    Text.Json.JsonSerializer.Serialize(s, opts)

/// Сводка кэша импорта одной строкой (stderr при --stats).
let private cacheSummary (c: ImportCache) : string =
    $"batch: @csv — файлов прочитано {c.FilesRead} (перечитано из-за изменения: {c.Reloads}), " +
    $"попаданий кэша {c.Hits}, время чтения+разбора {c.ImportMs} мс; " +
    $"наборов фактов собрано {c.SetBuilds} (из кэша целиком {c.SetHits}), время сборки {c.SetMs} мс; " +
    $"общих слоёв EDB создано {c.EdbBuilds}, переиспользовано {c.EdbHits}"

/// Выполнить все задания batch ПОТОКОВО: после каждого задания его секция
/// сразу уходит в emit (пакет идёт минуты — вывод не должен ждать конца).
/// Каждое задание — обычный cmdAsk над СВОЕЙ базой (правила/факты/ограничения
/// не пересекаются между программами; лимиты — на каждое задание отдельно),
/// общий только кэш импорта @csv. Ошибка задания не прерывает остальные.
/// Формат вывода:
///   text: на задание — строка «######## <путь программы>», затем ТОЧНО вывод
///         `ask` (с завершающим переводом строки); в конце «######## итого»
///         и по строке «<путь>: exit=<код>, <время> мс».
///   json: один объект {"jobs":[{"program","exit","elapsedMs","result":<вывод ask>}],
///         "exit": <итоговый>, "cache": {...}} (cache — только с --stats).
/// info — диагностика (stderr): по строке на задание и сводка кэша (с --stats).
/// Возвращает итоговый код — максимум кодов заданий.
let runBatch (cache: ImportCache) (opts: CliOptions) (emit: string -> unit) (info: string -> unit) : int =
    let json = (opts.Format = Json)
    // Перевод строки как у печати ask (printfn): вывод секции побайтово равен отдельному ask.
    let nl = Environment.NewLine
    let n = opts.Jobs.Length
    let results = ResizeArray<string * int * int64>()
    if json then emit "{\n  \"jobs\": [\n"
    opts.Jobs
    |> List.iteri (fun idx job ->
        let prog = List.head job.Files
        if not json then emit ("######## " + prog + nl)
        let sw = Diagnostics.Stopwatch.StartNew()
        let code, out =
            try EngineSwitches.With(job.Engine, fun () -> cmdAsk (Some cache) job)
            with ex -> 2, renderError job.Format "internal" $"{ex.GetType().Name}: {ex.Message}"
        sw.Stop()
        results.Add((prog, code, sw.ElapsedMilliseconds))
        if json then
            let sep = if idx = 0 then "" else ",\n"
            emit (sep + "    {\n      \"program\": " + jsonString prog + ",\n      \"exit\": " + string code + ",\n      \"elapsedMs\": " + string sw.ElapsedMilliseconds + ",\n      \"result\": " + out.Replace("\n", "\n      ") + "\n    }")
        else emit (out + nl)
        if job.Stats then
            info $"batch [{idx + 1}/{n}] {prog}: exit={code}, {sw.ElapsedMilliseconds} мс; кэш: прочитано {cache.FilesRead}, попаданий {cache.Hits}"
        // Модель завершённого задания больше не нужна: собрать мусор сейчас,
        // а не в разгар следующего (иначе пик WS = две модели).
        if idx < n - 1 then
            GC.Collect()
            GC.WaitForPendingFinalizers())
    let worst = results |> Seq.map (fun (_, c, _) -> c) |> Seq.max
    if json then
        let cacheJson =
            if opts.Stats then
                $",\n  \"cache\": {{ \"filesRead\": {cache.FilesRead}, \"reloads\": {cache.Reloads}, \"hits\": {cache.Hits}, \"importMs\": {cache.ImportMs}, \"setBuilds\": {cache.SetBuilds}, \"setHits\": {cache.SetHits}, \"setMs\": {cache.SetMs} }}"
            else ""
        emit ("\n  ],\n  \"exit\": " + string worst + cacheJson + "\n}\n")
    else
        let sb = Text.StringBuilder()
        sb.Append("######## итого").Append(nl) |> ignore
        for (prog, code, ms) in results do
            sb.Append(prog).Append(": exit=").Append(code).Append(", ").Append(ms).Append(" мс").Append(nl) |> ignore
        emit (sb.ToString())
    if opts.Stats then info (cacheSummary cache)
    worst

/// batch в «собранном» виде (для Cli.run/execute): весь вывод одной строкой
/// без завершающего перевода строки (его добавит печать, как у остальных команд).
let private batchCollect (opts: CliOptions) : int * string =
    let sb = Text.StringBuilder()
    let code = runBatch (ImportCache()) opts (fun s -> sb.Append s |> ignore) ignore
    let text = sb.ToString()
    let nl = Environment.NewLine
    code, (if text.EndsWith nl then text.Substring(0, text.Length - nl.Length) else text)

/// Потоковый вход для Program.fs: разобрать аргументы batch и выполнить.
/// Ошибки аргументов/справка — один emit, как у прочих команд.
let runBatchStreaming (argv: string[]) (emit: string -> unit) (info: string -> unit) : int =
    match parseArgs argv with
    | Error usage -> emit (usage + "\n"); 1
    | Ok opts when opts.Command = "help" -> emit (helpText () + "\n"); 0
    | Ok opts -> runBatch (ImportCache()) opts emit info

/// Обработать разобранные аргументы: вернуть (код выхода, вывод).
/// Команда "repl" здесь не обрабатывается — её запускает Program.fs.
let execute (opts: CliOptions) : int * string =
    match opts.Command with
    | "help" -> 0, helpText ()
    | "run" -> EngineSwitches.With(opts.Engine, fun () -> cmdRun opts)
    | "ask" -> EngineSwitches.With(opts.Engine, fun () -> cmdAsk None opts)
    | "batch" -> batchCollect opts
    | "explain" -> EngineSwitches.With(opts.Engine, fun () -> cmdExplain opts)
    | "check" -> EngineSwitches.With(opts.Engine, fun () -> cmdCheck opts)
    | _ -> 0, ""

/// Главный вход для CLI: разобрать аргументы и выполнить команду.
/// Для команды repl возвращает (0, "") — Program.fs сам запускает REPL.
let run (argv: string[]) : int * string =
    match parseArgs argv with
    | Error usage -> 1, usage
    | Ok opts -> execute opts
