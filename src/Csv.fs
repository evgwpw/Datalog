module Datalog.Csv

// ============================================================
// Csv.fs
// ============================================================
// Импорт фактов из CSV (roadmap P3, трек C1). Директива в .dl-файле
//   @csv edge from "edges.csv" header.
// превращает каждую строку данных файла в факт edge(<колонки>...).
// Программа остаётся самодостаточной: один и тот же файл работает
// в CLI/REPL/MCP одинаково (резолв пути делает вызывающая сторона,
// см. Cli.buildDatabase — относительный путь от каталога .dl).
//
// Формат CSV — подмножество RFC 4180, своё (без зависимостей):
//   - разделитель — запятая; перевод строки — LF или CRLF;
//   - ячейка в кавычках может содержать запятые и переводы строк;
//     кавычка внутри — удвоение "" (RFC 4180);
//   - BOM в начале файла срезается; пустые строки игнорируются.
//
// Типизация колонки → терм Datalog (автоматическая):
//   целое int64 со знаком (без пробелов)          -> Int
//   идентификатор (строчная буква, далее буквы/
//   цифры/_, как константа языка)                 -> Const
//   всё остальное (пробелы, запятые внутри и пр.) -> Str
// ============================================================

open System
open System.Globalization
open Datalog.Ast

/// Ошибка CSV-импорта: номер строки файла (1-based, где начинается
/// строка данных) + человекочитаемое описание.
type CsvError =
    { Line: int
      Message: string }
    override this.ToString() = $"строка {this.Line}: {this.Message}"

/// Накопитель символов текущей ячейки: массив char с ростом вместо
/// StringBuilder — ячейку можно отдать как ReadOnlySpan (поиск в словаре
/// интернирования без создания строки) и создать string только при промахе.
type private CellBuf() =
    let mutable buf: char[] = Array.zeroCreate 256
    let mutable len = 0
    member _.Length = len
    member _.Append(c: char) =
        if len = buf.Length then Array.Resize(&buf, buf.Length * 2)
        buf.[len] <- c
        len <- len + 1
    member _.Clear() = len <- 0
    member _.Span : ReadOnlySpan<char> = ReadOnlySpan<char>(buf, 0, len)
    override _.ToString() = String(buf, 0, len)

/// Приёмник событий сканера: каждая завершённая ячейка и каждая завершённая
/// строка данных. Сканер ничего не накапливает сам (потоковый разбор).
[<AbstractClass>]
type private CsvSink() =
    /// Завершена очередная ячейка строки (содержимое — в буфере, валидно только на время вызова).
    abstract Cell: CellBuf -> unit
    /// Завершена строка данных: номер строки начала и число ячеек.
    abstract EndRow: line: int * cells: int -> unit

/// Потоковый конечный автомат разбора CSV: один проход по тексту, события —
/// в приёмник. Возвращает ошибку разбора (незакрытые кавычки) либо None.
/// Посимвольная семантика — прежняя: кавычки и переводы внутри кавычек —
/// часть ячейки, `""` — литеральная кавычка (RFC 4180), '"' открывает кавычки
/// только в пустой ячейке, '\r' вне кавычек пропускается, пустые строки
/// (и хвостовые переводы) игнорируются, BOM в начале срезается (смещением,
/// без копии текста — файл может быть в сотни МБ).
let private scanCsv (text: string) (sink: CsvSink) : CsvError option =
    // BOM срезаем порядковым сравнением (ловушка культуры — см. PLAN.md).
    let start = if text.Length > 0 && text.[0] = '\uFEFF' then 1 else 0
    let cell = CellBuf()
    // Состояние автомата — в массиве/refs, а не в let mutable: finishCell/
    // finishRow — замыкания и не могут захватывать mutable-локали.
    let cellCount = ref 0           // ячеек в накапливаемой строке
    let rowStartLine = ref 1        // строка, где начинается накапливаемая строка
    let rowStarted = ref false
    let mutable line = 1            // текущая строка (1-based)
    let mutable i = start
    let mutable inQuotes = false
    let mutable err: CsvError option = None
    let finishCell () =
        sink.Cell cell
        cell.Clear()
        cellCount.Value <- cellCount.Value + 1
    // Начать строку данных: зафиксировать номер строки, где она началась
    // (для адресных ошибок ragged-строк).
    let beginRow (ln: int) =
        if not rowStarted.Value then
            rowStarted.Value <- true
            rowStartLine.Value <- ln
    let finishRow () =
        finishCell ()
        sink.EndRow(rowStartLine.Value, cellCount.Value)
        cellCount.Value <- 0
        rowStarted.Value <- false
    while i < text.Length do
        let c = text.[i]
        if inQuotes then
            if c = '"' then
                if i + 1 < text.Length && text.[i + 1] = '"' then
                    cell.Append '"'; i <- i + 2
                else inQuotes <- false; i <- i + 1
            elif c = '\n' then cell.Append '\n'; line <- line + 1; i <- i + 1
            else cell.Append c; i <- i + 1
        else
            match c with
            | '"' when cell.Length = 0 -> inQuotes <- true; beginRow line; i <- i + 1
            | ',' -> finishCell (); beginRow line; i <- i + 1
            | '\r' -> i <- i + 1   // CRLF: \r пропускаем, строку закроет \n
            | '\n' ->
                if rowStarted.Value then finishRow ()
                line <- line + 1; i <- i + 1
            | _ -> cell.Append c; beginRow line; i <- i + 1
    if inQuotes then
        err <- Some { Line = line; Message = "незакрытые кавычки — нет закрывающей '\"'" }
    if err.IsNone && rowStarted.Value then finishRow ()   // последняя строка без \n
    err

/// Разобрать CSV-текст в строки данных: (номер строки начала, ячейки).
/// Посимвольный конечный автомат (scanCsv); кавычки и переводы внутри
/// кавычек считаются частью ячейки, `""` — литеральная кавычка (RFC 4180).
/// Пустые строки (и хвостовые переводы) игнорируются.
/// Материализует все строки как строки .NET — для больших файлов импорта
/// используется csvAtoms (потоково, без промежуточного списка строк).
let parseCsv (input: string) : Result<(int * string list) list, CsvError> =
    let rows = ResizeArray<int * string list>()
    let cells = ResizeArray<string>()
    let sink =
        { new CsvSink() with
            member _.Cell buf = cells.Add (buf.ToString())
            member _.EndRow(line, _) =
                rows.Add (line, List.ofSeq cells)
                cells.Clear() }
    match scanCsv input sink with
    | Some e -> Error e
    | None -> Ok (List.ofSeq rows)

/// Строгое целое (без пробелов вокруг — « 42 » остаётся строкой).
let private parseIntExact (s: string) : int64 option =
    if s.Length = 0 then None
    else
        let body = if s.[0] = '-' || s.[0] = '+' then s.Substring(1) else s
        if body.Length = 0 || not (body |> Seq.forall Char.IsDigit) then None
        else match Int64.TryParse s with true, v -> Some v | _ -> None

/// Строгое десятичное (без пробелов; содержит точку как разделитель).
/// Формат: [+/-]целая_часть.дробная_часть, где дробная часть не пуста (хотя бы одна цифра).
let private parseDecExact (s: string) : decimal option =
    if s.Length = 0 || not (s.Contains '.') then None
    else
        try
            match Decimal.TryParse(s, NumberStyles.Number ||| NumberStyles.AllowLeadingSign, CultureInfo.InvariantCulture) with
            | true, v -> Some v
            | _ -> None
        with _ -> None

/// Ячейка CSV → терм: Int | Dec | Const | Str.
/// Порядок важен: сначала целое (без точки), затем десятичное (с точкой),
/// затем идентификатор (как константа языка), остальное — Str (кавычки добавит рендер).
let csvTerm (cell: string) : Term =
    match parseIntExact cell with
    | Some v -> Int v
    | None ->
        match parseDecExact cell with
        | Some v -> Dec v
        | None ->
            let isIdent =
                cell.Length > 0
                && Char.IsLower cell.[0]
                && cell |> Seq.forall (fun c -> Char.IsLetter c || Char.IsDigit c || c = '_')
            if isIdent then Const cell else Str cell

// ------------------------------------------------------------
// Интернирование ячеек на время импорта одного файла
// ------------------------------------------------------------
// Одинаковые строки ячеек одной колонки → один объект Term (csvTerm
// вызывается только для уникальных значений). На логах: Trace — 5 %
// уникальных, Template — 25 значений на 841 тыс. строк (см. docs/load-profile.md,
// M2): живая память атомов −58 %, разбор не медленнее.
// Колонки с почти уникальными значениями (Span, Seq, Parent) интернировать
// бессмысленно — запись словаря (~40 байт) без выигрыша, поэтому интернирование
// АДАПТИВНО: каждые InternWindow строк данных колонка проверяется, и если
// в окне больше половины ячеек оказались новыми (промахи словаря > 50 %),
// интернирование колонки навсегда отключается, а словарь освобождается.
// Окно 4096 строк: Parent (74 % уникальных) и Span (100 %) отключаются
// после первого окна, потеряв ≤4096 записей; Trace (5 %), Name/Kind/Role/
// Node/Status/Template (≈0 %), StartMs (21 %) остаются. Жёсткий предел
// размера словаря — InternMaxEntries (защита памяти для колонок, у которых
// доля новых значений ниже порога, но абсолютное число огромно).
// Семантика Term не меняется: Term иммутабелен, равенство структурное.

/// Размер окна (строк данных) для решения «интернировать колонку или нет».
[<Literal>]
let private InternWindow = 4096

/// Жёсткий предел числа записей словаря одной колонки.
[<Literal>]
let private InternMaxEntries = 1_000_000

/// Колонок с индексом ≥ этого предела не интернируем (ragged-строки с
/// тысячами колонок не должны плодить тысячи словарей).
[<Literal>]
let private InternMaxColumns = 256

/// Состояние интернирования одной колонки.
type private ColumnIntern() =
    let dict = Collections.Generic.Dictionary<string, Term>()
    let mutable alt = dict.GetAlternateLookup<ReadOnlySpan<char>>()
    let mutable active = true
    let mutable misses = 0
    member _.Active = active
    /// Терм ячейки: из словаря (без создания строки) либо csvTerm + запись.
    member _.Get(span: ReadOnlySpan<char>) : Term =
        let mutable t = Unchecked.defaultof<Term>
        if alt.TryGetValue(span, &t) then t
        else
            let s = span.ToString()
            let t = csvTerm s
            dict.[s] <- t
            misses <- misses + 1
            if dict.Count >= InternMaxEntries then active <- false
            t
    /// Конец окна из rows строк: отключить колонку, если >50 % ячеек были новыми.
    member _.EndWindow(rows: int) =
        if active && misses * 2 > rows then active <- false
        if not active then dict.Clear(); dict.TrimExcess()
        misses <- 0

/// Приёмник сканера для csvAtoms: из ячеек сразу строит атомы (без
/// промежуточных списков строк). Ошибки, не относящиеся к разбору, откладываются
/// (pending) — приоритет ошибок прежний, см. csvAtomsArray.
type private AtomSink(predicate: string, expectedArity: int option, hasHeader: bool) =
    inherit CsvSink()
    let atoms = ResizeArray<Atom>()
    let terms = ResizeArray<Term>()            // термы текущей строки данных
    let columns = ResizeArray<ColumnIntern>()  // интернирование по колонкам
    let mutable pending: CsvError option = None
    let mutable headerSeen = not hasHeader
    let mutable headerLine = 1
    let mutable headerArity = -1
    let mutable dataRows = 0
    let mutable arity = -1
    member _.Atoms = atoms
    member _.DataRows = dataRows
    member _.Pending = pending
    override _.Cell buf =
        // Заголовок и строки после первой ошибки — только считаем (число ячеек
        // приходит в EndRow), термы не строим.
        if headerSeen && pending.IsNone then
            let col = terms.Count
            let t =
                if col >= InternMaxColumns then csvTerm (buf.ToString())
                else
                    while columns.Count <= col do columns.Add (ColumnIntern())
                    let ci = columns.[col]
                    if ci.Active then ci.Get buf.Span else csvTerm (buf.ToString())
            terms.Add t
    override _.EndRow(line, n) =
        if not headerSeen then
            headerSeen <- true
            headerLine <- line
            headerArity <- n
        else
            dataRows <- dataRows + 1
            if dataRows = 1 then
                // Итоговая арность: приоритет expectedArity > headerArity > арность первой строки.
                arity <-
                    match expectedArity with
                    | Some a -> a
                    | None -> if hasHeader then headerArity else n
                // 1. Если есть header — должно быть headerArity == arity
                if hasHeader && headerArity <> arity then
                    pending <- Some { Line = headerLine
                                      Message = $"header из {headerArity} колонок, а ожидалось {arity} (арность {predicate}/{arity})" }
                // 2. Если expectedArity задан — должно быть firstRowArity == expectedArity
                elif expectedArity.IsSome && n <> expectedArity.Value then
                    pending <- Some { Line = line
                                      Message = $"строка данных из {n} колонок, а ожидалось {expectedArity.Value} (арность {predicate}/{expectedArity.Value})" }
            if pending.IsNone then
                if n <> arity then
                    pending <- Some { Line = line
                                      Message = $"строка из {n} колонок, а ожидалось {arity} (арность {predicate}/{arity})" }
                else
                    let mutable l: Term list = []
                    for k = terms.Count - 1 downto 0 do l <- terms.[k] :: l
                    atoms.Add { Predicate = predicate; Terms = l }
                    if dataRows % InternWindow = 0 then
                        for ci in columns do ci.EndWindow InternWindow
        terms.Clear()

/// Превратить CSV-текст в факты одного предиката ПОТОКОВО: один проход
/// scanCsv, без промежуточных списков строк/ячеек, с интернированием ячеек.
/// Результат — ResizeArray (для fold по базе без лишней копии списка).
/// Если expectedArity задан — проверить соответствие; иначе вывести из первой строки.
/// При hasHeader — проверить число колонок header == arity (если он есть).
/// Расхождение числа колонок в любой строке — ошибка с номером строки.
/// Приоритет ошибок прежний: ошибка разбора (кавычки) > «нет строк данных» >
/// header/арность первой строки > первая ragged-строка. Поэтому после первой
/// «отложенной» ошибки файл досканируется до конца (термы уже не строятся).
let csvAtomsArray (predicate: string) (expectedArity: int option) (hasHeader: bool) (input: string) : Result<ResizeArray<Atom>, CsvError> =
    let sink = AtomSink(predicate, expectedArity, hasHeader)
    match scanCsv input sink with
    | Some e -> Error e
    | None ->
        if sink.DataRows = 0 then
            Error { Line = 1; Message = "нет строк данных — файл пуст или содержит только заголовок" }
        else
            match sink.Pending with
            | Some e -> Error e
            | None -> Ok sink.Atoms

/// Превратить CSV-текст в список фактов одного предиката (обёртка над csvAtomsArray).
let csvAtoms (predicate: string) (expectedArity: int option) (hasHeader: bool) (input: string) : Result<Atom list, CsvError> =
    csvAtomsArray predicate expectedArity hasHeader input |> Result.map List.ofSeq
