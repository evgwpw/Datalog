module Datalog.Evaluator

// ============================================================
// Evaluator.fs
// ============================================================
// Стратифицированное BOTTOM-UP вычисление наименьшей модели.
//
// Отличия от старой версии:
// 1. Вычисление идёт по СТРАТАМ (Checks.computeStrata): внутри страта
//    правила не читают друг друга через отрицание, поэтому naive
//    итерации до фикспойнта дают корректный результат.
// 2. Вместо перебора вселенной Хербранда — JOIN по фактам:
//    положительный литерал тела порождает подстановки из фактов
//    с тем же предикатом, а не декартово произведение констант.
//    (Семантические проверки Checks.fs гарантируют, что все
//    переменные связаны, поэтому join всегда завершается.)
// 3. Поддерживаются литералы Pos / Neg / Eq / Neq.
// 4. Есть защитные ЛИМИТЫ (maxFacts, maxIterations, timeoutMs):
//    программа от LLM не должна подвесить интерпретатор.
// ============================================================

open System
open System.Globalization
open Datalog.Ast
open Datalog.Unification
open Datalog.Checks
open Datalog.FactIndex
open Datalog.Interp
open Datalog.Store

/// Защитные ограничения вычисления.
type Limits =
    { MaxFacts: int        // максимум фактов в модели
      MaxIterations: int   // максимум итераций фикспойнта суммарно
      TimeoutMs: int }     // максимальное время вычисления, мс

    /// Разумные значения по умолчанию.
    static member Default = { MaxFacts = 100_000; MaxIterations = 10_000; TimeoutMs = 10_000 }

/// Ошибка вычисления: сработал лимит, программа нестратифицируема
/// или запрос небезопасен (цели не прошли safety-проверку).
type EvalError =
    | LimitExceeded of string
    | NotStratifiable of CheckError list
    | UnsafeQuery of CheckError list
    override this.ToString() =
        match this with
        | LimitExceeded msg -> msg
        | NotStratifiable errs -> errs |> List.map string |> String.concat "; "
        | UnsafeQuery errs -> errs |> List.map string |> String.concat "; "

/// Статистика материализации: для флага --stats и MCP.
/// Iterations — суммарные проходы guard (bootstrap+дельта-раунды по всем
/// стратам); TotalFacts — размер итоговой модели; DerivedFacts — выведенные
/// правилами (TotalFacts - EDB); ElapsedMs — чистое время materialize
/// (без parse/checks); FactsHash — sha256 по отсортированным фактам.
/// Хеш ЛЕНИВЫЙ (FactsHashLazy): на ~3 млн фактов его вычисление стоит секунды и
/// гигабайты аллокаций, а нужен он только при печати статистики (--stats,
/// JSON, MCP include_stats). Свойство FactsHash — прежний строковый доступ
/// (значение считается при первом обращении и запоминается).
type Stats =
    { Strata: int
      Iterations: int
      TotalFacts: int
      DerivedFacts: int
      ElapsedMs: int64
      FactsHashLazy: Lazy<string> }
    /// sha256-хеш модели (16 hex); вычисляется при первом обращении.
    member this.FactsHash : string = this.FactsHashLazy.Value
    override this.ToString() =
        $"страт: {this.Strata}, итераций: {this.Iterations}, фактов всего: {this.TotalFacts} (выведено {this.DerivedFacts}), время: {this.ElapsedMs} мс, хеш: {this.FactsHash}"

/// Движок соединения тела правила: интерпретатор (эталон, Interp.fs) или
/// скомпилированный план (Plan.fs/Exec.fs). Результаты побитово совпадают.
type Engine =
    | Interpreted
    | Compiled

/// Переключатели движка (флаги CLI `--engine compiled|interp`, `--profile-rules`).
/// Текущий движок: переопределение потока (EngineSwitches.With — им пользуются
/// Cli и тесты, не мешая параллельным тестам), иначе умолчание процесса.
type EngineSwitches private () =
    [<ThreadStatic; DefaultValue>]
    static val mutable private overrideEngine : int   // 0 — нет, 1 — Interpreted, 2 — Compiled
    /// Профиль по правилам: время/счётчики на каждое правило (stderr после материализации;
    /// работает на интерпретаторе, включает его принудительно).
    static member val ProfileRules = false with get, set
    /// GC-статистика материализации (число сборок, паузы, аллокации) в stderr.
    static member val ProfileGc = false with get, set
    /// Движок по умолчанию — скомпилированный план; интерпретатор (эталон) — `--engine interp`.
    static member val DefaultEngine = Engine.Compiled with get, set
    /// Движок для текущего потока.
    static member Current : Engine =
        match EngineSwitches.overrideEngine with
        | 1 -> Engine.Interpreted
        | 2 -> Engine.Compiled
        | _ -> EngineSwitches.DefaultEngine
    /// Выполнить f с указанным движком в текущем потоке (None — без переопределения).
    static member With (engine: Engine option, f: unit -> 'a) : 'a =
        let saved = EngineSwitches.overrideEngine
        match engine with
        | Some Engine.Interpreted -> EngineSwitches.overrideEngine <- 1
        | Some Engine.Compiled -> EngineSwitches.overrideEngine <- 2
        | None -> ()
        try f () finally EngineSwitches.overrideEngine <- saved

/// Нарушение integrity constraint: число решений тела > порог.
/// Порог 0 = старое поведение (нарушение при любом решении).
type ConstraintViolation =
    { /// Текст констрейнта (как в программе, без заземления).
      Body: Lit list
      /// Максимально допустимое число решений.
      Limit: int
      /// Фактическое число найденных решений (всех distinct).
      Count: int
      /// Первые (limit+1) заземлённых тел — свидетели нарушения.
      /// Каждый элемент — список заземлённых литералов (заземлённое тело).
      Witnesses: Lit list list }
    override this.ToString() =
        let body = this.Body |> List.map string |> String.concat ", "
        $":- {body}. — решений {this.Count}, порог {this.Limit}"

/// Один ответ на запрос: заземлённый атом первой цели
/// и привязки видимых переменных (кроме анонимных _G*).
type QueryAnswer =
    { Atom: Atom
      Bindings: (Name * Term) list }
    override this.ToString() =
        if this.Bindings.IsEmpty then string this.Atom
        else
            let b = this.Bindings |> List.map (fun (v, t) -> $"{v} = {t}") |> String.concat ", "
            $"{this.Atom}  [{b}]"

// ------------------------------------------------------------
// Вычисление конъюнкции литералов поверх множества фактов
// ------------------------------------------------------------

/// reorderBody для юнит-тестов: Index приватен, поэтому тестам нужен
/// публичный вход. Индекс строится по фактам базы (EDB).
let reorderBodyForTests (db: Database) (body: Lit list) : Lit list * Map<int, int> =
    reorderBody (factsByPred db.Facts) body



/// НАИВНАЯ (старая) реализация материализации — сохранена для инвариант-тестов:
/// модель semi-naive обязана побитово совпадать с моделью этого вычислителя.
let private materializeNaive (db: Database) (limits: Limits) : Result<Set<Atom>, EvalError> =
    match computeStrata db.Rules with
    | None -> Error (NotStratifiable (checkStratification db.Rules))
    | Some strata ->
        // Группируем правила по страту головы и идём снизу вверх.
        let rulesByStratum =
            db.Rules
            |> List.groupBy (fun r -> strata.[r.Head.Predicate])
            |> List.sortBy fst
        let sw = Diagnostics.Stopwatch.StartNew()
        let mutable iterations = 0
        let mutable result = Ok db.Facts
        for (_stratum, rules) in rulesByStratum do
            match result with
            | Error _ -> ()
            | Ok facts ->
                // Фикспойнт внутри страта: правила одного страта могут
                // образовывать положительные циклы (рекурсия).
                let rec iterate (facts: Set<Atom>) (index: Index) : Set<Atom> =
                    iterations <- iterations + 1
                    if iterations > limits.MaxIterations then
                        result <- Error (LimitExceeded $"превышен лимит итераций ({limits.MaxIterations}) — вероятно, бесконечное вычисление")
                        facts
                    elif sw.ElapsedMilliseconds > int64 limits.TimeoutMs then
                        result <- Error (LimitExceeded $"превышен лимит времени ({limits.TimeoutMs} мс)")
                        facts
                    else
                        let newHeads =
                            rules
                            |> List.collect (fun rule ->
                                evalBodyDelta index (emptyIndex()) -1 (fun a -> Set.contains a facts) rule.Body
                                |> List.map (groundHead rule))
                        let merged = (facts, newHeads) ||> List.fold (fun acc h -> Set.add h acc)
                        if merged.Count > limits.MaxFacts then
                            result <- Error (LimitExceeded $"превышен лимит фактов ({limits.MaxFacts}) — программа порождает слишком много фактов")
                            facts
                        elif merged = facts then facts
                        else iterate merged (factsByPred merged)
                let final = iterate facts (factsByPred facts)
                // iterate мог установить Error (лимит) — не затираем его.
                match result with
                | Ok _ -> result <- Ok final
                | Error _ -> ()
        result

/// SEMI-NAIVE материализация: bootstrap + дельта-цикл на страт.
///
/// Принцип: любой факт, впервые выводимый в раунде k+1, обязан использовать
/// во теле хотя бы один факт, добавленный в раунде k (иначе он был бы выведен
/// раньше). Поэтому вместо джойна по всей базе достаточно, чтобы ОДНА из
/// положительных целей тела правила матчилась против дельты (свежих фактов),
/// а остальные — против полной базы. Дельта-позиции = положительные цели,
/// чей предикат принадлежит текущему страту (предикаты нижних стратов
/// уже неизменны — дельта по ним пуста по построению).
///
/// Правила без положительной цели из текущего страта участвуют только
/// в bootstrap: в дельта-цикле они ничего нового дать не могут.
/// Инвариант: результат побитово равен materializeNaive (см. тесты).

/// Потоковый кормитель SHA-256 для хеша модели: элементы (строки фактов или готовые
/// UTF-8-блоки) подаются в порядке сортировки, разделитель '\n' — только МЕЖДУ
/// элементами (как у String.concat). Результат — первые 8 байт в 16 hex НИЖНЕГО регистра.
type private HashFeed() =
    let sha = System.Security.Cryptography.IncrementalHash.CreateHash(System.Security.Cryptography.HashAlgorithmName.SHA256)
    let enc = Text.UTF8Encoding(false)
    let buf : byte[] = Array.zeroCreate 65536
    let mutable n = 0
    let mutable first = true
    let flush () =
        if n > 0 then
            sha.AppendData(buf, 0, n)
            n <- 0
    let separator () =
        if first then first <- false
        else
            if n = buf.Length then flush ()
            buf.[n] <- 10uy
            n <- n + 1
    /// Следующая строка.
    member _.AddString (str: string) =
        separator ()
        let maxBytes = enc.GetMaxByteCount str.Length
        if maxBytes > buf.Length then
            // Очень длинная строка — отдельным буфером (редкость).
            flush ()
            sha.AppendData(enc.GetBytes str)
        else
            if n + maxBytes > buf.Length then flush ()
            n <- n + enc.GetBytes(str, 0, str.Length, buf, n)
    /// Следующий блок: уже закодированные в UTF-8 отсортированные строки через '\n'.
    member _.AddBlock (bytes: byte[]) =
        separator ()
        flush ()
        sha.AppendData bytes
    member _.Finish () : string =
        flush ()
        sha.GetHashAndReset()
        |> Array.take 8
        |> Array.map (fun b -> b.ToString("x2"))
        |> String.concat ""
    interface IDisposable with
        member _.Dispose() = sha.Dispose()

/// Вычислить SHA256-хеш множества фактов для аудита модели.
/// Первые 8 байт в 16 hex-символах НИЖНЕГО регистра; детерминирован через Ordinal-сортировку.
/// Потоковый вариант: строки фактов сортируются в массиве (Ordinal), а SHA-256
/// кормится инкрементально (IncrementalHash) UTF-8-байтами строк через
/// разделитель '\n' — побитово тот же результат, что у хеша от
/// `String.concat "\n"`, но без одной гигантской строки и её байтового
/// буфера (в профиле они давали ~2 ГБ на LOH и +5,4 ГБ аллокаций).
let factsHash (facts: Set<Atom>) : string =
    let strs : string[] = Array.zeroCreate facts.Count
    let mutable k = 0
    for a in facts do
        strs.[k] <- a.ToString()
        k <- k + 1
    Array.Sort(strs, StringComparer.Ordinal)
    use feed = new HashFeed()
    for str in strs do feed.AddString str
    feed.Finish ()

/// Хранилище интернированных фактов по Set<Atom> (null — интернирование невозможно: факты
/// с переменными или десятичные одного значения разного масштаба).
let private internStore (facts: Set<Atom>) : Store =
    try
        let st = Store(TermTable(), null)
        for a in facts do st.AddAtom a |> ignore
        st.CommitAll()
        st.MarkInit()
        st
    with NoIntern _ -> null

/// Модель, подготовленная к запросам: факты + индекс по (предикат, арность).
/// Индекс всей модели (~3 млн фактов) стоит ~1,7 с, поэтому строится ЛЕНИВО и
/// РОВНО ОДИН РАЗ на модель — и разделяется всеми запросами пакета
/// (`ask --queries-file`). Индекс (Index) внутренний; снаружи виден только
/// этот тип и answerOnPrepared. Порядок фактов в индексе — порядок обхода
/// Set (как у прежнего factsByPred), поэтому ответы не меняются.
/// Скомпилированные запросы идут по ИНТЕРНИРОВАННОМУ хранилищу (Store): если модель
/// получена из materializeShared/materializePrepared, это тот самый полный индекс
/// материализации (кортежи id всех фактов модели; порядок: исходные факты, затем
/// выведенные) — второй раз он не строится, а итоговый Set<Atom> не собирается вовсе,
/// пока его не спросят (Facts — лениво: на 3 млн фактов это секунды). Для модели из
/// Set<Atom> хранилище строится по нему при первом запросе (интернирование), Atom-индекс
/// — только для интерпретатора (`--engine interp`) и фактов вне допущений интернирования.
/// Ответы запросов сортируются и дедуплицируются, поэтому порядок внутри индекса на них
/// не влияет.
/// Не потокобезопасен для параллельных запросов (индекс лениво достраивает
/// колоночные словари), как и прежний путь — запросы идут последовательно.
type PreparedFacts internal (facts: Lazy<Set<Atom>>, index: Lazy<Index>, store: Lazy<Store>) =
    new(facts: Set<Atom>) =
        PreparedFacts(Lazy<Set<Atom>>.CreateFromValue facts, lazy (factsByPred facts), lazy (internStore facts))
    /// Факты модели (итоговый Set<Atom>; для модели материализации собирается при первом обращении).
    member _.Facts : Set<Atom> = facts.Value
    /// Индекс по предикатам (строится при первом обращении).
    member internal _.Index : Index = index.Value
    /// Интернированное хранилище (null — интернирование невозможно).
    member internal _.Store : Store = store.Value
    /// Построить структуры для запросов заранее (чтобы не входить во время ответов): хранилище для
    /// скомпилированного движка, Atom-индекс — для интерпретатора и невозможного интернирования.
    member _.Prepare() : unit =
        if EngineSwitches.Current = Engine.Compiled then
            if isNull store.Value then index.Value |> ignore
        else index.Value |> ignore

/// Строка факта как Atom.ToString: pred(t1, t2, ...) — по строке интернированного отношения.
let private renderRow (t: TermTable) (pred: Name) (arity: int) (data: int[]) (row: int) (sb: Text.StringBuilder) : string =
    if arity = 0 then pred
    else
        sb.Clear().Append(pred).Append('(') |> ignore
        for j in 0 .. arity - 1 do
            if j > 0 then sb.Append(", ") |> ignore
            sb.Append(t.Text data.[row * arity + j]) |> ignore
        sb.Append(')').ToString()

/// Неизменяемый слой EDB одного CSV-файла (batch): множество «известных» фактов
/// и индекс (с колоночными индексами), построенные ОДИН РАЗ и разделяемые всеми
/// программами пакета, импортирующими этот файл. Дубликаты строк схлопываются.
/// Строится лениво при первом обращении; после построения содержимое не меняется
/// (ленивые колоночные словари индекса достраиваются при чтении — batch
/// последователен, потокобезопасность не нужна).
/// Два представления одного и того же: интернированное (кортежи id в таблице символов
/// `table`, по нему считает скомпилированный движок) и прежнее по Atom (интерпретатор,
/// факты вне допущений интернирования); строится только нужное. Слои одного пакета
/// обязаны делить ОДНУ таблицу символов (иначе их id несравнимы и материализация идёт
/// прежним путём): ImportCache передаёт общую; без таблицы слой берёт собственную.
type EdbLayer(pred: Name, atoms: seq<Atom>, table: TermTable) =
    let built =
        lazy (
            let known = Collections.Generic.HashSet<Atom>()
            let idx = Index()
            for a in atoms do
                if known.Add a then idx.Add a
            known, idx)
    // Интернированные отношения слоя по арности (null — не строились / NoIntern).
    let mutable rels : Collections.Generic.Dictionary<int, Rel> = null
    let mutable relsState = 0   // 0 — не строились, 1 — готовы, 2 — интернирование невозможно
    let tryRels () : Collections.Generic.Dictionary<int, Rel> =
        if relsState = 0 then
            try
                let d = Collections.Generic.Dictionary<int, Rel>()
                let mutable buf : int[] = Array.zeroCreate 8
                for a in atoms do
                    let n = a.Terms.Length
                    if buf.Length < n then buf <- Array.zeroCreate n
                    let mutable j = 0
                    for t in a.Terms do
                        buf.[j] <- table.Intern t
                        j <- j + 1
                    let r =
                        match d.TryGetValue n with
                        | true, r -> r
                        | _ ->
                            let r = Rel(pred, n, null)
                            d.[n] <- r
                            r
                    r.TryAdd buf |> ignore
                for r in d.Values do
                    r.Commit()
                    r.InitTotal <- r.Total
                rels <- d
                relsState <- 1
            with NoIntern _ -> relsState <- 2
        rels
    // Какое представление брать (не строя второе без нужды): уже построенное, иначе по движку.
    let preferRels () =
        if relsState = 1 then rels
        elif built.IsValueCreated then null
        elif EngineSwitches.Current = Engine.Compiled then tryRels ()
        else null
    // Строки фактов слоя (без дубликатов, в произвольном порядке).
    let strings () : string[] =
        match preferRels () with
        | null ->
            let known = fst built.Value
            let strs : string[] = Array.zeroCreate known.Count
            let mutable k = 0
            for a in known do
                strs.[k] <- a.ToString()
                k <- k + 1
            strs
        | d ->
            let strs = ResizeArray<string>()
            let sb = Text.StringBuilder()
            for r in d.Values do
                let data = r.Data
                for row in 0 .. r.Total - 1 do strs.Add(renderRow table r.Pred r.Arity data row sb)
            strs.ToArray()
    // Блок хеша модели (--stats): строки фактов слоя в порядке Ordinal, закодированные
    // в UTF-8 и соединённые '\n' (без хвоста), + первая строка (для слияния с остальными).
    // Строки одного предиката образуют в общей Ordinal-сортировке НЕПРЕРЫВНЫЙ отрезок
    // (общий префикс «pred(»), поэтому блок целиком вставляется в поток хеша без
    // пересортировки и перекодирования — если у программы нет своих фактов этого
    // предиката (см. factsHashShared). Строится при первом хешировании; держится
    // на весь пакет (≈ размер CSV в UTF-8).
    let block =
        lazy (
            let strs = strings ()
            Array.Sort(strs, StringComparer.Ordinal)
            let enc = Text.UTF8Encoding(false)
            let mutable total = max 0 (strs.Length - 1)
            for s in strs do total <- total + enc.GetByteCount s
            let bytes : byte[] = Array.zeroCreate total
            let mutable pos = 0
            for i in 0 .. strs.Length - 1 do
                if i > 0 then
                    bytes.[pos] <- 10uy
                    pos <- pos + 1
                pos <- pos + enc.GetBytes(strs.[i], 0, strs.[i].Length, bytes, pos)
            (if strs.Length > 0 then strs.[0] else ""), bytes)
    new(pred: Name, atoms: seq<Atom>) = EdbLayer(pred, atoms, TermTable())
    /// Предикат, который задаёт CSV-файл (все атомы слоя — этого предиката).
    member _.Pred : Name = pred
    /// Таблица символов слоя.
    member _.Table : TermTable = table
    member _.Count : int =
        match preferRels () with
        | null -> (fst built.Value).Count
        | d -> d.Values |> Seq.sumBy (fun r -> r.Total)
    member internal _.Known : Collections.Generic.HashSet<Atom> = fst built.Value
    member internal _.Index : Index = snd built.Value
    member internal _.HashBlock : string * byte[] = block.Value
    member internal _.Atoms : seq<Atom> = fst built.Value :> seq<Atom>
    /// Строки фактов слоя (для хеша, когда у программы есть свои факты этого предиката).
    member internal _.Strings : string[] = strings ()
    /// Интернированные отношения слоя (по арности); null — интернирование невозможно.
    member internal _.Rels : Collections.Generic.Dictionary<int, Rel> = tryRels ()

/// Неизменяемый базовый слой EDB программы batch: набор слоёв EdbLayer (по одному
/// на CSV-импорт; предикаты слоёв различны — «один предикат, один CSV»). Программа
/// материализуется поверх него (materializeShared): свои и выведенные факты живут
/// в её собственном слое (отдельный HashSet и многоуровневый Index с базовыми
/// слоями-parents), сами слои не меняются, поэтому выведенное одной программой не
/// видно другой. Сам BaseEdb дёшев (словарь предикат -> слой): набор импортов у
/// программ пакета разный, а тяжёлые слои делятся между ними.
type BaseEdb(layers: EdbLayer list) =
    let byPred = Collections.Generic.Dictionary<Name, EdbLayer>()
    do
        for l in layers do
            if not (byPred.TryAdd(l.Pred, l)) then invalidArg "layers" $"два слоя EDB с предикатом {l.Pred}"
    // Все слои делят одну таблицу символов — их id сравнимы.
    let sameTable =
        match layers with
        | [] -> false
        | l0 :: rest -> rest |> List.forall (fun l -> obj.ReferenceEquals(l.Table, l0.Table))
    let baseRels =
        lazy (
            if not sameTable then null
            else
                let d = Collections.Generic.Dictionary<struct (Name * int), Rel>()
                let mutable ok = true
                for l in layers do
                    match l.Rels with
                    | null -> ok <- false
                    | rs -> for kv in rs do d.[struct (l.Pred, kv.Key)] <- kv.Value
                if ok then d else null)
    /// Всего базовых фактов (без дубликатов).
    member _.Count : int = layers |> List.sumBy (fun l -> l.Count)
    /// Есть ли факт в базовых слоях.
    member internal _.Contains (a: Atom) : bool =
        match byPred.TryGetValue a.Predicate with
        | true, l -> l.Known.Contains a
        | _ -> false
    member internal _.Indexes : Index list = layers |> List.map (fun l -> l.Index)
    member internal _.Layers : EdbLayer list = layers
    /// Общая таблица символов слоёв (null — слои с разными таблицами или пусто).
    member internal _.Table : TermTable = if sameTable then layers.Head.Table else null
    /// Базовые отношения всех слоёв по (предикат, арность) (null — интернирование невозможно).
    member internal _.BaseRels : Collections.Generic.Dictionary<struct (Name * int), Rel> = baseRels.Value

/// Общий хвост хеша модели: собственные строки (ownStrs) + блоки слоёв EDB. Базовые факты
/// не рендерятся и не сортируются заново: строки предиката образуют непрерывный отрезок
/// общей Ordinal-сортировки (общий префикс «pred(»), поэтому готовый блок слоя
/// (EdbLayer.HashBlock, считается один раз на пакет) вставляется в поток целиком в нужное
/// место; сортируются только свои+выведенные факты. Слой, чей предикат встречается среди
/// собственных (собственные факты поверх CSV или вывод в тот же предикат), не берётся
/// блоком: его факты идут в общую сортировку.
let private hashTail (edb: BaseEdb option) (ownStrs: ResizeArray<string>) (ownPreds: Collections.Generic.HashSet<Name>) : string =
    let blocks = ResizeArray<string * byte[]>()
    match edb with
    | Some e ->
        for l in e.Layers do
            if ownPreds.Contains l.Pred || l.Pred.Contains '(' then
                for s in l.Strings do ownStrs.Add s
            else blocks.Add l.HashBlock
    | None -> ()
    let strs = ownStrs.ToArray()
    Array.Sort(strs, StringComparer.Ordinal)
    let blocks = blocks.ToArray()
    Array.Sort(blocks, { new Collections.Generic.IComparer<string * byte[]> with
                            member _.Compare((a, _), (b, _)) = String.CompareOrdinal(a, b) })
    use feed = new HashFeed()
    // Слияние: блок идёт раньше строки, если его первая строка меньше.
    let mutable bi = 0
    for s in strs do
        while bi < blocks.Length && String.CompareOrdinal(fst blocks.[bi], s) < 0 do
            feed.AddBlock (snd blocks.[bi])
            bi <- bi + 1
        feed.AddString s
    while bi < blocks.Length do
        feed.AddBlock (snd blocks.[bi])
        bi <- bi + 1
    feed.Finish ()

/// Хеш модели «слои EDB + своё» — то же значение, что factsHash от всей модели (по Atom).
let private factsHashShared (edb: BaseEdb) (own: seq<Atom>) : string =
    let ownStrs = ResizeArray<string>()
    let ownPreds = Collections.Generic.HashSet<Name>()
    for a in own do
        ownStrs.Add(a.ToString())
        ownPreds.Add a.Predicate |> ignore
    hashTail (Some edb) ownStrs ownPreds

/// То же по интернированному хранилищу: строки собственных фактов рендерятся по кортежам id
/// (тексты термов запоминаются в таблице символов).
let private factsHashInterned (edb: BaseEdb option) (store: Store) : string =
    let t = store.Table
    let ownStrs = ResizeArray<string>()
    let ownPreds = Collections.Generic.HashSet<Name>()
    let sb = Text.StringBuilder()
    for r in store.OwnRels do
        // Строки подъёма копируют базовый слой — они не «свои».
        let start = if isNull r.Parent then 0 else r.Parent.Total
        if r.Total > start then ownPreds.Add r.Pred |> ignore
        let data = r.Data
        for row in start .. r.Total - 1 do ownStrs.Add(renderRow t r.Pred r.Arity data row sb)
    hashTail edb ownStrs ownPreds

/// Ядро материализации. edb = Some: db.Facts = слои EDB + own (own — собственные
/// факты программы, могут пересекаться с базовыми), структуры по базовым фактам
/// берутся из edb, а не строятся заново; семантика лимитов/статистики прежняя
/// (TotalFacts/MaxFacts считаются по ВСЕМ фактам: базовые + свои + выведенные).
/// Возвращает модель, статистику и PreparedFacts поверх полного индекса.
/// ПРЕЖНИЙ путь на Atom-индексах: интерпретатор (`--engine interp`, эталон) и откат
/// скомпилированного движка, когда интернирование невозможно (см. NoIntern в Store.fs).
let private materializeCoreAtoms (edb: BaseEdb option) (own: Set<Atom>) (db: Database) (limits: Limits)
        : Result<Set<Atom> * Stats * PreparedFacts, EvalError> =
    match computeStrata db.Rules with
    | None -> Error (NotStratifiable (checkStratification db.Rules))
    | Some strata ->
        let rulesByStratum =
            db.Rules
            |> List.groupBy (fun r -> strata.[r.Head.Predicate])
            |> List.sortBy fst
        let sw = Diagnostics.Stopwatch.StartNew()
        let gcAlloc0 = GC.GetTotalAllocatedBytes(false)
        let gcPause0 = GC.GetTotalPauseDuration()
        let gcCount0 = [| GC.CollectionCount 0; GC.CollectionCount 1; GC.CollectionCount 2 |]
        let mutable iterations = 0
        let mutable err : EvalError option = None
        // Общий накопитель модели: факты всех стратов (нижние — стабильны).
        // HashSet — мутабельный: вставка O(1), копий деревьев нет.
        // (Оптимизация памяти: immutable Set на сотнях тысяч фактов порождал
        // миллионы узлов дерева и ронял testhost по OOM.)
        // С общим слоем EDB knownSet — только СВОЙ слой (собственные + выведенные),
        // базовые факты проверяются через baseHas (слоя нет — всегда false).
        let hasBase = edb.IsSome
        let baseCount = match edb with Some e -> e.Count | None -> 0
        let baseHas (a: Atom) = match edb with Some e -> e.Contains a | None -> false
        let knownSet = Collections.Generic.HashSet<Atom>()
        let fullIdx =
            match edb with
            | None ->
                db.Facts |> Set.iter (fun a -> knownSet.Add a |> ignore)
                factsByPred db.Facts
            | Some e ->
                let idx = Index(e.Indexes)
                // Собственные факты, которых нет в базовом слое (дубликаты — дедуп).
                for a in own do
                    if not (e.Contains a) && knownSet.Add a then idx.Add a
                idx
        let knownCount () = baseCount + knownSet.Count
        let isKnown = fun (a: Atom) -> knownSet.Contains a || (hasBase && baseHas a)
        let tryAdd (a: Atom) = if hasBase && baseHas a then false else knownSet.Add a
        // ВЫВЕДЕННЫЕ факты (всё, что knownSet принял сверх db.Facts) — итоговый
        // Set строится как db.Facts + derived, а не пересобирается с нуля из knownSet.
        let derived = ResizeArray<Atom>()
        // Счётчик итераций/времени/фактов. false = лимит сработал.
        let guard () =
            iterations <- iterations + 1
            if iterations > limits.MaxIterations then
                err <- Some (LimitExceeded $"превышен лимит итераций ({limits.MaxIterations}) — вероятно, бесконечное вычисление"); false
            elif sw.ElapsedMilliseconds > int64 limits.TimeoutMs then
                err <- Some (LimitExceeded $"превышен лимит времени ({limits.TimeoutMs} мс)"); false
            elif knownCount () > limits.MaxFacts then
                err <- Some (LimitExceeded $"превышен лимит фактов ({limits.MaxFacts}) — программа порождает слишком много фактов"); false
            else true
        // Движок соединения: интерпретатор (эталон, Interp.fs) или скомпилированный
        // план (Plan.fs/Exec.fs). Профиль правил (--profile-rules): на интерпретаторе —
        // подробный, на плане — только время/вызовы/головы по правилам.
        let profiling = EngineSwitches.ProfileRules
        let engine = EngineSwitches.Current
        let matProf = MatProf()
        // Свежие факты текущего commit (общий буфер: commit не реентерабелен).
        let freshBuf = ResizeArray<Atom>()
        /// Добавить кандидатов в модель + полный индекс; вернуть реально новые.
        /// Это и дедупликация, и признак завершения (пустая дельта = фикспойнт).
        let commit (produce: (Atom -> unit) -> unit) : Atom list =
            freshBuf.Clear()
            // Дедуп внутри пачки обеспечивает сам knownSet.Add (второй раз вернёт false).
            produce (fun a -> if tryAdd a then freshBuf.Add a)
            for a in freshBuf do fullIdx.Add a
            derived.AddRange freshBuf
            List.ofSeq freshBuf
        for (stratum, rules) in rulesByStratum do
            if err.IsNone then
                // Предикаты текущего страта: только по ним бывают дельты.
                let stratumPreds = rules |> List.map (fun r -> r.Head.Predicate) |> Set.ofList
                // JOIN ORDER (P2): Pos-цели каждого правила переставляются
                // жадно по селективности — один раз на страт, не в цикле.
                // Дельта-позиции пересчитываются по переставленному телу
                // через карту old->new (та же цель читает дельту, что и раньше).
                // Инвариант semi-naive == naive валидирует перестановку.
                let reorderedRules =
                    rules |> List.map (fun r ->
                        let body', mapping = reorderBody fullIdx r.Body
                        let positions =
                            r.Body |> List.indexed
                                   |> List.choose (fun (i, lit) ->
                                        match lit with
                                        | Pos a when Set.contains a.Predicate stratumPreds ->
                                            // mapping покрывает все индексы тела
                                            mapping |> Map.tryFind i
                                        | _ -> None)
                        { r with Body = body' }, positions)
                let rr = Array.ofList reorderedRules
                let profs : RuleProf[] =
                    if profiling then
                        rr |> Array.map (fun (r, _) ->
                            let rp = RuleProf(string r, stratum)
                            matProf.Rules.Add rp
                            rp)
                    else null
                /// Один проход тела правила k: дельта-цель на позиции p (-1 — нет дельты).
                let runBody (k: int) (deltaIdx: Index) (p: int) (sink: Atom -> unit) =
                    let r = fst rr.[k]
                    if profiling then
                        let rp = profs.[k]
                        rp.Calls <- rp.Calls + 1L
                        let t0 = Diagnostics.Stopwatch.GetTimestamp()
                        evalBodyIterProf rp fullIdx deltaIdx p isKnown 0 r.Body Map.empty
                            (fun s ->
                                let c0 = freshBuf.Count
                                sink (groundHead r s)
                                if freshBuf.Count > c0 then rp.Fresh <- rp.Fresh + 1L)
                        let dt = Diagnostics.Stopwatch.GetTimestamp() - t0
                        rp.TTotal <- rp.TTotal + dt
                        if p < 0 then rp.TBoot <- rp.TBoot + dt
                    else
                        evalBodyIter fullIdx deltaIdx p isKnown 0 r.Body Map.empty
                            (fun s -> sink (groundHead r s))
                let mutable round = 0
                let mutable roundStart = Diagnostics.Stopwatch.GetTimestamp()
                let noteRound (deltaSize: int) =
                    if profiling then
                        let now = Diagnostics.Stopwatch.GetTimestamp()
                        let ms = float (now - roundStart) * 1000.0 / float Diagnostics.Stopwatch.Frequency
                        matProf.Rounds.Add(struct (stratum, round, ms, deltaSize))
                        round <- round + 1
                        roundStart <- now
                // BOOTSTRAP: один наивный проход всех правил по полной базе.
                // Заводит базовые правила (напр. path(X,Y) :- edge(X,Y)),
                // у которых нет цели из текущего страта.
                let mutable delta =
                    if guard () then
                        commit (fun sink ->
                            for k in 0 .. rr.Length - 1 do
                                runBody k (emptyIndex()) -1 sink)
                    else []
                noteRound delta.Length
                // ДЕЛЬТА-ЦИКЛ: каждый раунд — только прирост.
                while err.IsNone && not delta.IsEmpty && guard () do
                    let deltaIdx = indexOfSeq delta            // дельта мала → дёшево
                    delta <-
                        commit (fun sink ->
                            for k in 0 .. rr.Length - 1 do
                                for p in snd rr.[k] do
                                    runBody k deltaIdx p sink)
                    noteRound delta.Length
        sw.Stop()
        if EngineSwitches.ProfileGc then
            eprintfn "GC материализации: %d мс из %d мс (паузы), сборок gen0/1/2: %d/%d/%d, аллоцировано %d МБ, пик WS процесса %d МБ"
                (int (GC.GetTotalPauseDuration() - gcPause0).TotalMilliseconds) sw.ElapsedMilliseconds
                (GC.CollectionCount 0 - gcCount0.[0]) (GC.CollectionCount 1 - gcCount0.[1]) (GC.CollectionCount 2 - gcCount0.[2])
                ((GC.GetTotalAllocatedBytes(false) - gcAlloc0) / 1048576L) (Diagnostics.Process.GetCurrentProcess().PeakWorkingSet64 / 1048576L)
        if profiling then
            matProf.Report (sprintf "%d правил, %d страт" db.Rules.Length rulesByStratum.Length) sw.ElapsedMilliseconds (eprintfn "%s")
        match err with
        | Some e -> Error e
        | None ->
            // db.Facts + только выведенные: пересборка 1,9 млн исходных фактов
            // из knownSet стоила ~4,8 с, добавка ~0,5 млн выведенных — доли секунды.
            let facts = Seq.fold (fun acc a -> Set.add a acc) db.Facts derived
            let stats =
                { Strata = rulesByStratum.Length
                  Iterations = iterations
                  TotalFacts = knownCount ()
                  DerivedFacts = knownCount () - db.Facts.Count
                  ElapsedMs = sw.ElapsedMilliseconds
                  FactsHashLazy = lazy (match edb with Some e -> factsHashShared e knownSet | None -> factsHash facts) }
            Ok (facts, stats, PreparedFacts(Lazy<Set<Atom>>.CreateFromValue facts, Lazy<Index>.CreateFromValue fullIdx, lazy (internStore facts)))

/// Ядро материализации на ИНТЕРНИРОВАННЫХ фактах (скомпилированный движок, Store.fs/Exec.fs):
/// те же страты, раунды, порядок целей, лимиты и статистика, что у materializeCoreAtoms, но
/// факты — кортежи id в плоских массивах, множество известных — открытая адресация по ним,
/// подстановка — int[] слотов, голова не материализуется в Atom. Итоговый Set<Atom>
/// собирается ЛЕНИВО (только на границе: Facts/materialize*). Исключение NoIntern — данные вне
/// допущений интернирования (переменная в факте, десятичные одного значения разного масштаба,
/// правило вне подмножества плана): вызывающий повторяет вычисление прежним путём.
let private materializeCoreInterned (edb: BaseEdb option) (own: Set<Atom>) (db: Database) (allFacts: Lazy<Set<Atom>>) (limits: Limits)
        : Result<Lazy<Set<Atom>> * Stats * PreparedFacts, EvalError> =
    match computeStrata db.Rules with
    | None -> Error (NotStratifiable (checkStratification db.Rules))
    | Some strata ->
        let rulesByStratum =
            db.Rules
            |> List.groupBy (fun r -> strata.[r.Head.Predicate])
            |> List.sortBy fst
        let sw = Diagnostics.Stopwatch.StartNew()
        let gcAlloc0 = GC.GetTotalAllocatedBytes(false)
        let gcPause0 = GC.GetTotalPauseDuration()
        let gcCount0 = [| GC.CollectionCount 0; GC.CollectionCount 1; GC.CollectionCount 2 |]
        let mutable iterations = 0
        let mutable err : EvalError option = None
        // Таблица символов и базовые слои: с общим слоем EDB — таблица пакета, базовые
        // отношения слоёв делятся между программами; свой слой — собственные + выведенные.
        let table, baseRels =
            match edb with
            | Some e -> e.Table, e.BaseRels
            | None -> TermTable(), null
        if isNull table || (edb.IsSome && isNull baseRels) then raise (NoIntern "слои EDB без общей таблицы символов")
        let store = Store(table, baseRels)
        let baseCount = match edb with Some e -> e.Count | None -> 0
        // Начальные факты: db.Facts (без слоя) либо собственные факты поверх слоя
        // (дубликаты базовых и друг друга — дедуп по TryAdd).
        (match edb with
         | None -> for a in allFacts.Value do store.AddAtom a |> ignore
         | Some _ -> for a in own do store.AddAtom a |> ignore)
        // Отношения голов заводятся заранее (с подъёмом из базового слоя): их набор не меняется.
        for r in db.Rules do store.GetOwn(r.Head.Predicate, r.Head.Terms.Length) |> ignore
        store.CommitAll()
        store.MarkInit()
        let knownCount () = baseCount + store.OwnCount
        // Фактов к началу вычисления (базовые + собственные без дубликатов): всё сверх — выведенное.
        let initKnown = knownCount ()
        // Счётчик итераций/времени/фактов. false = лимит сработал.
        let guard () =
            iterations <- iterations + 1
            if iterations > limits.MaxIterations then
                err <- Some (LimitExceeded $"превышен лимит итераций ({limits.MaxIterations}) — вероятно, бесконечное вычисление"); false
            elif sw.ElapsedMilliseconds > int64 limits.TimeoutMs then
                err <- Some (LimitExceeded $"превышен лимит времени ({limits.TimeoutMs} мс)"); false
            elif knownCount () > limits.MaxFacts then
                err <- Some (LimitExceeded $"превышен лимит фактов ({limits.MaxFacts}) — программа порождает слишком много фактов"); false
            else true
        let countOf (p: Name) (n: int) : int =
            let r = store.Find(p, n)
            if isNull r then 0 else r.Vis
        /// Закоммитить свежие строки (сделать видимыми, внести в индексы); вернуть дельту
        /// (диапазоны свежих строк по отношениям) и число новых фактов (0 = фикспойнт).
        let commit () : struct (DeltaSet * int) =
            let ds = DeltaSet()
            let mutable n = 0
            for r in store.OwnRels do
                if r.Total > r.Vis then
                    let lo = r.Vis
                    r.Commit()
                    ds.Add(r, lo, r.Vis)
                    n <- n + (r.Vis - lo)
            struct (ds, n)
        for (_stratum, rules) in rulesByStratum do
            if err.IsNone then
                // Предикаты текущего страта: только по ним бывают дельты.
                let stratumPreds = rules |> List.map (fun r -> r.Head.Predicate) |> Set.ofList
                // JOIN ORDER (P2): Pos-цели каждого правила переставляются жадно по
                // селективности (число видимых строк отношения) — один раз на страт.
                let reorderedRules =
                    rules |> List.map (fun r ->
                        let body', mapping = reorderBodyBy countOf r.Body
                        let positions =
                            r.Body |> List.indexed
                                   |> List.choose (fun (i, lit) ->
                                        match lit with
                                        | Pos a when Set.contains a.Predicate stratumPreds -> mapping |> Map.tryFind i
                                        | _ -> None)
                        { r with Body = body' }, positions)
                let rr = Array.ofList reorderedRules
                // Планы над id (по одному на правило); правило вне подмножества плана — на прежний путь.
                let plans : Exec.XPlan[] =
                    rr |> Array.map (fun (r, _) ->
                        match Plan.compileRule r with
                        | null -> raise (NoIntern "правило вне подмножества скомпилированного плана")
                        | p -> Exec.prepare table p)
                let heads = rr |> Array.map (fun (r, _) -> store.GetOwn(r.Head.Predicate, r.Head.Terms.Length))
                // BOOTSTRAP: один наивный проход всех правил по полной базе.
                let mutable delta =
                    if guard () then
                        for k in 0 .. rr.Length - 1 do
                            Exec.run plans.[k] store null -1 heads.[k] |> ignore
                        commit ()
                    else struct (null, 0)
                // ДЕЛЬТА-ЦИКЛ: каждый раунд — только прирост.
                while err.IsNone && (let struct (_, n) = delta in n > 0) && guard () do
                    let struct (ds, _) = delta
                    for k in 0 .. rr.Length - 1 do
                        for p in snd rr.[k] do
                            Exec.run plans.[k] store ds p heads.[k] |> ignore
                    delta <- commit ()
        sw.Stop()
        if EngineSwitches.ProfileGc then
            eprintfn "GC материализации: %d мс из %d мс (паузы), сборок gen0/1/2: %d/%d/%d, аллоцировано %d МБ, пик WS процесса %d МБ"
                (int (GC.GetTotalPauseDuration() - gcPause0).TotalMilliseconds) sw.ElapsedMilliseconds
                (GC.CollectionCount 0 - gcCount0.[0]) (GC.CollectionCount 1 - gcCount0.[1]) (GC.CollectionCount 2 - gcCount0.[2])
                ((GC.GetTotalAllocatedBytes(false) - gcAlloc0) / 1048576L) (Diagnostics.Process.GetCurrentProcess().PeakWorkingSet64 / 1048576L)
        match err with
        | Some e -> Error e
        | None ->
            // Итоговый Set<Atom> = db.Facts + выведенные (строки отношений после InitTotal);
            // строится по требованию — в batch он не нужен вовсе.
            let facts =
                lazy (
                    let mutable acc = allFacts.Value
                    for r in store.OwnRels do
                        for row in r.InitTotal .. r.Total - 1 do
                            acc <- Set.add (r.AtomOf(table, row)) acc
                    acc)
            let stats =
                { Strata = rulesByStratum.Length
                  Iterations = iterations
                  TotalFacts = knownCount ()
                  DerivedFacts = knownCount () - initKnown
                  ElapsedMs = sw.ElapsedMilliseconds
                  FactsHashLazy = lazy (factsHashInterned edb store) }
            let prepared = PreparedFacts(facts, lazy (factsByPred facts.Value), Lazy<Store>.CreateFromValue store)
            Ok (facts, stats, prepared)

/// Ядро материализации: скомпилированный движок — на интернированных фактах (откат на Atom-пути
/// при NoIntern), интерпретатор (`--engine interp`) и профиль правил — на Atom-индексах.
let private materializeCoreLazy (edb: BaseEdb option) (own: Set<Atom>) (db: Database) (allFacts: Lazy<Set<Atom>>) (limits: Limits)
        : Result<Lazy<Set<Atom>> * Stats * PreparedFacts, EvalError> =
    let atoms () =
        materializeCoreAtoms edb own { db with Facts = allFacts.Value } limits
        |> Result.map (fun (f, s, p) -> Lazy<Set<Atom>>.CreateFromValue f, s, p)
    if EngineSwitches.Current = Engine.Compiled && not EngineSwitches.ProfileRules then
        try materializeCoreInterned edb own db allFacts limits
        with NoIntern _ -> atoms ()
    else atoms ()

let private materializeCore (edb: BaseEdb option) (own: Set<Atom>) (db: Database) (limits: Limits)
        : Result<Set<Atom> * Stats * PreparedFacts, EvalError> =
    materializeCoreLazy edb own db (Lazy<Set<Atom>>.CreateFromValue db.Facts) limits |> Result.map (fun (f, s, p) -> f.Value, s, p)


let materializeWithStats (db: Database) (limits: Limits) : Result<Set<Atom> * Stats, EvalError> =
    materializeCore None Set.empty db limits |> Result.map (fun (f, s, _) -> f, s)

/// materializeWithStats + PreparedFacts с готовым индексом модели (без второй
/// постройки индекса для запросов).
let materializePrepared (db: Database) (limits: Limits) : Result<Set<Atom> * Stats * PreparedFacts, EvalError> =
    materializeCore None Set.empty db limits

/// materializePrepared без итоговой модели Set<Atom>: она собирается лениво (prepared.Facts) —
/// на ~2 млн выведенных фактов это секунды, а запросам и констрейнтам она не нужна.
let materializePreparedLazy (db: Database) (limits: Limits) : Result<Stats * PreparedFacts, EvalError> =
    materializeCoreLazy None Set.empty db (Lazy<Set<Atom>>.CreateFromValue db.Facts) limits |> Result.map (fun (_, s, p) -> s, p)

/// materializeShared без итоговой модели Set<Atom> (см. materializePreparedLazy).
let materializeSharedLazy (edb: BaseEdb) (own: Set<Atom>) (db: Database) (limits: Limits) : Result<Stats * PreparedFacts, EvalError> =
    materializeCoreLazy (Some edb) own db (Lazy<Set<Atom>>.CreateFromValue db.Facts) limits |> Result.map (fun (_, s, p) -> s, p)

/// Материализация пакета (batch) поверх слоя EDB, когда ПОЛНЫЙ db.Facts не собран: db.Facts может
/// содержать только собственные факты программы (own), а слой + собственные отдаёт allFacts —
/// лениво (нужен лишь итоговому Set<Atom> и откату на Atom-путь). Статистика та же, что у
/// materializeShared; Set<Atom> с CSV-фактами (секунды на миллионы) в batch не собирается вовсе.
let materializeSharedOwn (edb: BaseEdb) (own: Set<Atom>) (db: Database) (allFacts: Lazy<Set<Atom>>) (limits: Limits)
        : Result<Stats * PreparedFacts, EvalError> =
    materializeCoreLazy (Some edb) own db allFacts limits |> Result.map (fun (_, s, p) -> s, p)

/// Материализация поверх общего слоя EDB (batch): db.Facts обязан быть равен
/// слои EDB + own. Результат (модель, статистика) побитово тот же, что у
/// materializeWithStats db; дополнительно — PreparedFacts с готовым индексом модели.
let materializeShared (edb: BaseEdb) (own: Set<Atom>) (db: Database) (limits: Limits)
        : Result<Set<Atom> * Stats * PreparedFacts, EvalError> =
    materializeCore (Some edb) own db limits

/// Материализация без статистики (старая сигнатура для CLI/REPL/MCP/тестов).
let materialize (db: Database) (limits: Limits) : Result<Set<Atom>, EvalError> =
    materializeWithStats db limits |> Result.map fst

/// Инвариант semi-naive: модель нового materialize побитово равна модели
/// наивного materializeNaive. Публично — для инвариант-тестов (Tests.fs).
/// Только для тестов и отладки; в CLI/MCP не используется.
let materializeNaiveForTests (db: Database) (limits: Limits) : Result<Set<Atom>, EvalError> =
    materializeNaive db limits

// ------------------------------------------------------------
// Запросы
// ------------------------------------------------------------

/// Решения конъюнкции целей по модели (запросы, констрейнты): текущим движком. reorder —
/// переставить цели жадно по селективности (запросы; констрейнты идут в написанном порядке).
/// Скомпилированный план идёт по интернированному хранилищу модели и даёт те же подстановки
/// в том же порядке; тело вне подмножества плана, факты вне допущений интернирования
/// (NoIntern) и `--engine interp` считает интерпретатор по Atom-индексу.
let private solveGoals (model: PreparedFacts) (reorder: bool) (goals: Lit list) : Subst list =
    let interp () =
        let idx = model.Index
        let facts = model.Facts
        let g = if reorder then fst (reorderBody idx goals) else goals
        evalBodyDelta idx (emptyIndex()) -1 (fun a -> Set.contains a facts) g
    let store = if EngineSwitches.Current = Engine.Compiled then model.Store else null
    if isNull store then interp ()
    else
        let g =
            if reorder then
                fst (reorderBodyBy (fun p n -> let r = store.Find(p, n) in if isNull r then 0 else r.Vis) goals)
            else goals
        match Plan.compileBody g None with
        | null -> interp ()
        | plan ->
            try Exec.runSubsts (Exec.prepare store.Table plan) store
            with NoIntern _ -> interp ()

/// Видимые переменные запроса (без анонимных _G*).
let private visibleVars (goals: Lit list) : Name list =
    goals
    |> List.collect (fun lit -> varsBoundByLit lit @ extraVarsOfLit lit)
    |> List.distinct
    |> List.filter (fun v -> not (v.StartsWith AnonVarPrefix))

/// Собрать ответ из подстановки: заземлённый атом первой цели
/// и привязки видимых переменных.
let private mkAnswer (goals: Lit list) (vars: Name list) (subst: Subst) : QueryAnswer =
    let atom =
        match goals with
        | Pos a :: _ -> applyToAtom subst a
        | _ -> { Predicate = "true"; Terms = [] }
    let bindings =
        vars
        |> List.choose (fun v ->
            match Map.tryFind v subst with
            | Some t -> Some (v, apply subst t)
            | None -> None) // переменная, несвязанная из-за Neg — не показываем
    { Atom = atom; Bindings = bindings }

/// Ответы на запрос по подготовленной модели (индекс общий для всех запросов).
/// Safety целей должна быть проверена вызывающей стороной (checkQuery).
let answerOnPrepared (model: PreparedFacts) (q: Query) : QueryAnswer list =
    let vars = visibleVars q.Goals
    solveGoals model true q.Goals
    |> List.map (mkAnswer q.Goals vars)
    |> List.distinctBy (fun a -> a.ToString())
    |> List.sortBy (fun a -> a.ToString())

/// Ответы на запрос по УЖЕ материализованным фактам (без пересчёта модели).
/// Safety целей должна быть проверена вызывающей стороной (checkQuery).
/// Индекс строится один раз на вызов (раньше — дважды: для reorderBody и
/// для evalBodyDelta). Для пакета запросов над одной моделью —
/// PreparedFacts + answerOnPrepared (один индекс на все запросы).
let answerOnFacts (facts: Set<Atom>) (q: Query) : QueryAnswer list =
    answerOnPrepared (PreparedFacts facts) q

/// Выполнить запрос: проверить safety целей, материализовать модель
/// и вычислить конъюнкцию целей. Небезопасный запрос (несвязанные
/// переменные под not/!=/сравнениями) отклоняется ДО вычисления —
/// иначе тихо получались бы неверные ответы (docs/query-safety-bug.md).
let queryWith (useMagic: bool) (db: Database) (q: Query) (limits: Limits) : Result<QueryAnswer list, EvalError> =
    match checkQuery q with
    | errs when not errs.IsEmpty -> Error (UnsafeQuery errs)
    | _ ->
    // Magic sets (позитивный рекурсивный фрагмент): считаем только релевантное
    // запросу; None → обычная полная материализация (fallback).
    match (if useMagic then MagicSets.rewrite db q else None) with
    | Some db' ->
        match materialize db' limits with
        | Error e -> Error e
        | Ok facts -> Ok (answerOnFacts (MagicSets.restore facts) q)
    | None ->
    match materializePreparedLazy db limits with
    | Error e -> Error e
    | Ok (_, prepared) -> Ok (answerOnPrepared prepared q)

/// Выполнить запрос (magic sets включён, при неподдержанном фрагменте — fallback).
let query (db: Database) (q: Query) (limits: Limits) : Result<QueryAnswer list, EvalError> =
    queryWith true db q limits

/// Запрос со статистикой материализации (флаг --stats). Статистика относится
/// к фактически вычисленной модели (при magic — к переписанной программе).
let queryWithStatsWith (useMagic: bool) (db: Database) (q: Query) (limits: Limits) : Result<QueryAnswer list * Stats, EvalError> =
    match checkQuery q with
    | errs when not errs.IsEmpty -> Error (UnsafeQuery errs)
    | _ ->
    match (if useMagic then MagicSets.rewrite db q else None) with
    | Some db' ->
        match materializeWithStats db' limits with
        | Error e -> Error e
        | Ok (facts, stats) -> Ok (answerOnFacts (MagicSets.restore facts) q, stats)
    | None ->
    match materializePreparedLazy db limits with
    | Error e -> Error e
    | Ok (stats, prepared) -> Ok (answerOnPrepared prepared q, stats)

let queryWithStats (db: Database) (q: Query) (limits: Limits) : Result<QueryAnswer list * Stats, EvalError> =
    queryWithStatsWith true db q limits

/// Добавить факт в базу данных.
let addFact db fact = { db with Facts = Set.add fact db.Facts }

/// Добавить правило в базу данных.
let addRule db rule = { db with Rules = rule :: db.Rules }

/// Добавить integrity constraint (тело, порог) в базу данных.
let addConstraint db (body: Lit list) (limit: int) = { db with Constraints = (body, limit) :: db.Constraints }

// ------------------------------------------------------------
// Дерево вывода (--explain)
// ------------------------------------------------------------

/// Узел дерева вывода: факт + как он был получен.
type ExplainNode =
    { Fact: Atom
      /// Выведен правилом (текст) с подставленными (заземлёнными) телами;
      /// None — базовый факт программы.
      Via: (Rule * Lit list) option
      Children: ExplainNode list }
    override this.ToString() = string this.Fact

/// Почему литерал-барьер не прошёл (первый недостижимый под-цель).
type WhyNotReason =
    /// Позитивный литерал: фактов с таким (предикат, арность) нет вовсе.
    | NoFacts of atom: Atom
    /// Позитивный литерал: факты есть, но ни один не унифицировался
    /// с атомом при текущей подстановке.
    | NoMatch of atom: Atom
    /// Отрицание: атом ПРИСУТСТВУЕТ в модели (not a — ложь).
    | NegPresent of atom: Atom
    /// Отрицание с несвязанной переменной — небезопасность (Checks.fs
    /// её предотвращают; здесь defense-in-depth, как в evalBodyFrom).
    | VarUnbound of atom: Atom
    /// Остальное (сравнения, агрегаты, арифметика): литерал ложен.
    | CondFalse of lit: Lit

    override this.ToString() =
        match this with
        | NoFacts a -> $"в базе нет фактов {a.Predicate}/{a.Terms.Length}"
        | NoMatch a -> $"ни один факт {a.Predicate}/{a.Terms.Length} не унифицируется с {a}"
        | NegPresent a -> $"отрицание ложно: {a} присутствует в модели"
        | VarUnbound a -> $"в отрицании не связана переменная: {a}"
        | CondFalse lit -> $"литерал ложен: {lit}"

/// «Why not» для одного правила-кандидата: правило, чья голова
/// унифицируется с фактом, заземлённые литералы до барьера и сам
/// барьер — первый литерал, обнуливший множество подстановок.
type WhyNot =
    { Rule: Rule
      /// Что уже сработало (заземлённые литералы до барьера).
      Reached: Lit list
      /// Барьер — заземлённый литерал, на котором вывод умер.
      Blocker: Lit
      Reason: WhyNotReason }

    override this.ToString() =
        let reached =
            if this.Reached.IsEmpty then ""
            else "; до этого истинно: " + (this.Reached |> List.map string |> String.concat ", ")
        $"{this.Rule} — стоп на {this.Blocker}: {this.Reason}{reached}"

/// Ошибка explain: факт не найден в модели.
/// WhyNot — причины («почему не выводится») по каждому правилу-кандидату;
/// пустой список — правил с такой головой нет (факт мог быть только базовым).
type ExplainError = FactNotFound of Atom * WhyNot list

/// Одна строка обоснования: правило + заземлённые литералы тела
/// (что именно было истинно при применении правила).
type private Justification = Rule * Lit list

/// Заземлить литерал подстановкой (для показа «что было истинно»).
let private groundLit (subst: Subst) (lit: Lit) : Lit =
    match lit with
    | Pos a -> Pos (applyToAtom subst a)
    | Neg a -> Neg (applyToAtom subst a)
    | Eq (t1, t2) -> Eq (apply subst t1, apply subst t2)
    | Neq (t1, t2) -> Neq (apply subst t1, apply subst t2)
    | Lt (t1, t2) -> Lt (apply subst t1, apply subst t2)
    | Gt (t1, t2) -> Gt (apply subst t1, apply subst t2)
    | Le (t1, t2) -> Le (apply subst t1, apply subst t2)
    | Ge (t1, t2) -> Ge (apply subst t1, apply subst t2)
    | Count (a, t) -> Count (applyToAtom subst a, apply subst t)
    | Sum (a, c, t) -> Sum (applyToAtom subst a, apply subst c, apply subst t)
    | Min (a, c, t) -> Min (applyToAtom subst a, apply subst c, apply subst t)
    | Max (a, c, t) -> Max (applyToAtom subst a, apply subst c, apply subst t)
    | Avg (a, c, t) -> Avg (applyToAtom subst a, apply subst c, apply subst t)
    | Arith (r, op, l, rr) -> Arith (apply subst r, op, apply subst l, apply subst rr)

/// Проверить integrity constraints на УЖЕ материализованной модели.
/// Нарушение = число решений тела > порог.
/// Возвращаются все нарушения с подробным отчётом (count, limit, свидетели).
/// Для каждого констрейнта считаются ВСЕ решения (distinct по заземлённому телу),
/// и собираются первые (limit+1) свидетелей.
let checkConstraintsOn (db: Database) (model: PreparedFacts) : ConstraintViolation list =
    db.Constraints
    |> List.choose (fun (body, limit) ->
        let allSubsts = solveGoals model false body
        // Дедупликация по заземлённому телу: разные подстановки могут
        // давать один и тот же заземлённый результат.
        let groundedBodies =
            allSubsts
            |> List.map (fun subst -> body |> List.map (groundLit subst))
            |> List.distinctBy (fun groundedBody ->
                // Сравниваем заземлённые тела как строки для deterministic дедупа
                groundedBody |> List.map string |> String.concat ", "
            )
        let count = groundedBodies.Length
        if count > limit then
            // Нарушение: берём первые (limit+1) свидетелей
            let witnesses = groundedBodies |> List.truncate (limit + 1)
            Some { Body = body; Limit = limit; Count = count; Witnesses = witnesses }
        else
            None)

/// То же по набору фактов (индекс строится здесь).
let checkConstraints (db: Database) (facts: Set<Atom>) : ConstraintViolation list =
    checkConstraintsOn db (PreparedFacts facts)

/// Найти ОДНО обоснование факта: правило, тело которого истинно
/// на фактах модели и голова которого унифицируется с фактом.
/// Возвращает правило и заземлённые (подставленные) литералы тела.
let private justify (rules: Rule list) (facts: Set<Atom>) (index: Index) (fact: Atom) : Justification option =
    rules
    |> List.tryFind (fun rule ->
        rule.Head.Predicate = fact.Predicate
        && rule.Head.Terms.Length = fact.Terms.Length
        && evalBodyDelta index (emptyIndex()) -1 (fun a -> Set.contains a facts) rule.Body
           |> List.exists (fun subst -> applyToAtom subst rule.Head = fact))
    |> Option.map (fun rule ->
        // Заземляем литералы тела подстановкой, породившей факт.
        let groundLits =
            evalBodyDelta index (emptyIndex()) -1 (fun a -> Set.contains a facts) rule.Body
            |> List.tryPick (fun subst ->
                if applyToAtom subst rule.Head = fact then
                    Some (rule.Body |> List.map (fun lit -> groundLit subst lit))
                else None)
            |> Option.defaultValue []
        (rule, groundLits))

/// Построить дерево вывода для факта (рекурсивно, с защитой от циклов).
/// Facts — материализованная модель. Uses — уже посещённые факты
/// (положительный цикл: обрезаем и помечаем как «...»).
let rec private buildTree (rules: Rule list) (facts: Set<Atom>) (index: Index) (depth: int) (uses: Atom list) (fact: Atom) : ExplainNode =
    if Set.contains fact facts |> not then
        { Fact = fact; Via = None; Children = [] }   // нет в модели — лист без обоснования
    elif depth <= 0 then
        { Fact = fact; Via = None; Children = [] }   // глубина исчерпана (защита)
    else
        match justify rules facts index fact with
        | None -> { Fact = fact; Via = None; Children = [] }   // базовый факт
        | Some (rule, body) ->
            // Заземляем литералы тела подстановкой, породившей факт.
            let groundLits =
                evalBodyDelta index (emptyIndex()) -1 (fun a -> Set.contains a facts) rule.Body
                |> List.tryPick (fun subst ->
                    if applyToAtom subst rule.Head = fact then
                        Some (body |> List.map (fun lit -> groundLit subst lit))
                    else None)
                |> Option.defaultValue []
            let posAtoms =
                groundLits
                |> List.choose (function Pos a -> Some a | _ -> None)
            let children =
                posAtoms
                |> List.filter (fun a -> not (List.contains a uses))
                |> List.map (buildTree rules facts index (depth - 1) (fact :: uses))
            { Fact = fact; Via = Some (rule, groundLits); Children = children }

/// «Why not»: почему факт НЕ выводится. Для каждого правила, чья голова
/// унифицируется с фактом, проходим тело от подстановки unify(голова, факт)
/// и ищем ПЕРВЫЙ литерал, обнуливший множество подстановок (барьер).
/// Заземляем барьер и все пройденные литералы — пользователь видит,
/// на чём именно умер вывод. Возвращает причины по всем правилам-кандидатам.
let whyNotRules (rules: Rule list) (facts: Set<Atom>) (fact: Atom) : WhyNot list =
    let index = factsByPred facts
    let isKnown a = Set.contains a facts
    rules
    |> List.choose (fun rule ->
        // Голова обязана совпадать по предикату/арности и унифицироваться.
        if rule.Head.Predicate <> fact.Predicate
           || rule.Head.Terms.Length <> fact.Terms.Length then None
        else
            // Фиксируем голову: fact известен, поэтому unify даёт Some.
            match unifyAtoms rule.Head fact Map.empty with
            | None -> None
            | Some headSubst ->
                // Прогоняем тело от подстановки головы; на каждом шаге
                // заземляем литералы ПОСЛЕДНЕЙ живой подстановки (если
                // подстановки закончились — по последней живой перед шагом).
                let mutable substs = [ headSubst ]
                let mutable reached: Lit list = []
                let mutable barrier: (Lit * WhyNotReason) option = None
                for lit in rule.Body do
                    if substs.IsEmpty |> not then
                        let next = evalBodyFrom index (emptyIndex ()) -1 isKnown substs [ lit ]
                        if next.IsEmpty then
                            // Барьер найден: литерал обнулил подстановки.
                            // Уточняем причину: почему именно он не прошёл.
                            // Барьер заземляем по последней живой подстановке —
                            // переменные, связанные до него, показываем значением.
                            let subst = List.head substs
                            let ground = groundLit subst lit
                            let reason =
                                match lit with
                                | Pos atom ->
                                    let key = atom.Predicate, atom.Terms.Length
                                    if index.TryFind key |> Option.isNone then NoFacts (applyToAtom subst atom)
                                    else NoMatch (applyToAtom subst atom)
                                | Neg atom ->
                                    let g = applyToAtom subst atom
                                    if g.Terms |> List.exists isVar then VarUnbound g
                                    elif isKnown g then NegPresent g
                                    else CondFalse ground
                                | other -> CondFalse (groundLit subst other)
                            barrier <- Some (ground, reason)
                        else
                            // Литерал сработал: заземляем по подстановке ПОСЛЕ
                            // шага — показываем конкретный факт, который
                            // породил продолжение вывода.
                            reached <- reached @ [ groundLit (List.head next) lit ]
                            substs <- next
                match barrier with
                | Some (blocker, reason) ->
                    Some { Rule = rule; Reached = reached; Blocker = blocker; Reason = reason }
                | None -> None)
    // До 10 причин: по одной на правило-кандидат (защита от раздувания вывода).
    |> List.truncate 10

/// Объяснить, как факт был выведен: дерево вывода.
/// Голова fact может содержать константы; переменные запрещены.
/// Depth — максимальная глубина дерева (защита от раздувания).
let explain (db: Database) (fact: Atom) (depth: int) (limits: Limits) : Result<ExplainNode, ExplainError> =
    match materialize db limits with
    | Error _ ->
        // Модель не вычислилась — объясняем поверх исходных фактов.
        if Set.contains fact db.Facts then Ok { Fact = fact; Via = None; Children = [] }
        else Error (FactNotFound (fact, []))
    | Ok facts ->
        if not (Set.contains fact facts) then
            // «Why not»: факт не выводится — показываем причины.
            Error (FactNotFound (fact, whyNotRules db.Rules facts fact))
        else Ok (buildTree db.Rules facts (factsByPred facts) depth [] fact)