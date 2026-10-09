module Datalog.Repl

// ============================================================
// Repl.fs
// ============================================================
// Этот модуль реализует интерактивную оболочку (REPL)
// для интерпретатора Datalog.
//
// Пользователь может:
// - вводить факты и правила, которые добавляются в базу данных;
// - выполнять запросы и видеть ответы;
// - загружать программы из файлов;
// - управлять состоянием базы данных командами;
// - объяснять вывод фактов (:explain) и видеть страты (:strata);
// - вводить предложения в несколько строк — до строки с точкой.
// ============================================================

open System
open Datalog.Ast
open Datalog.Parser
open Datalog.Evaluator
open Datalog.Checks
open Datalog.Cli          // parseFactText (для :explain)
open Datalog.Renderer     // explainToText, whyNotToText, ExplainDefaultDepth

/// Вывести справку по командам REPL.
let private printHelp () =
    printfn "Интерпретатор Datalog на F#"
    printfn "Команды:"
    printfn "  <факт>.              добавить факт, например edge(a, b)."
    printfn "  <правило>.           добавить правило, например path(X,Y) :- edge(X,Y)."
    printfn "  ?- <запрос>.         выполнить запрос"
    printfn "  :facts               список фактов"
    printfn "  :rules               список правил"
    printfn "  :strata              стратификация: предикаты по стратам"
    printfn "  :explain <факт>      дерево вывода факта (или почему он не выводится)"
    printfn "  :check               семантические проверки текущей базы"
    printfn "  :history             история введённых предложений"
    printfn "  :clear               очистить базу данных"
    printfn "  :load <файлы...>     загрузить программы из файлов (можно несколько)"
    printfn "  :help                эта справка"
    printfn "  :quit                выход"
    printfn "Предложения можно вводить в несколько строк — до строки, заканчивающейся точкой."

/// Загрузить программу из файла и добавить её к текущей базе данных.
/// Перед добавлением выполняются семантические проверки (Checks.fs).
/// Директивы @csv резолвятся от каталога загружаемого файла (C1).
let private loadFile (path: string) (db: Database) : Result<Database, string> =
    try
        let text = IO.File.ReadAllText path
        let baseDir = IO.Path.GetDirectoryName(IO.Path.GetFullPath path)
        match parseProgram text with
        | Error errs -> Error (errs |> List.map string |> String.concat "; ")
        | Ok stmts ->
            // fold с Result: ошибка @csv останавливает загрузку файла целиком.
            let step state stmt =
                match state with
                | Error _ -> state
                | Ok db ->
                    match stmt with
                    | Fact a -> Ok (addFact db a)
                    | RuleStmt r -> Ok (addRule db r)
                    | Constraint (body, limit) -> Ok (addConstraint db body limit)
                    | CsvImport (pred, csvPath, hasHeader) ->
                        Cli.csvImportInto (Some baseDir) pred csvPath hasHeader db
                    | _ -> Ok db
            match stmts |> List.fold step (Ok db) with
            | Error e -> Error e
            | Ok db2 ->
                let errs = checkProgramWithConstraints (db2.Rules) (db2.Facts |> Seq.toList) db2.Constraints
                // + стратификация (roadmap P3, B3): нестратифицируемая база не
                // должна собираться даже по частям — сразу отвергаем предложение.
                let stratErrs = checkStratification db2.Rules
                if errs.IsEmpty && stratErrs.IsEmpty then Ok db2
                else Error ((errs @ stratErrs) |> List.map string |> String.concat "; ")
    with ex -> Error ex.Message

/// Выполнить семантические проверки (программа + цели запроса) и запрос;
/// вывести результат.
let private runQuery (db: Database) (q: Query) : unit =
    let errs = checkProgramWithConstraints db.Rules (db.Facts |> Seq.toList) db.Constraints
    if not errs.IsEmpty then
        printfn "Семантические ошибки:"
        errs |> List.iter (printfn "  %O")
    else
        // Safety целей запроса — как для тела правила (docs/query-safety-bug.md).
        let qErrs = checkQuery q
        if not qErrs.IsEmpty then
            printfn "Небезопасный запрос:"
            qErrs |> List.iter (printfn "  %O")
        else
            match query db q Limits.Default with
            | Error e -> printfn "Ошибка вычисления: %O" e
            | Ok answers ->
                if answers.IsEmpty then printfn "Нет."
                else
                    printfn "Ответы:"
                    answers |> List.iter (printfn "  %O")

/// Показать стратификацию программы: предикаты по стратам
/// (Checks.computeStrata — тот же алгоритм, что в материализации).
let private printStrata (db: Database) : unit =
    match computeStrata db.Rules with
    | None ->
        printfn "Программа нестратифицируема (цикл через отрицание)."
    | Some strata ->
        printfn "Страты:"
        strata
        |> Map.toList
        |> List.map (fun (pred, s) -> s, pred)
        |> List.groupBy fst
        |> List.sortBy fst
        |> List.iter (fun (s, preds) ->
            let names = preds |> List.map snd |> List.distinct |> List.sort
            printfn "  страт %d: %s" s (String.concat ", " names))

/// Семантические проверки текущей базы (:check) — без вычисления модели.
let private checkNow (db: Database) : unit =
    // Safety + стратификация — симметрично CLI check (roadmap P3, B3):
    // нестратифицируемость ловится статически, до вычисления.
    let errs =
        checkProgramWithConstraints db.Rules (db.Facts |> Seq.toList) db.Constraints
        @ checkStratification db.Rules
    if errs.IsEmpty then
        printfn "OK: %d фактов, %d правил, %d констрейнтов."
            db.Facts.Count db.Rules.Length db.Constraints.Length
    else
        printfn "Семантические ошибки:"
        errs |> List.iter (printfn "  %O")

/// Объяснить факт (:explain): дерево вывода или «why not» —
/// почему факт не выводится (первый недостижимый под-цель).
let private explainFact (db: Database) (text: string) : unit =
    match parseFactText text with
    | Error msg -> printfn "%s" msg
    | Ok atom ->
        match explain db atom ExplainDefaultDepth Limits.Default with
        | Ok tree -> printfn "%s" (explainToText tree)
        | Error (FactNotFound (f, whyNot)) -> printfn "%s" (whyNotToText f whyNot)

/// Прочитать ввод: команду (начинается с ":") — сразу; предложение Datalog —
/// с накоплением строк до завершающей точки (многострочный ввод).
/// None — конец потока (Ctrl+D).
let private readInput () : string option =
    // Убираем BOM, если он попал в stdin (порядковое сравнение!).
    let clean (s: string) =
        if not (isNull s) && s.Length > 0 && s.[0] = '\uFEFF' then s.Substring(1) else s
    printf "> "
    let first = clean (Console.ReadLine())
    if isNull first then None
    else
        let t = first.Trim()
        if t = "" then Some ""
        elif t.StartsWith(":") then Some t
        else
            // Многострочный ввод: ..> до строки, заканчивающейся точкой.
            let rec go (acc: string list) =
                printf "..> "
                let line = clean (Console.ReadLine())
                if isNull line then Some (String.concat "\n" (List.rev acc))
                else
                    let acc2 = line.Trim() :: acc
                    if line.Trim().EndsWith(".") then Some (String.concat "\n" (List.rev acc2))
                    else go acc2
            if t.EndsWith(".") then Some t else go [ t ]

/// Главный цикл REPL. History — введённые предложения (для :history).
let rec loop (db: Database) (history: string list) =
    match readInput () with
    | None ->
        // Пользователь нажал Ctrl+D или закрыл поток ввода.
        printfn ""
        0
    | Some "" ->
        // Пустая строка — игнорируем.
        loop db history
    | Some input ->
        let trimmed = input.Trim()
        match trimmed with
        | ":quit" | ":q" ->
            // Команда выхода.
            0
        | ":help" | ":h" ->
            printHelp ()
            loop db history
        | ":facts" ->
            // Показать все известные факты.
            printfn "Факты:"
            db.Facts |> Set.iter (printfn "  %O")
            loop db history
        | ":rules" ->
            // Показать все загруженные правила.
            printfn "Правила:"
            db.Rules |> List.iter (printfn "  %O")
            loop db history
        | ":strata" ->
            // Стратификация программы.
            printStrata db
            loop db history
        | ":check" ->
            // Семантические проверки текущей базы.
            checkNow db
            loop db history
        | ":history" ->
            // История введённых предложений (команды не считаются).
            if history.IsEmpty then printfn "История пуста."
            else
                printfn "История:"
                history
                |> List.rev
                |> List.iteri (fun i s -> printfn "  %d. %s" (i + 1) (s.Replace("\n", " ")))
            loop db history
        | s when s.StartsWith(":explain ") ->
            // Дерево вывода факта или «why not».
            explainFact db (s.Substring(9).Trim())
            loop db history
        | s when s.StartsWith(":load ") ->
            // Загрузить один или несколько файлов .dl (C2: пробелы разделяют).
            let paths = s.Substring(6).Trim().Split(' ') |> Array.filter (fun p -> p <> "") |> List.ofArray
            // fold с Result: ошибка в любом файле останавливает загрузку пачки,
            // база не меняется (атомарность :load).
            let step db path =
                match loadFile path db with
                | Ok db2 -> Ok db2
                | Error e -> Error $"файл {path}: {e}"
            match paths |> List.fold (fun st p -> match st with Error _ -> st | Ok db -> step db p) (Ok db) with
            | Ok db2 ->
                printfn "Загружено %d фактов, %d правил." db2.Facts.Count db2.Rules.Length
                loop db2 history
            | Error e ->
                printfn "Ошибка загрузки: %s" e
                loop db history
        | ":clear" ->
            // Очистить базу данных и продолжить работу.
            loop Database.Empty history
        | _ ->
            // Пытаемся разобрать ввод как предложение Datalog.
            match parseStatement trimmed with
            | Ok stmt ->
                let history2 = trimmed :: history
                match stmt with
                | Fact a ->
                    printfn "Добавлен факт %O." a
                    loop (addFact db a) history2
                | RuleStmt r ->
                    let db2 = addRule db r
                    let errs = checkProgram [r] []
                    if not errs.IsEmpty then
                        errs |> List.iter (printfn "Предупреждение: %O")
                    // Стратификация — на ВСЕЙ базе (B3): цикл через not делает
                    // её невычислимой целиком, поэтому правило отклоняем,
                    // а не предупреждаем — база не должна собираться в плохое
                    // состояние по частям.
                    let stratErrs = checkStratification db2.Rules
                    if not stratErrs.IsEmpty then
                        stratErrs |> List.iter (printfn "Отклонено: %O")
                        loop db history
                    else
                        printfn "Добавлено правило %O." r
                        loop db2 history2
                | Constraint (body, limit) ->
                    // Integrity constraint: :- тело (limit=0) или constraint atom <= limit.
                    // Safety — как у правила.
                    let errs = checkProgramWithConstraints [] [] [(body, limit)]
                    if not errs.IsEmpty then
                        errs |> List.iter (printfn "Предупреждение: %O")
                    else
                        // Проверка на ТЕКУЩЕЙ базе: нарушение видно сразу.
                        match materialize db Limits.Default with
                        | Ok facts ->
                            let violations = checkConstraints { db with Constraints = [(body, limit)] } facts
                            violations |> List.iter (printfn "НАРУШЕНИЕ: %O")
                        | Error _ -> ()
                    let limitStr = if limit = 0 then "" else $" <= {limit}"
                    printfn "Добавлен констрейнт :- %s.{limitStr}" (body |> List.map string |> String.concat ", ")
                    loop (addConstraint db body limit) history2
                | CsvImport (pred, csvPath, hasHeader) ->
                    // Прямой ввод директивы в REPL: путь резолвится от cwd
                    // (нет файла программы, от которого считать каталог).
                    match Cli.csvImportInto None pred csvPath hasHeader db with
                    | Ok db2 ->
                        printfn "Импортировано фактов %d предиката %s." db2.Facts.Count pred
                        loop db2 history2
                    | Error e ->
                        printfn "Ошибка импорта: %s" e
                        loop db history
                | QueryStmt q ->
                    runQuery db q
                    loop db history2
                | Empty ->
                    loop db history2
            | Error errs ->
                printfn "Ошибка разбора: %s" (errs |> List.map string |> String.concat "; ")
                loop db history

/// Запустить REPL с пустой базой данных.
let run () =
    printHelp ()
    loop Database.Empty [] |> ignore
