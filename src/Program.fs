// ============================================================
// Program.fs
// ============================================================
// Точка входа в консольное приложение-интерпретатор Datalog.
//
// Режимы запуска:
//   datalog                    -- REPL (пустая база)
//   datalog <файл.dl>          -- загрузить файл и запустить REPL
//   datalog --repl [файл.dl]   -- то же самое, явно
//   datalog run/ask ...        -- однострочный CLI-режим (см. Cli.fs)
//   datalog batch ...          -- несколько программ в одном процессе (см. Cli.fs)
//   datalog mcp                -- MCP-сервер на stdio (см. Mcp.fs)
//   datalog --help             -- справка
// ============================================================

open System
open System.Diagnostics
open Datalog.Ast
open Datalog.Evaluator
open Datalog.Cli
open Datalog.Repl

/// Benchmark режим: генерирует TC-цепочку и измеряет GC-давление.
/// Использование: datalog bench <k>
let private bench (k: int) : int =
    try
        // Генерируем TC-ворклод: edge(0,1), ..., edge(k-1, k)
        let facts =
            [0 .. k-1]
            |> List.map (fun i -> { Predicate = "edge"; Terms = [Const (string i); Const (string (i+1))] })
            |> Set.ofList

        let rules = [
            { Head = { Predicate = "reach"; Terms = [Var "X"; Var "Y"] }
              Body = [Pos { Predicate = "edge"; Terms = [Var "X"; Var "Y"] }]
              Source = None }
            { Head = { Predicate = "reach"; Terms = [Var "X"; Var "Y"] }
              Body = [Pos { Predicate = "edge"; Terms = [Var "X"; Var "Z"] };
                      Pos { Predicate = "reach"; Terms = [Var "Z"; Var "Y"] }]
              Source = None }
        ]

        let db = { Facts = facts; Rules = rules; Constraints = [] }

        // Замеряем GC до
        GC.Collect(); GC.WaitForPendingFinalizers(); GC.Collect()
        let memBefore = GC.GetTotalAllocatedBytes(false)
        let gen0Before = GC.CollectionCount(0)
        let gen1Before = GC.CollectionCount(1)
        let gen2Before = GC.CollectionCount(2)

        // Запускаем вычисление
        let sw = Stopwatch.StartNew()
        let limits = { MaxFacts = 20_000_000; MaxIterations = 10_000; TimeoutMs = 300_000 }
        let result = materializeWithStats db limits
        sw.Stop()

        // Замеряем GC после
        let memAfter = GC.GetTotalAllocatedBytes(false)
        let gen0After = GC.CollectionCount(0)
        let gen1After = GC.CollectionCount(1)
        let gen2After = GC.CollectionCount(2)

        match result with
        | Error e ->
            printfn "Ошибка: %O" e
            2
        | Ok (facts, stats) ->
            let allocatedBytes = memAfter - memBefore
            printfn "=== TC Benchmark Results (k=%d) ===" k
            printfn "Facts: %d (base %d + derived %d)" stats.TotalFacts facts.Count (facts.Count - db.Facts.Count)
            printfn "Time: %d ms" stats.ElapsedMs
            printfn "Facts/sec: %f" (float stats.TotalFacts * 1000.0 / float stats.ElapsedMs)
            printfn "Allocated: %d bytes" allocatedBytes
            printfn "GC0: %d collections" (gen0After - gen0Before)
            printfn "GC1: %d collections" (gen1After - gen1Before)
            printfn "GC2: %d collections" (gen2After - gen2Before)
            0
    with ex ->
        printfn "Ошибка в bench режиме: %s" ex.Message
        2

/// Загрузить базу из файлов для REPL. При ошибке печатаем и выходим с кодом.
/// Директивы @csv резолвятся от каталога каждого файла (C1); несколько
/// файлов объединяются в одну базу, checks — по объединённой программе (C2).
let private loadForRepl (paths: string list) : Database option =
    let readOne (path: string) =
        try
            let text = IO.File.ReadAllText path
            let baseDir = IO.Path.GetDirectoryName(IO.Path.GetFullPath path)
            Some (path, Some baseDir, text)
        with ex ->
            printfn "File read error (%s): %s" path ex.Message
            None
    let rec readAll acc = function
        | [] -> Some (List.rev acc)
        | p :: rest ->
            match readOne p with
            | None -> None
            | Some f -> readAll (f :: acc) rest
    match readAll [] paths with
    | None -> None
    | Some files ->
        match Datalog.Cli.buildDatabaseMulti files with
        | Error (kind, msg) ->
            printfn "Ошибка (%s): %s" kind msg
            None
        | Ok db ->
            // + стратификация (roadmap P3, B3): REPL с файлом не должен
            // стартовать на нестратифицируемой базе.
            let stratErrs = Datalog.Checks.checkStratification db.Rules
            if not stratErrs.IsEmpty then
                stratErrs |> List.iter (printfn "Ошибка: %O")
                None
            else Some db

[<EntryPoint>]
let main argv0 =
    // --profile-rules / --profile-gc (отладка): профиль правил / GC материализации в stderr;
    // это не флаги команд, они снимаются здесь.
    let argv = argv0 |> Array.filter (fun a -> a <> "--profile-rules" && a <> "--profile-gc")
    if argv0 |> Array.contains "--profile-rules" then EngineSwitches.ProfileRules <- true
    if argv0 |> Array.contains "--profile-gc" then EngineSwitches.ProfileGc <- true
    // Определяем режим: MCP / BENCH / REPL / однострочный CLI.
    let firstArg = if argv.Length > 0 then Some argv.[0] else None
    match firstArg with
    | Some "mcp" -> Datalog.Mcp.run ()
    | Some "batch" ->
        // Потоково: секция каждой программы печатается сразу по её завершении.
        // Сводка кэша (--stats) — в stderr, чтобы не смешиваться с выводом программ.
        Datalog.Cli.runBatchStreaming argv (fun s -> Console.Out.Write s; Console.Out.Flush()) (fun s -> eprintfn "%s" s)
    | Some "bench" ->
        if argv.Length < 2 then
            printfn "Использование: datalog bench <k>"
            1
        else
            match System.Int32.TryParse argv.[1] with
            | true, k -> bench k
            | false, _ -> printfn "Ошибка: <k> должно быть целым числом"; 1
    | _ ->
        let isCliMode =
            match firstArg with
            | Some ("run" | "ask" | "explain" | "check" | "--help" | "-h") -> true
            | _ -> false
        if isCliMode then
            let code, output = Datalog.Cli.run argv
            printfn "%s" output
            code
        else
        // REPL-режим: без аргументов, с файлом или с --repl.
        let args = if argv.Length > 0 && argv.[0] = "--repl" then argv.[1..] else argv
        let exitCode =
            if args.Length = 0 then
                Datalog.Repl.run ()
                0
            else
                match loadForRepl (args |> List.ofArray) with
                | None -> 1
                | Some db ->
                    printfn "Loaded %d facts, %d rules." db.Facts.Count db.Rules.Length
                    Datalog.Repl.loop db [] |> ignore
                    0
        exitCode

