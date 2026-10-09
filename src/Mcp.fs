module Datalog.Mcp

// ============================================================
// Mcp.fs
// ============================================================
// MCP-сервер (Model Context Protocol) поверх stdio.
//
// Транспорт: JSON-RPC 2.0 — каждый запрос/ответ = одна строка JSON
// в stdin/stdout. Никаких лишних символов в stdout (это ломает клиенты).
//
// Поддерживаемые методы:
//   initialize                -> capabilities + serverInfo
//   notifications/initialized -> (уведомление, ответа нет)
//   tools/list                -> список инструментов
//   tools/call                -> вызов инструмента
//   ping                      -> пустой результат
//
// Инструменты:
//   datalog_program { program }                  загрузить/заменить программу
//   datalog_query   { query, program?, include_stats? }  выполнить запрос
//   datalog_facts   { program?, include_stats? } все факты модели (+ статистика)
//   datalog_schema  { program? }                 схема: предикаты, арности, страты
//   datalog_check   { program? }                 только parse+checks (без вычисления)
//   datalog_explain { fact, program? }           дерево вывода факта;
//                                                 если факта нет — why not (причины)
//   datalog_validate { program? }                integrity constraints: нарушения модели
//
// Ответы инструментов — content type "text", внутри JSON (схема из Renderer).
// ============================================================

open System
open System.Text.Json
open System.Text.Json.Nodes
open Datalog.Ast
open Datalog.Evaluator
open Datalog.Checks
open Datalog.Renderer

/// Состояние сессии MCP: текущая база данных (если программа загружена).
type McpState =
    { Db: Database option }

/// Начальное состояние.
let initialState () = { Db = None }

// ------------------------------------------------------------
// Вспомогательные функции для JsonNode
// ------------------------------------------------------------

/// Строковое значение свойства JSON-объекта.
let private propString (o: JsonObject) (name: string) : string option =
    let mutable v: JsonNode = null
    if o.TryGetPropertyValue(name, &v) && not (isNull v) then
        match v with
        | :? JsonValue when v.GetValueKind() = JsonValueKind.String -> Some (v.GetValue<string>())
        | _ -> Some (string v)
    else None

/// Булево значение свойства JSON-объекта (для include_stats).
let private propBool (o: JsonObject) (name: string) : bool option =
    let mutable v: JsonNode = null
    if o.TryGetPropertyValue(name, &v) && not (isNull v) then
        match v with
        | :? JsonValue when v.GetValueKind() = JsonValueKind.True -> Some true
        | :? JsonValue when v.GetValueKind() = JsonValueKind.False -> Some false
        | _ -> None
    else None

/// Узел-свойство (любой JsonNode).
let private propNode (o: JsonObject) (name: string) : JsonNode option =
    let mutable v: JsonNode = null
    if o.TryGetPropertyValue(name, &v) && not (isNull v) then Some v else None

/// Подобъект-свойство.
let private propObject (o: JsonObject) (name: string) : JsonObject option =
    let mutable v: JsonNode = null
    if o.TryGetPropertyValue(name, &v) && not (isNull v) then
        match v with
        | :? JsonObject as jo -> Some jo
        | _ -> None
    else None

// ------------------------------------------------------------
// Описания инструментов
// ------------------------------------------------------------

let private toolsJson () : JsonNode =
    let stringProp (schema: JsonObject) (name: string) (desc: string) =
        schema.Add(name, JsonValue.Create(desc))
    let mkInput (props: (string * string) list) (required: string list) =
        let schema = JsonObject()
        props |> List.iter (fun (n, d) -> stringProp schema n d)
        let input = JsonObject()
        input.Add("type", JsonValue.Create("object"))
        input.Add("properties", schema)
        if not required.IsEmpty then
            let req = JsonArray()
            required |> List.iter (fun r -> req.Add(JsonValue.Create(r)))
            input.Add("required", req)
        input
    let mkTool (name: string) (desc: string) (input: JsonObject) =
        let t = JsonObject()
        t.Add("name", JsonValue.Create(name))
        t.Add("description", JsonValue.Create(desc))
        t.Add("inputSchema", input)
        t
    let tools = JsonArray()
    tools.Add(mkTool "datalog_program"
                  "Загрузить Datalog-программу (факты и правила), заменив предыдущую. Выполняет семантические проверки; при ошибке возвращает JSON с ok=false и код выхода 2."
                  (mkInput [ "program", "Datalog-программа: факты и правила, например: edge(a, b). path(X, Y) :- edge(X, Y)." ]
                           [ "program" ]))
    tools.Add(mkTool "datalog_query"
                  "Выполнить запрос к загруженной программе (или к программе из аргумента program). Цели запроса проходят семантическую safety-проверку (как программа): несвязанные переменные под not/!=/сравнениями → ошибка kind=check. Возвращает ответы с привязками переменных. Префикс ?- и точку можно опустить. include_stats=true добавляет в ответ объект stats (страты/итерации/факты/время вычисления модели)."
                  (mkInput [ "query", "Текст запроса, например: path(a, X)"
                             "queryFile", "Необязательно: путь к файлу с текстом запроса (UTF-8, BOM ок)"
                             "program", "Необязательно: Datalog-программа (заменяет загруженную ранее)"
                             "include_stats", "Необязательно, bool (по умолчанию false): добавить объект stats — страты, итерации, факты всего/выведено, время, мс" ]
                           []))
    tools.Add(mkTool "datalog_facts"
                  "Вычислить наименьшую модель и вернуть все факты (исходные + выведенные). include_stats=true добавляет объект stats (страты/итерации/факты/время)."
                  (mkInput [ "program", "Необязательно: Datalog-программа (заменяет загруженную ранее)"
                             "include_stats", "Необязательно, bool (по умолчанию false): добавить объект stats — страты, итерации, факты всего/выведено, время, мс" ]
                           []))
    tools.Add(mkTool "datalog_schema"
                  "Вернуть схему программы: список предикатов с арностями, числом исходных фактов и правил, использованием в телах и номером страта. Интроспект для построения корректных запросов; модель не вычисляет."
                  (mkInput [ "program", "Необязательно: Datalog-программа (заменяет загруженную ранее)" ]
                           []))
    tools.Add(mkTool "datalog_check"
                  "Только проверить программу (разбор + семантические проверки), БЕЗ вычисления модели. Для петли «сгенерил → проверил → починил»: быстро и дёшево. Возвращает ok:true с числом фактов/правил или ok:false с kind=parse/check и сообщениями."
                  (mkInput [ "program", "Необязательно: Datalog-программа (заменяет загруженную ранее)" ]
                           []))
    tools.Add(mkTool "datalog_explain"
                  "Дерево вывода факта: какое правило применилось и на каких заземлённых литералах (рекурсивно до базовых фактов). Если факта в модели нет — «why not»: по каждому правилу-кандидату первый недостижимый под-цель (барьер) и причина (нет фактов / не унифицируется / отрицание ложно). Факт должен быть заземлённым (без переменных); точку можно опустить."
                  (mkInput [ "fact", "Факт для объяснения, например: path(a, c)."
                             "factFile", "Необязательно: путь к файлу с текстом факта (UTF-8, BOM ок)"
                             "program", "Необязательно: Datalog-программа (заменяет загруженную ранее)" ]
                           []))
    tools.Add(mkTool "datalog_validate"
                  "Проверить integrity constraints программы (конструкции «:- тело.» — «этого быть не должно»): вычислить модель и найти нарушения. Каждый констрейнт с истинным телом — нарушение; возвращается свидетель (заземлённые литералы, при которых тело истинно). Для валидации данных LLM: сгенерил → проверил → починил."
                  (mkInput [ "program", "Необязательно: Datalog-программа (заменяет загруженную ранее)" ]
                           []))
    tools :> JsonNode

// ------------------------------------------------------------
// Выполнение инструментов
// ------------------------------------------------------------

/// Результат инструмента: (JSON-текст для content, признак ошибки).
type private ToolResult = { Text: string; IsError: bool }

/// Загрузить программу (parse + checks). Общая для всех инструментов.
let private loadDb (source: string) : Result<Database, ToolResult> =
    match Cli.buildDatabase source with
    | Ok db -> Ok db
    | Error (kind, msg) -> Error { Text = renderError Json kind msg; IsError = true }

/// Получить db: из аргумента program (с заменой состояния) или из состояния.
let private resolveDb (state: McpState) (args: JsonObject option) : McpState * Result<Database, ToolResult> =
    match args |> Option.bind (fun a -> propString a "program") with
    | Some source ->
        match loadDb source with
        | Error r -> state, Error r
        | Ok db -> { Db = Some db }, Ok db
    | None ->
        match state.Db with
        | Some db -> state, Ok db
        | None ->
            state, Error { Text = renderError Json "usage" "программа не загружена: вызовите datalog_program или передайте аргумент program"; IsError = true }

/// Выполнить один инструмент. Возвращает новое состояние и результат.
let private callTool (state: McpState) (name: string) (args: JsonObject option) : McpState * ToolResult =
    match name with
    | "datalog_program" ->
        match args |> Option.bind (fun a -> propString a "program") with
        | None -> state, { Text = "отсутствует обязательный аргумент program"; IsError = true }
        | Some source ->
            match loadDb source with
            | Error r -> state, r
            | Ok db ->
                let res = JsonObject()
                res.Add("ok", JsonValue.Create(true))
                res.Add("facts", JsonValue.Create(db.Facts.Count))
                res.Add("rules", JsonValue.Create(db.Rules.Length))
                { Db = Some db }, { Text = res.ToJsonString(); IsError = false }
    | "datalog_query" ->
        let state2, dbResult = resolveDb state args
        match dbResult with
        | Error r -> state2, r
        | Ok db ->
            // Получить текст запроса: либо inline query, либо из queryFile
            let qText =
                match args with
                | None -> None
                | Some a ->
                    let inline_ = propString a "query"
                    let fromFile = propString a "queryFile"
                    match inline_, fromFile with
                    | Some q, None -> Some (Ok q)
                    | None, Some path -> Some (Cli.readTextFileArg "queryFile" path)
                    | Some _, Some _ -> Some (Error "укажите либо query, либо queryFile (не оба)")
                    | None, None -> None
            match qText with
            | None -> state2, { Text = renderError Json "usage" "отсутствует обязательный аргумент query или queryFile"; IsError = true }
            | Some (Error msg) -> state2, { Text = renderError Json "usage" msg; IsError = true }
            | Some (Ok text) ->
                match Cli.parseQueryText text with
                | Error msg -> state2, { Text = renderError Json "parse" msg; IsError = true }
                | Ok q ->
                    // Safety целей запроса — как для программы (docs/query-safety-bug.md):
                    // небезопасный not/!=/сравнение → isError с kind=check,
                    // а не ok:true с мусорным ответом для LLM.
                    let qErrs = checkQuery q
                    if not qErrs.IsEmpty then
                        state2, { Text = renderError Json "check" (qErrs |> List.map string |> String.concat "; "); IsError = true }
                    else
                        let wantStats = args |> Option.bind (fun a -> propBool a "include_stats") |> Option.defaultValue false
                        match queryWithStats db q Limits.Default with
                        | Error e -> state2, { Text = renderError Json "eval" (string e); IsError = true }
                        | Ok (answers, stats) ->
                            state2, { Text = answersToJson answers (if wantStats then Some stats else None); IsError = false }
    | "datalog_facts" ->
        let state2, dbResult = resolveDb state args
        match dbResult with
        | Error r -> state2, r
        | Ok db ->
            let wantStats = args |> Option.bind (fun a -> propBool a "include_stats") |> Option.defaultValue false
            match materializeWithStats db Limits.Default with
            | Error e -> state2, { Text = renderError Json "eval" (string e); IsError = true }
            | Ok (facts, stats) ->
                state2, { Text = factsToJson (facts |> Seq.toList) (if wantStats then Some stats else None); IsError = false }
    | "datalog_schema" ->
        // Интроспект программы: какие предикаты есть, откуда и в каком страте.
        // Модель НЕ вычисляем — это дёшево и достаточно для построения запросов.
        let state2, dbResult = resolveDb state args
        match dbResult with
        | Error r -> state2, r
        | Ok db ->
            // Арность литерала тела любого вида.
            let litKey (lit: Lit) : (Name * int) option =
                match lit with
                | Pos a | Neg a -> Some (a.Predicate, a.Terms.Length)
                | Count (a, _) -> Some (a.Predicate, a.Terms.Length)
                | Sum (a, _, _) | Min (a, _, _) | Max (a, _, _) | Avg (a, _, _) -> Some (a.Predicate, a.Terms.Length)
                | _ -> None
            let factCounts =
                db.Facts
                |> Seq.countBy (fun a -> a.Predicate, a.Terms.Length)
                |> Map.ofSeq
            let headCounts =
                db.Rules
                |> List.countBy (fun r -> r.Head.Predicate, r.Head.Terms.Length)
                |> Map.ofList
            let bodyKeys =
                db.Rules
                |> List.collect (fun r -> r.Body |> List.choose litKey)
                |> Set.ofList
            // Страты: loadDb уже гарантировал стратифицируемость (checkProgram),
            // но на всякий случай не падаем — берём пустую карту.
            let strata = computeStrata db.Rules |> Option.defaultValue Map.empty
            let allKeys =
                [ for KeyValue(k, _) in factCounts -> k
                  for KeyValue(k, _) in headCounts -> k
                  yield! Set.toList bodyKeys ]
                |> Set.ofList
            // Set итерируется в порядке возрастания: (предикат, арность) —
            // стабильный порядок полей в ответе (важно для LLM и тестов).
            let preds = JsonArray()
            for (pred, arity) in allKeys do
                let o = JsonObject()
                o.Add("predicate", JsonValue.Create(pred))
                o.Add("arity", JsonValue.Create(arity))
                o.Add("facts", JsonValue.Create(factCounts.TryFind (pred, arity) |> Option.defaultValue 0))
                o.Add("rules", JsonValue.Create(headCounts.TryFind (pred, arity) |> Option.defaultValue 0))
                o.Add("usedInBodies", JsonValue.Create(bodyKeys.Contains (pred, arity)))
                o.Add("stratum", JsonValue.Create(strata.TryFind pred |> Option.defaultValue 0))
                preds.Add o
            let res = JsonObject()
            res.Add("ok", JsonValue.Create(true))
            res.Add("facts", JsonValue.Create(db.Facts.Count))
            res.Add("rules", JsonValue.Create(db.Rules.Length))
            res.Add("predicates", preds)
            state2, { Text = res.ToJsonString(); IsError = false }
    | "datalog_check" ->
        // Только parse + семантические проверки, БЕЗ вычисления модели:
        // дёшево и достаточно для петли «сгенерил → проверил → починил».
        let state2, dbResult = resolveDb state args
        match dbResult with
        | Error r -> state2, r
        | Ok db ->
            let res = JsonObject()
            res.Add("ok", JsonValue.Create(true))
            res.Add("facts", JsonValue.Create(db.Facts.Count))
            res.Add("rules", JsonValue.Create(db.Rules.Length))
            state2, { Text = res.ToJsonString(); IsError = false }
    | "datalog_explain" ->
        // Дерево вывода факта (Evaluator.explain + Renderer.explainToJson).
        let state2, dbResult = resolveDb state args
        match dbResult with
        | Error r -> state2, r
        | Ok db ->
            // Получить текст факта: либо inline fact, либо из factFile
            let fText =
                match args with
                | None -> None
                | Some a ->
                    let inline_ = propString a "fact"
                    let fromFile = propString a "factFile"
                    match inline_, fromFile with
                    | Some f, None -> Some (Ok f)
                    | None, Some path -> Some (Cli.readTextFileArg "factFile" path)
                    | Some _, Some _ -> Some (Error "укажите либо fact, либо factFile (не оба)")
                    | None, None -> None
            match fText with
            | None -> state2, { Text = renderError Json "usage" "отсутствует обязательный аргумент fact или factFile"; IsError = true }
            | Some (Error msg) -> state2, { Text = renderError Json "usage" msg; IsError = true }
            | Some (Ok text) ->
                match Cli.parseFactText text with
                | Error msg -> state2, { Text = renderError Json "parse" msg; IsError = true }
                | Ok atom ->
                    match explain db atom Renderer.ExplainDefaultDepth Limits.Default with
                    | Error (FactNotFound (f, whyNot)) ->
                        state2, { Text = Renderer.renderWhyNot Json f whyNot; IsError = true }
                    | Ok tree -> state2, { Text = Renderer.explainToJson tree; IsError = false }
    | "datalog_validate" ->
        // Integrity constraints: вычислить модель и найти нарушения
        // (число решений > порог). ok:false + violations с count/limit/witnesses
        // — или ok:true, если всё соблюдено.
        let state2, dbResult = resolveDb state args
        match dbResult with
        | Error r -> state2, r
        | Ok db ->
            match materialize db Limits.Default with
            | Error e -> state2, { Text = renderError Json "eval" (string e); IsError = true }
            | Ok facts ->
                let violations = checkConstraints db facts
                let res = JsonObject()
                res.Add("ok", JsonValue.Create(violations.IsEmpty))
                let arr = JsonArray()
                for v in violations do
                    let o = JsonObject()
                    o.Add("constraint", JsonValue.Create(":- " + (v.Body |> List.map string |> String.concat ", ") + "."))
                    o.Add("count", JsonValue.Create(v.Count))
                    o.Add("limit", JsonValue.Create(v.Limit))
                    let witnesses = JsonArray()
                    for witness in v.Witnesses do
                        witnesses.Add(JsonValue.Create(witness |> List.map string |> String.concat ", "))
                    o.Add("witnesses", witnesses)
                    arr.Add(o :> JsonNode)
                res.Add("violations", arr)
                state2, { Text = res.ToJsonString(); IsError = not violations.IsEmpty }
    | other ->
        state, { Text = $"неизвестный инструмент: {other}"; IsError = true }

// ------------------------------------------------------------
// JSON-RPC
// ------------------------------------------------------------

/// Построить JSON-RPC ответ с result.
let private rpcResult (id: JsonNode) (result: JsonNode) : JsonNode =
    let o = JsonObject()
    o.Add("jsonrpc", JsonValue.Create("2.0"))
    o.Add("id", id.DeepClone())
    o.Add("result", result)
    o

/// Построить JSON-RPC ответ с error.
let private rpcError (id: JsonNode) (code: int) (message: string) : JsonNode =
    let o = JsonObject()
    o.Add("jsonrpc", JsonValue.Create("2.0"))
    o.Add("id", id.DeepClone())
    let err = JsonObject()
    err.Add("code", JsonValue.Create(code))
    err.Add("message", JsonValue.Create(message))
    o.Add("error", err)
    o

/// Обработать одно входящее сообщение (строку JSON).
/// Возвращает новое состояние и, возможно, ответ (None для уведомлений,
/// ответов клиента и не-JSON мусора — сессию не ломаем).
let handleMessage (state: McpState) (line: string) : McpState * JsonNode option =
    let trimmed = line.Trim()
    if trimmed = "" then state, None
    else
        try
            match JsonNode.Parse(trimmed) with
            | :? JsonObject as msg ->
                let idOpt = propNode msg "id"
                let methodOpt = propString msg "method"
                match methodOpt, idOpt with
                | None, _ | Some _, None ->
                    // Нет метода (ответ клиента/мусор) или уведомление — не отвечаем.
                    state, None
                | Some method, Some id ->
                    match method with
                    | "initialize" ->
                        let toolsCap = JsonObject()
                        let caps = JsonObject()
                        caps.Add("tools", toolsCap)
                        let si = JsonObject()
                        si.Add("name", JsonValue.Create("datalog"))
                        si.Add("version", JsonValue.Create("1.0.0"))
                        let result = JsonObject()
                        result.Add("protocolVersion", JsonValue.Create("2024-11-05"))
                        result.Add("capabilities", caps)
                        result.Add("serverInfo", si)
                        state, Some (rpcResult id result)
                    | "ping" ->
                        let empty = JsonObject() :> JsonNode
                        state, Some (rpcResult id empty)
                    | "tools/list" ->
                        let result = JsonObject()
                        result.Add("tools", toolsJson ())
                        state, Some (rpcResult id result)
                    | "tools/call" ->
                        let params_ = propObject msg "params"
                        let name = params_ |> Option.bind (fun p -> propString p "name") |> Option.defaultValue ""
                        let args = params_ |> Option.bind (fun p -> propObject p "arguments")
                        let state2, tr = callTool state name args
                        let item = JsonObject()
                        item.Add("type", JsonValue.Create("text"))
                        item.Add("text", JsonValue.Create(tr.Text))
                        let content = JsonArray()
                        content.Add(item)
                        let result = JsonObject()
                        result.Add("content", content)
                        result.Add("isError", JsonValue.Create(tr.IsError))
                        state2, Some (rpcResult id result)
                    | other ->
                        state, Some (rpcError id -32601 $"метод не поддерживается: {other}")
            | _ -> state, None
        with _ ->
            // Не-JSON или битый JSON — игнорируем.
            state, None

/// Обработать строку и вернуть (состояние, ответ как строка option).
/// Удобно для тестов и для main-цикла.
let handleMessageText (state: McpState) (line: string) : McpState * string option =
    let state2, resp = handleMessage state line
    state2, resp |> Option.map (fun n -> n.ToJsonString())

/// Главный цикл MCP-сервера: читает stdin построчно, пишет ответы в stdout.
let run () : int =
    let mutable state = initialState ()
    try
        let mutable stop = false
        while not stop do
            let line = Console.ReadLine()
            if isNull line then stop <- true   // stdin закрыт — выходим
            else
                let state2, resp = handleMessage state line
                state <- state2
                match resp with
                | None -> ()
                | Some r ->
                    // Ровно одна строка JSON на сообщение, с \n и flush.
                    Console.Out.Write(r.ToJsonString())
                    Console.Out.Write('\n')
                    Console.Out.Flush()
        0
    with _ -> 1

