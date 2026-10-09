module Datalog.Renderer

// ============================================================
// Renderer.fs
// ============================================================
// Форматирование результатов для двух аудиторий:
//  - человек (текстовый режим, как в REPL);
//  - LLM/инструменты (JSON-режим, машиночитаемо и стабильно).
//
// JSON строится через System.Text.Json (без внешних зависимостей).
// Схема:
//   {"ok":true,"answers":[{"atom":"path(a, b)","bindings":{"X":"a"}}]}
//   {"ok":true,"facts":["edge(a, b)"]}
//   {"ok":false,"errors":[{"kind":"parse","message":"..."}]}
// Терм в JSON: Const/Str -> строка, Int -> число, Var -> {"var":"X"}.
// ============================================================

open System
open System.Globalization
open System.Text.Json
open Datalog.Ast
open Datalog.Evaluator

/// Режим вывода.
type Format =
    | Text
    | Json

// ---------------- JSON ----------------

/// Записать терм как JSON-значение.
let private writeTerm (w: Utf8JsonWriter) (t: Term) : unit =
    match t with
    | Const s -> w.WriteStringValue(s)
    | Str s -> w.WriteStringValue(s)
    | Int n -> w.WriteNumberValue(n)
    | Dec d -> w.WriteNumberValue(d)
    | Var v ->
        w.WriteStartObject()
        w.WriteString("var", v)
        w.WriteEndObject()

/// Записать список ответов на запрос.
let private writeAnswers (w: Utf8JsonWriter) (answers: QueryAnswer list) : unit =
    w.WriteStartArray("answers")
    for a in answers do
        w.WriteStartObject()
        w.WriteString("atom", string a.Atom)
        w.WriteStartObject("bindings")
        for (v, t) in a.Bindings do
            w.WritePropertyName(v)
            writeTerm w t
        w.WriteEndObject()
        w.WriteEndObject()
    w.WriteEndArray()

/// Записать статистику вычисления (--stats): объект stats в JSON-полезной нагрузке.
let private writeStats (w: Utf8JsonWriter) (stats: Stats) : unit =
    w.WriteStartObject("stats")
    w.WriteNumber("strata", stats.Strata)
    w.WriteNumber("iterations", stats.Iterations)
    w.WriteNumber("totalFacts", stats.TotalFacts)
    w.WriteNumber("derivedFacts", stats.DerivedFacts)
    w.WriteNumber("elapsedMs", stats.ElapsedMs)
    w.WriteString("factsHash", stats.FactsHash)
    w.WriteEndObject()

/// Сериализовать одну «успешную» полезную нагрузку.
/// answers — список ответов (может быть пустым).
/// stats — опциональная статистика вычисления (флаг --stats).
let answersToJson (answers: QueryAnswer list) (stats: Stats option) : string =
    let write (w: Utf8JsonWriter) =
        w.WriteStartObject()
        w.WriteBoolean("ok", true)
        writeAnswers w answers
        stats |> Option.iter (writeStats w)
        w.WriteEndObject()
    let ms = new IO.MemoryStream()
    (
        use w = new Utf8JsonWriter(ms, JsonWriterOptions(Indented = true))
        write w
    )
    ms.ToArray() |> Text.Encoding.UTF8.GetString

/// Сериализовать список фактов.
let factsToJson (facts: Atom list) (stats: Stats option) : string =
    let ms = new IO.MemoryStream()
    (
        use w = new Utf8JsonWriter(ms, JsonWriterOptions(Indented = true))
        w.WriteStartObject()
        w.WriteBoolean("ok", true)
        w.WriteStartArray("facts")
        facts |> List.iter (fun f -> w.WriteStringValue(string f))
        w.WriteEndArray()
        stats |> Option.iter (writeStats w)
        w.WriteEndObject()
    )
    ms.ToArray() |> Text.Encoding.UTF8.GetString

/// Сериализовать ошибку (parse/check/eval/usage).
let errorToJson (kind: string) (message: string) : string =
    let ms = new IO.MemoryStream()
    (
        use w = new Utf8JsonWriter(ms, JsonWriterOptions(Indented = true))
        w.WriteStartObject()
        w.WriteBoolean("ok", false)
        w.WriteStartArray("errors")
        w.WriteStartObject()
        w.WriteString("kind", kind)
        w.WriteString("message", message)
        w.WriteEndObject()
        w.WriteEndArray()
        w.WriteEndObject()
    )
    ms.ToArray() |> Text.Encoding.UTF8.GetString

// ---------------- Текст ----------------

/// Статистика в текстовом виде (--stats): одна строка после ответов.
let statsToText (stats: Stats) : string =
    $"Статистика: {stats}"

/// Ответы в текстовом виде (как в REPL).
let answersToText (answers: QueryAnswer list) (stats: Stats option) : string =
    let baseText =
        if answers.IsEmpty then "Нет."
        else
            let lines = "Ответы:" :: (answers |> List.map (sprintf "  %O"))
            String.Join(Environment.NewLine, lines)
    match stats with
    | None -> baseText
    | Some s -> baseText + Environment.NewLine + statsToText s

/// Факты в текстовом виде.
let factsToText (facts: Atom list) (stats: Stats option) : string =
    let baseText =
        if facts.IsEmpty then "Фактов нет."
        else
            let lines = "Факты:" :: (facts |> List.map (sprintf "  %O"))
            String.Join(Environment.NewLine, lines)
    match stats with
    | None -> baseText
    | Some s -> baseText + Environment.NewLine + statsToText s

// ---------------- Унифицированный API ----------------

/// Форматировать ответы на запрос. stats — опционально (--stats).
let renderAnswers (fmt: Format) (answers: QueryAnswer list) (stats: Stats option) : string =
    match fmt with
    | Text -> answersToText answers stats
    | Json -> answersToJson answers stats

/// Форматировать факты. stats — опционально (--stats).
let renderFacts (fmt: Format) (facts: Atom list) (stats: Stats option) : string =
    match fmt with
    | Text -> factsToText facts stats
    | Json -> factsToJson facts stats

/// Форматировать ошибку.
let renderError (fmt: Format) (kind: string) (message: string) : string =
    match fmt with
    | Text -> $"Ошибка ({kind}): {message}"
    | Json -> errorToJson kind message

// ---------------- Пакетные запросы (--queries-file) ----------------

/// Результат одного запроса из пакета.
type BatchQueryResult =
    { Query: string
      Answers: QueryAnswer list
      ElapsedMs: int64
      Label: string option }

/// Записать объект gate (нарушения констрейнтов) в JSON пакетного ответа.
let private writeGate (w: Utf8JsonWriter) (violations: ConstraintViolation list) : unit =
    w.WriteStartObject("gate")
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
    w.WriteBoolean("failed", not violations.IsEmpty)
    w.WriteEndObject()

/// Сериализовать пакетные запросы в JSON. gate=None — без гейта (ok:true);
/// gate=Some vs — добавить объект gate, ok:false если vs непуст.
let private queriesBatchToJson (results: BatchQueryResult list) (stats: Stats) (gate: ConstraintViolation list option) : string =
    let failed = match gate with Some vs -> not vs.IsEmpty | None -> false
    let ms = new IO.MemoryStream()
    (
        use w = new Utf8JsonWriter(ms, JsonWriterOptions(Indented = true))
        w.WriteStartObject()
        w.WriteBoolean("ok", not failed)
        w.WriteStartArray("results")
        for result in results do
            w.WriteStartObject()
            w.WriteString("query", result.Query)
            // Метка — только если Some (обратная совместимость)
            result.Label |> Option.iter (fun label -> w.WriteString("label", label))
            writeAnswers w result.Answers
            w.WriteNumber("elapsedMs", result.ElapsedMs)
            w.WriteEndObject()
        w.WriteEndArray()
        writeStats w stats
        gate |> Option.iter (writeGate w)
        w.WriteEndObject()
    )
    ms.ToArray() |> Text.Encoding.UTF8.GetString

/// Сериализовать пакетные запросы в текст.
let private queriesBatchToText (results: BatchQueryResult list) (stats: Stats) (includeStats: bool) (gate: ConstraintViolation list option) : string =
    let lines =
        results
        |> List.collect (fun result ->
            let queryLine =
                match result.Label with
                | Some label -> $"Запрос [{label}]: {result.Query}"
                | None -> $"Запрос: {result.Query}"
            let answerLines =
                if result.Answers.IsEmpty then
                    [ "  Нет." ]
                else
                    "  Ответы:" :: (result.Answers |> List.map (sprintf "    %O"))
            queryLine :: answerLines)
    let statsLines = if includeStats then [ statsToText stats ] else []
    let gateLines =
        match gate with
        | None -> []
        | Some violations when violations.IsEmpty -> [ "GATE: успех" ]
        | Some violations ->
            "GATE: провал"
            :: (violations |> List.map (fun v ->
                    let bodyStr = v.Body |> List.map string |> String.concat ", "
                    $"  нарушение: :- {bodyStr} — решений {v.Count}, порог {v.Limit}"))
    String.Join(Environment.NewLine, lines @ statsLines @ gateLines)

/// Форматировать пакет запросов и ответов. gate — опциональный вердикт гейта
/// (--gate): единый сериализатор, чтобы форма results не зависела от pass/fail.
let renderQueriesBatch (fmt: Format) (results: BatchQueryResult list) (stats: Stats) (includeStats: bool) (gate: ConstraintViolation list option) : string =
    match fmt with
    | Text -> queriesBatchToText results stats includeStats gate
    | Json -> queriesBatchToJson results stats gate  // JSON всегда включает stats

// ---------------- Explain (дерево вывода) ----------------

/// Максимальная глубина дерева объяснения по умолчанию.
[<Literal>]
let ExplainDefaultDepth = 10

/// Преобразовать литерал в строку-пометку (для RQ-5).
/// Возвращает None для Pos (они уже раскрыты как дети).
/// Возвращает Some (строка-пометка) для остальных литералов.
let private litToMarking (lit: Lit) : string option =
    match lit with
    | Pos _ -> None  // Pos уже раскрыты как дети
    | Neg a -> Some $"не {a} — подтверждено (факт отсутствует)"
    | Count (a, t) -> Some $"count({a}) = {t}"
    | Sum (a, c, t) -> Some $"sum({a}, {c}) = {t}"
    | Min (a, c, t) -> Some $"min({a}, {c}) = {t}"
    | Max (a, c, t) -> Some $"max({a}, {c}) = {t}"
    | Avg (a, c, t) -> Some $"avg({a}, {c}) = {t}"
    | Eq (t1, t2) -> Some $"{t1} = {t2} — истинно"
    | Neq (t1, t2) -> Some $"{t1} != {t2} — истинно"
    | Lt (t1, t2) -> Some $"{t1} < {t2} — истинно"
    | Gt (t1, t2) -> Some $"{t1} > {t2} — истинно"
    | Le (t1, t2) -> Some $"{t1} <= {t2} — истинно"
    | Ge (t1, t2) -> Some $"{t1} >= {t2} — истинно"
    | Arith (res, op, l, r) -> Some $"{res} = {l} {op} {r} — истинно"

/// Дерево вывода в текстовом виде (с отступами):
///   path(a, c) :- path(a, b), edge(b, c).
///     path(a, b) :- edge(a, b).
///       edge(a, b)  % факт
let rec private explainNodeToLines (indent: string) (n: Evaluator.ExplainNode) : string list =
    match n.Via with
    | None ->
        // Базовый факт или обрезанное дерево.
        [ $"{indent}{string n.Fact}  %% факт" ]
    | Some (rule, groundLits) ->
        let body = groundLits |> List.map string |> String.concat ", "
        let ruleLine = $"{indent}{n.Fact} :- {body}."
        // Добавляем строку источника если он есть
        let sourceLines =
            match rule.Source with
            | Some src -> [ $"{indent}  %% {src.File}:{src.Line}" ]
            | None -> []
        let childLines = n.Children |> List.collect (explainNodeToLines (indent + "  "))
        // Добавляем пометки для не-Pos литералов
        let markingLines =
            groundLits
            |> List.choose litToMarking
            |> List.map (fun marking -> $"{indent}  {marking}")
        ruleLine :: sourceLines @ childLines @ markingLines

/// Explain в текстовом виде.
let explainToText (node: Evaluator.ExplainNode) : string =
    String.Join(Environment.NewLine, explainNodeToLines "" node)

/// Записать негативные литералы как массив атомов.
let private writeNegations (w: Utf8JsonWriter) (negations: Atom list) : unit =
    if not negations.IsEmpty then
        w.WriteStartArray("negations")
        negations |> List.iter (fun a -> w.WriteStringValue(string a))
        w.WriteEndArray()

/// Записать агрегаты как массив объектов {kind, atom, value}.
let private writeAggregates (w: Utf8JsonWriter) (aggregates: (string * Atom * string) list) : unit =
    if not aggregates.IsEmpty then
        w.WriteStartArray("aggregates")
        for (kind, atom, value) in aggregates do
            w.WriteStartObject()
            w.WriteString("kind", kind)
            w.WriteString("atom", string atom)
            w.WriteString("value", value)
            w.WriteEndObject()
        w.WriteEndArray()

/// Извлечь негативные литералы и агрегаты из списка литералов (RQ-5).
let private extractNegAndAgg (groundLits: Lit list) : (Atom list * (string * Atom * string) list) =
    let negations = System.Collections.Generic.List<Atom>()
    let aggregates = System.Collections.Generic.List<string * Atom * string>()

    for lit in groundLits do
        match lit with
        | Neg a -> negations.Add(a)
        | Count (a, t) -> aggregates.Add(("count", a, string t))
        | Sum (a, c, t) -> aggregates.Add(("sum", a, string t))
        | Min (a, c, t) -> aggregates.Add(("min", a, string t))
        | Max (a, c, t) -> aggregates.Add(("max", a, string t))
        | Avg (a, c, t) -> aggregates.Add(("avg", a, string t))
        | _ -> ()  // остальные литералы игнорируем в JSON

    (negations |> Seq.toList, aggregates |> Seq.toList)

/// Explain в JSON-виде:
/// {"ok":true,"tree":{"fact":"path(a, c)","rule":"...","children":[...], "negations":[...], "aggregates":[...]}}
let rec private writeExplainNode (w: Utf8JsonWriter) (n: Evaluator.ExplainNode) : unit =
    w.WriteStartObject()
    w.WriteString("fact", string n.Fact)
    match n.Via with
    | None -> w.WriteNull("rule")
    | Some (rule, groundLits) ->
        w.WriteString("rule", string n.Fact + " :- " + (groundLits |> List.map string |> String.concat ", ") + ".")
        w.WriteStartArray("children")
        n.Children |> List.iter (writeExplainNode w)
        w.WriteEndArray()
        // Добавляем опциональные поля для отрицаний и агрегатов (RQ-5)
        let (negations, aggregates) = extractNegAndAgg groundLits
        writeNegations w negations
        writeAggregates w aggregates
        // Добавляем опциональное поле "source" если оно есть (RQ-10)
        match rule.Source with
        | Some src ->
            w.WriteStartObject("source")
            w.WriteString("file", src.File)
            w.WriteNumber("line", src.Line)
            w.WriteEndObject()
        | None -> ()
    w.WriteEndObject()

/// Explain в JSON-виде (полный вывод).
let explainToJson (node: Evaluator.ExplainNode) : string =
    let ms = new IO.MemoryStream()
    (
        use w = new Utf8JsonWriter(ms, JsonWriterOptions(Indented = true))
        w.WriteStartObject()
        w.WriteBoolean("ok", true)
        w.WritePropertyName("tree")
        writeExplainNode w node
        w.WriteEndObject()
    )
    ms.ToArray() |> Text.Encoding.UTF8.GetString

/// Форматировать дерево вывода.
let renderExplain (fmt: Format) (node: Evaluator.ExplainNode) : string =
    match fmt with
    | Text -> explainToText node
    | Json -> explainToJson node

// ---------------- «Why not» (почему факт не выводится) ----------------

/// «Why not» в текстовом виде: факт + причины по правилам-кандидатам.
let whyNotToText (fact: Atom) (reasons: Evaluator.WhyNot list) : string =
    let head = $"факт не найден в модели: {fact}"
    if reasons.IsEmpty then
        head
        + Environment.NewLine
        + "  правил с такой головой нет — а базовым фактом он не задан."
    else
        let lines =
            [ head; "почему не выводится:" ]
            @ (reasons |> List.map (fun w -> $"  {w}"))
        String.Join(Environment.NewLine, lines)

/// Записать причину why-not как объект {"kind":"NoMatch","detail":"..."}
/// (машиночитаемо для LLM/MCP; kind — стабильный идентификатор).
let private writeWhyNotReason (w: Utf8JsonWriter) (r: Evaluator.WhyNotReason) : unit =
    let kind, detail =
        match r with
        | Evaluator.NoFacts a -> "NoFacts", $"в базе нет фактов {a.Predicate}/{a.Terms.Length}"
        | Evaluator.NoMatch a -> "NoMatch", $"ни один факт {a.Predicate}/{a.Terms.Length} не унифицируется с {a}"
        | Evaluator.NegPresent a -> "NegPresent", $"отрицание ложно: {a} присутствует в модели"
        | Evaluator.VarUnbound a -> "VarUnbound", $"в отрицании не связана переменная: {a}"
        | Evaluator.CondFalse lit -> "CondFalse", $"литерал ложен: {lit}"
    w.WriteStartObject("reason")
    w.WriteString("kind", kind)
    w.WriteString("detail", detail)
    w.WriteEndObject()

/// «Why not» в JSON-виде: сохраняем схему ошибки (ok:false + errors[0]
/// kind=explain — обратная совместимость), дополняя массивом whyNot.
///   {"ok":false,"errors":[{"kind":"explain","message":"..."}],
///    "whyNot":[{"rule":"...","blocker":"...","reason":{"kind":"NoMatch","detail":"..."},"reached":[...]}]}
let whyNotToJson (fact: Atom) (reasons: Evaluator.WhyNot list) : string =
    let ms = new IO.MemoryStream()
    (
        use w = new Utf8JsonWriter(ms, JsonWriterOptions(Indented = true))
        w.WriteStartObject()
        w.WriteBoolean("ok", false)
        w.WriteStartArray("errors")
        w.WriteStartObject()
        w.WriteString("kind", "explain")
        w.WriteString("message", $"факт не найден в модели: {fact}")
        w.WriteEndObject()
        w.WriteEndArray()
        w.WriteStartArray("whyNot")
        for r in reasons do
            w.WriteStartObject()
            w.WriteString("rule", string r.Rule)
            w.WriteString("blocker", string r.Blocker)
            writeWhyNotReason w r.Reason
            w.WriteStartArray("reached")
            for lit in r.Reached do w.WriteStringValue(string lit)
            w.WriteEndArray()
            w.WriteEndObject()
        w.WriteEndArray()
        w.WriteEndObject()
    )
    ms.ToArray() |> Text.Encoding.UTF8.GetString

/// Форматировать «why not».
let renderWhyNot (fmt: Format) (fact: Atom) (reasons: Evaluator.WhyNot list) : string =
    match fmt with
    | Text -> whyNotToText fact reasons
    | Json -> whyNotToJson fact reasons
