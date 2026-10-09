module Datalog.Checks

// ============================================================
// Checks.fs
// ============================================================
// Семантические проверки программы ДО вычисления.
// Это «страж качества» для программ, сгенерированных LLM:
//
// 1. Факты не должны содержать переменных (это не Prolog).
// 2. Голова правила не должна содержать анонимные переменные `_`
//    (каждое вхождение `_` уникально — какой смысл в ответе?).
// 3. Range restriction (safety): каждая переменная головы правила
//    должна встречаться в ПОЛОЖИТЕЛЬНОЙ части тела. Иначе правило
//    породит «мусор» из декартова произведения всех констант.
// 4. Небезопасное отрицание: переменные под not должны быть
//    уже связаны положительными литералами слева от него.
// 5. Стратификация: не должно быть циклов через отрицание.
//    Иначе семантика не определена (парадокс Рассела).
//
// Все проверки возвращают локализованные ошибки с указанием правила.
// ============================================================

open System
open Datalog.Ast

/// Описание одной найденной проблемы.
type CheckError =
    { Rule: string      // Текст правила/факта, к которому относится ошибка.
      Problem: string } // Человекочитаемое описание проблемы.
    override this.ToString() = sprintf "%s: %s" this.Rule this.Problem

/// Проверить, что терм не содержит переменных (ground term).
let isGround (t: Term) : bool =
    match t with Var _ -> false | _ -> true

/// Собрать все переменные терма.
let private termVars (t: Term) : Name list =
    match t with Var v -> [v] | _ -> []

/// Собрать все переменные атома (в порядке появления, с дублями).
let private atomVars (a: Atom) : Name list =
    a.Terms |> List.collect termVars

/// Проверка одного факта: переменных быть не должно.
/// В Datalog факт обязан быть полностью заземлённым.
let private checkFact (a: Atom) : CheckError list =
    let vars = a.Terms |> List.choose (fun t -> match t with Var v -> Some v | _ -> None)
    if vars.IsEmpty then []
    else
        let names = String.Join(", ", vars)
        [ { Rule = string a + "."
            Problem = $"факт содержит переменные ({names}) — в фактах допустимы только константы" } ]

/// Проверка безопасности ТЕЛА (литералов) слева направо.
/// Общая для тел правил и целей запросов: not/сравнения/агрегаты не могут
/// «вводить» новые переменные — они только фильтруют уже связанные.
/// ctx — текст конструкции (правило или «?- ...») для сообщений об ошибках.
let checkBody (ctx: string) (body: Lit list) : CheckError list =
    let errors = ResizeArray<CheckError>()
    let mutable bound = Set.empty<Name>
    for lit in body do
        match lit with
        | Pos a -> bound <- Set.union bound (Set.ofList (atomVars a))
        | Neg a ->
            // Все переменные под not должны быть связаны ДО него.
            // ВАЖНО: разность именно vars \ bound (не наоборот!) — пайп
            // Set.difference принимает уменьшаемое ПЕРВЫМ аргументом.
            let unboundNeg =
                Set.difference (Set.ofList (atomVars a)) bound
            if not unboundNeg.IsEmpty then
                let names = String.Join(", ", unboundNeg)
                errors.Add
                    { Rule = ctx
                      Problem = $"небезопасное отрицание: not {a} использует переменные ({names}), не связанные предыдущими положительными литералами" }
        | Eq (t1, t2) ->
            // X = Константа связывает X. X = Y разрешаем, только если
            // хотя бы одна сторона уже связана (иначе значение не определено).
            let unboundSide v = not (Set.contains v bound)
            match t1, t2 with
            | Var v1, Var v2 when v1 = v2 -> ()
            | Var v, t when unboundSide v && not (isGround t) ->
                errors.Add { Rule = ctx; Problem = $"небезопасное сравнение {lit}: обе стороны содержат несвязанные переменные" }
            | t, Var v when unboundSide v && not (isGround t) ->
                errors.Add { Rule = ctx; Problem = $"небезопасное сравнение {lit}: обе стороны содержат несвязанные переменные" }
            | _ -> ()
            // После успешного Eq переменная считается связанной.
            match t1, t2 with
            | Var v, t when isGround t -> bound <- Set.add v bound
            | t, Var v when isGround t -> bound <- Set.add v bound
            | _ -> ()
        | Neq (t1, t2) ->
            // Для != обе стороны должны быть уже определены.
            for t in [t1; t2] do
                match t with
                | Var v when not (Set.contains v bound) ->
                    errors.Add { Rule = ctx; Problem = $"небезопасное сравнение {lit}: переменная {v} не связана на момент сравнения" }
                | _ -> ()
        | Lt (t1, t2) | Gt (t1, t2) | Le (t1, t2) | Ge (t1, t2) ->
            // Для <, >, <=, >= обе стороны должны быть уже определены.
            for t in [t1; t2] do
                match t with
                | Var v when not (Set.contains v bound) ->
                    errors.Add { Rule = ctx; Problem = $"небезопасное сравнение {lit}: переменная {v} не связана на момент сравнения" }
                | _ -> ()
        | Count (a, result) ->
            // count(Шаблон, Result): переменные Шаблона либо уже связаны
            // (тогда они фильтруют группу), либо локальны для агрегата.
            // Result может быть переменной (связывается агрегатом) или целым числом.
            match result with
            | Var _ | Int _ -> ()
            | t -> errors.Add { Rule = ctx; Problem = $"результат агрегата {lit} должен быть переменной или целым числом, найдено {t}" }
            match result with
            | Var v -> bound <- Set.add v bound   // агрегат связывает результат
            | _ -> ()
            // Локальные (несвязанные) переменные шаблона НЕ попадают в bound.
        | Sum (a, col, result) ->
            // sum(Шаблон, Col, Result): Col обязана быть переменной шаблона.
            let tmplVars = atomVars a |> Set.ofList
            match col with
            | Var v when not (Set.contains v tmplVars) ->
                errors.Add { Rule = ctx; Problem = $"колонка суммирования {v} в {lit} не встречается в шаблоне {a}" }
            | Var _ -> ()
            | t -> errors.Add { Rule = ctx; Problem = $"колонка суммирования в {lit} должна быть переменной шаблона, найдено {t}" }
            match result with
            | Var _ | Int _ -> ()
            | t -> errors.Add { Rule = ctx; Problem = $"результат агрегата {lit} должен быть переменной или целым числом, найдено {t}" }
            match result with
            | Var v -> bound <- Set.add v bound
            | _ -> ()
        | Min (a, col, result) | Max (a, col, result) | Avg (a, col, result) ->
            // min/max/avg(Шаблон, Col, Result): та же форма, что у sum —
            // Col обязана быть переменной шаблона; Result — Var (связывается)
            // или Int (фильтр). Различие только в семантике вычисления
            // (Evaluator.fs): min/max — минимум/максимум, avg — нацело.
            let tmplVars = atomVars a |> Set.ofList
            match col with
            | Var v when not (Set.contains v tmplVars) ->
                errors.Add { Rule = ctx; Problem = $"колонка агрегата {v} в {lit} не встречается в шаблоне {a}" }
            | Var _ -> ()
            | t -> errors.Add { Rule = ctx; Problem = $"колонка агрегата в {lit} должна быть переменной шаблона, найдено {t}" }
            match result with
            | Var _ | Int _ -> ()
            | t -> errors.Add { Rule = ctx; Problem = $"результат агрегата {lit} должен быть переменной или целым числом, найдено {t}" }
            match result with
            | Var v -> bound <- Set.add v bound   // агрегат связывает результат
            | _ -> ()
        | Arith (result, _, left, right) ->
            // Арифметика (assignment-семантика): операнды ДОЛЖНЫ быть
            // связаны ранее (Pos/агрегатом/арифметикой) — иначе значение
            // не определено и правило породило бы |константы| ответов.
            // Результат: переменная (связывается) или целое число (сверка).
            for t in [left; right] do
                match t with
                | Var v when not (Set.contains v bound) ->
                    errors.Add { Rule = ctx; Problem = $"небезопасная арифметика {lit}: переменная {v} операнда не связана на момент вычисления" }
                | _ -> ()
            match result with
            | Var _ | Int _ -> ()
            | t -> errors.Add { Rule = ctx; Problem = $"результат арифметики {lit} должен быть переменной или целым числом, найдено {t}" }
            match result with
            | Var v -> bound <- Set.add v bound   // арифметика связывает результат
            | _ -> ()
    errors |> List.ofSeq

/// Проверка одного правила.
/// Проверяются: анонимы в голове, range restriction,
/// безопасность отрицания и встроенных сравнений.
let private checkRule (r: Rule) : CheckError list =
    let errors = ResizeArray<CheckError>()
    let ruleText = string r

    // --- 1. Анонимные переменные в голове запрещены. ---
    // Каждое вхождение `_` — это РАЗНАЯ переменная, поэтому факт
    // вида p(_, _) из правила вывести осмысленно нельзя.
    let headAnon =
        atomVars r.Head
        |> List.filter (fun v -> v.StartsWith Ast.AnonVarPrefix)
    if not headAnon.IsEmpty then
        errors.Add
            { Rule = ruleText
              Problem = "в голове правила используется анонимная переменная _ — замените её на обычную переменную" }

    // --- 2. Range restriction (safety). ---
    // Каждая переменная головы должна встречаться хотя бы в одном
    // ПОЛОЖИТЕЛЬНОМ литерале тела — только так её значение определяется
    // конечным множеством фактов, а не декартовым произведением констант.
    let posVars =
        r.Body
        |> List.collect (function
            | Pos a -> atomVars a
            // Агрегат связывает свой РЕЗУЛЬТАТ (Var) — голова может его
            // использовать без Pos-литерала. Колонка sum тоже связывается,
            // но она обязана встречаться в шаблоне (проверяется ниже).
            // Арифметика связывает результат так же (assignment).
            | Count (_, Var v) -> [v]
            | Sum (_, _, Var v) | Min (_, _, Var v) | Max (_, _, Var v) | Avg (_, _, Var v) -> [v]
            | Arith (Var v, _, _, _) -> [v]
            | _ -> [])
        |> Set.ofList
    let headVars = Set.ofList (atomVars r.Head)
    let unbound = Set.difference headVars posVars
    if not unbound.IsEmpty then
        let names = String.Join(", ", unbound)
        errors.Add
            { Rule = ruleText
              Problem = $"нарушена range restriction: переменные ({names}) из головы не связаны положительными литералами тела — правило породило бы |константы|^(число переменных) бессмысленных фактов" }

    // --- 3. Безопасность тела слева направо. ---
    // Логика вынесена в checkBody — она же проверяет цели запросов (checkQuery).
    errors.AddRange (checkBody ruleText r.Body)

    errors |> List.ofSeq

/// Проверить программу вместе с integrity constraints (тела «:- body.» с пороговой).
/// Safety констрейнта — та же, что у тела правила: переменные под not/!=/
/// сравнениями/операндами арифметики обязаны быть связаны слева направо
/// (checkBody); range restriction неприменим — головы нет.
let checkProgramWithConstraints (rules: Rule list) (facts: Atom list) (constraints: (Lit list * int) list) : CheckError list =
    [ for f in facts do yield! checkFact f
      for r in rules do yield! checkRule r
      for (body, limit) in constraints do
        let text = ":- " + (body |> List.map string |> String.concat ", ") + (if limit = 0 then "" else $" <= {limit}")
        yield! checkBody text body ]

/// Проверить весь набор фактов и правил (без констрейнтов —
/// обратная совместимость для существующих вызовов).
/// Возвращает список ошибок (пустой = всё хорошо).
let checkProgram (rules: Rule list) (facts: Atom list) : CheckError list =
    checkProgramWithConstraints rules facts []

/// Проверка ЗАПРОСА: цели `?- ...` проходят ту же safety-проверку,
/// что и тела правил (безопасность not/=/!=/</>/<=/>= и агрегатов,
/// связывание переменных слева направо). Range restriction неприменим —
/// у запроса нет головы. Без этого небезопасный запрос тихо давал
/// неверный ответ: `?- not edge(a, X).` → «Нет.», `?- X != Y.` → «true()»
/// (структурное сравнение Var<>Var), `?- N < 5.` → «Нет.» (docs/query-safety-bug.md).
let checkQuery (q: Query) : CheckError list =
    let goalsText = q.Goals |> List.map string |> String.concat ", "
    checkBody $"?- {goalsText}" q.Goals

// ------------------------------------------------------------
// Стратификация
// ------------------------------------------------------------

/// Построить граф зависимостей предикатов.
/// Ребро head -> (dep, isNeg) означает: «правило с головой head читает
/// предикат dep из тела, причём через отрицание, если isNeg».
let private dependencyGraph (rules: Rule list) : Map<Name, (Name * bool) list> =
    rules
    |> List.collect (fun r ->
        r.Body
        |> List.choose (function
            | Pos a -> Some (r.Head.Predicate, (a.Predicate, false))
            | Neg a -> Some (r.Head.Predicate, (a.Predicate, true))
            // Агрегаты читают полный страт — как отрицание (строгий нижний страт).
            | Count (a, _) -> Some (r.Head.Predicate, (a.Predicate, true))
            | Sum (a, _, _) | Min (a, _, _) | Max (a, _, _) | Avg (a, _, _) -> Some (r.Head.Predicate, (a.Predicate, true))
            | _ -> None))
    |> List.groupBy fst
    |> List.map (fun (head, edges) -> head, edges |> List.map snd)
    |> Map.ofList

/// Вычислить страты предикатов для стратифицированного вычисления.
/// Страт — номер яруса: правила со стратом N вычисляются после
/// всех предикатов стратов < N. Отрицание разрешено только
/// на предикаты строго меньшего страта.
///
/// Возвращает Some (предикат -> номер страта), если программа
/// стратифицируема, и None, если есть цикл через отрицание.
let computeStrata (rules: Rule list) : Map<Name, int> option =
    // Итеративный алгоритм наименьшей неподвижной точки для стратов:
    // stratum(p) = 0, если p не зависит ни от чего;
    // stratum(p) = max(stratum(q)) по положительным зависимостям;
    // stratum(p) = max(stratum(q) + 1) по отрицательным.
    // (граф зависимостей не нужен — рёбра читаем прямо из правил)

    // Все предикаты: из голов и из тел.
    let preds =
        [ for r in rules do
            yield r.Head.Predicate
            for lit in r.Body do
                match lit with
                | Pos a | Neg a -> yield a.Predicate
                | Count (a, _) | Sum (a, _, _) | Min (a, _, _) | Max (a, _, _) | Avg (a, _, _) -> yield a.Predicate
                | _ -> () ]
        |> Set.ofList

    // Стартуем со страта 0 для всех.
    let mutable strata = Map.ofSeq (Seq.map (fun p -> p, 0) preds)
    let mutable changed = true
    let mutable failed = false

    // Небольшой предел итераций для защиты от бесконечного цикла:
    // если страты не стабилизировались за |preds|+1 проходов —
    // есть цикл через отрицание, который их бесконечно поднимает.
    let maxRounds = preds.Count + 1
    let mutable round = 0

    while changed && not failed && round < maxRounds do
        changed <- false
        round <- round + 1
        for r in rules do
            let head = r.Head.Predicate
            let current = strata.[head]
            // Вычисляем требуемый страт головы по каждому литералу тела.
            let required =
                r.Body
                |> List.choose (fun lit ->
                    match lit with
                    | Pos a -> Some strata.[a.Predicate]
                    | Neg a -> Some (strata.[a.Predicate] + 1)
                    // Агрегат читает полный страт — строго ниже текущего.
                    | Count (a, _) -> Some (strata.[a.Predicate] + 1)
                    | Sum (a, _, _) | Min (a, _, _) | Max (a, _, _) | Avg (a, _, _) -> Some (strata.[a.Predicate] + 1)
                    | _ -> None)
                |> List.fold max 0
            if required > current then
                // Страт может расти неограниченно только при цикле
                // через отрицание — больше |preds| он вырасти не может.
                if required > preds.Count then failed <- true
                else
                    strata <- Map.add head required strata
                    changed <- true

    // Несошедшийся фикспойнт (вышли по лимиту раундов, а страты ещё растут) —
    // это длинный цикл через отрицание: maxRounds мог не успеть довести
    // какой-то страт до required > preds.Count. Такой случай — НЕ стратифицируемо
    // (иначе `p :- not b. b :- c. c :- d. d :- p.` ошибочно принимался бы).
    if failed || changed then None
    else Some strata

/// Проверить стратификацию программы.
/// Программа стратифицируема <=> в графе зависимостей нет цикла,
/// проходящего хотя бы через одно отрицательное ребро.
///
/// Сначала выполняется быстрая проверка (computeStrata, O(n^2));
/// если она не удалась — DFS ищет ОДИН пример такого цикла,
/// чтобы показать его пользователю. DFS останавливается на первом
/// найденном цикле, поэтому комбинаторного взрыва не бывает.
let checkStratification (rules: Rule list) : CheckError list =
    match computeStrata rules with
    | Some _ -> []   // Стратификация возможна — проблем нет.
    | None ->
        // Ищем пример цикла через отрицание.
        let graph = dependencyGraph rules
        let found = ResizeArray<CheckError>()

        // DFS из вершины start: ищем путь, возвращающийся в start
        // и использующий хотя бы одно отрицательное ребро.
        let rec dfs (start: Name) (current: Name) (path: Name list) (usedNeg: bool) =
            if found.Count = 0 then // Останавливаемся после первого найденного.
                for (dep, isNeg) in Map.tryFind current graph |> Option.defaultValue [] do
                    if dep = start then
                        if usedNeg || isNeg then
                            // Нашли цикл, проходящий через отрицание.
                            let cycle = start :: (List.rev path) @ [dep]
                            found.Add
                                { Rule = String.Join(" -> ", cycle)
                                  Problem = "цикл в зависимостях через отрицание (not) — программа нестратифицируема, семантика не определена" }
                    elif not (List.contains dep path) then
                        dfs start dep (dep :: path) (usedNeg || isNeg)

        for (KeyValue(start, _)) in graph do
            if found.Count = 0 then dfs start start [start] false

        // Если DFS почему-то не нашёл цикл (теоретически не должно быть),
        // всё равно сообщаем о проблеме без трассировки.
        if found.Count = 0 then
            [ { Rule = "(программа)"
                Problem = "не удалось вычислить страты предикатов — вероятно, есть цикл через отрицание (not)" } ]
        else
            found |> List.ofSeq
