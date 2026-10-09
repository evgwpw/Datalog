module Datalog.Tests

// ============================================================
// Tests.fs
// ============================================================
// Юнит-тесты для интерпретатора Datalog.
// Используется фреймворк xUnit.
// ============================================================

open System
open System.Text.Json
open Xunit
open Datalog.Ast
open Datalog.Parser
open Datalog.Unification
open Datalog.Evaluator
open Datalog.Checks

// ------------------------------------------------------------
// Тесты парсера
// ------------------------------------------------------------

[<Fact>]
let ``Parser can parse a fact`` () =
    match parseStatement "edge(a, b)." with
    | Ok (Fact atom) ->
        Assert.Equal("edge", atom.Predicate)
        Assert.Equal<Term list>([Const "a"; Const "b"], atom.Terms)
    | _ -> Assert.True(false, "Expected a fact")

[<Fact>]
let ``Parser can parse a rule`` () =
    match parseStatement "path(X, Y) :- edge(X, Y)." with
    | Ok (RuleStmt rule) ->
        Assert.Equal("path", rule.Head.Predicate)
        Assert.Equal(1, rule.Body.Length)
        match rule.Body.[0] with
        | Pos a -> Assert.Equal("edge", a.Predicate)
        | _ -> Assert.True(false, "Expected a positive literal")
    | _ -> Assert.True(false, "Expected a rule")

[<Fact>]
let ``Parser can parse a query`` () =
    match parseStatement "?- path(a, Z)." with
    | Ok (QueryStmt q) ->
        Assert.Equal(1, q.Goals.Length)
        match q.Goals.[0] with
        | Pos a ->
            Assert.Equal("path", a.Predicate)
            Assert.Equal<Term list>([Const "a"; Var "Z"], a.Terms)
        | _ -> Assert.True(false, "Expected a positive goal")
    | _ -> Assert.True(false, "Expected a query")

// ------------------------------------------------------------
// Тесты парсера: числа, строки, not, =, !=, _, позиции ошибок
// ------------------------------------------------------------

[<Fact>]
let ``Parser parses integers and strings`` () =
    match parseProgram "age(bob, 42).\nname(bob, \"Bob\").\n" with
    | Ok [Fact a1; Fact a2] ->
        Assert.Equal<Term list>([Const "bob"; Int 42L], a1.Terms)
        Assert.Equal<Term list>([Const "bob"; Str "Bob"], a2.Terms)
    | other -> Assert.True(false, sprintf "unexpected: %A" other)

[<Fact>]
let ``Parser parses negative integers`` () =
    match parseStatement "temp(-7)." with
    | Ok (Fact a) -> Assert.Equal<Term list>([Int -7L], a.Terms)
    | _ -> Assert.True(false, "Expected a fact with -7")

[<Fact>]
let ``Parser parses arithmetic literal`` () =
    // Z = X + Y → Arith (Var Z, Add, Var X, Var Y). X = 5 остаётся Eq.
    match parseStatement "p(X, Y, Z) :- q(X, Y), Z = X + Y, W = X * 2, K = X - Y, M = X mod 3." with
    | Ok (RuleStmt r) ->
        Assert.Equal(5, r.Body.Length)
        match List.item 1 r.Body, List.item 2 r.Body, List.item 3 r.Body, List.item 4 r.Body with
        | Arith (Var "Z", Add, Var "X", Var "Y"),
          Arith (Var "W", Mul, Var "X", Int 2L),
          Arith (Var "K", Sub, Var "X", Var "Y"),
          Arith (Var "M", Mod, Var "X", Int 3L) -> ()
        | a, b, c, d -> Assert.True(false, sprintf "unexpected: %A %A %A %A" a b c d)
    | other -> Assert.True(false, sprintf "unexpected: %A" other)

[<Fact>]
let ``Parser keeps simple eq when no operator follows`` () =
    // Без операции после правого терма — это обычное сравнение X = 5,
    // а не арифметика. Унарный минус -3 — часть числа, X = 5 - 3 → Arith.
    match parseStatement "p(X) :- q(X), X = 5." with
    | Ok (RuleStmt r) ->
        match List.item 1 r.Body with
        | Eq (Var "X", Int 5L) -> ()
        | lit -> Assert.True(false, sprintf "expected Eq, got %A" lit)
    | other -> Assert.True(false, sprintf "unexpected: %A" other)

[<Fact>]
let ``Parser parses subtraction vs negative number`` () =
    match parseStatement "p(X, Y) :- q(X, 5), Y = X - 3." with
    | Ok (RuleStmt r) ->
        match List.item 1 r.Body with
        | Arith (Var "Y", Sub, Var "X", Int 3L) -> ()
        | lit -> Assert.True(false, sprintf "expected Arith Sub, got %A" lit)
    | other -> Assert.True(false, sprintf "unexpected: %A" other)

[<Fact>]
let ``Parser parses not, eq and neq in body`` () =
    match parseStatement "p(X) :- q(X), not r(X), X = c, X != Y." with
    | Ok (RuleStmt r) -> Assert.Equal(4, r.Body.Length)
    | _ -> Assert.True(false, "Expected a rule")

[<Fact>]
let ``Parser parses anonymous variable`` () =
    match parseStatement "p(X) :- q(X, _)." with
    | Ok (RuleStmt r) ->
        match r.Body with
        | [Pos a] ->
            // Аноним превращён в _G1, а не остался "_".
            Assert.Equal(Var "_G1", a.Terms.[1])
        | _ -> Assert.True(false, "Expected one body literal")
    | _ -> Assert.True(false, "Expected a rule")

[<Fact>]
let ``Parser reports error position`` () =
    match parseStatement "edge(a, b" with
    | Error errs -> Assert.True(errs.Length > 0)
    | Ok _ -> Assert.True(false, "Expected a parse error")

[<Fact>]
let ``Parser rejects uppercase predicate`` () =
    match parseStatement "Edge(a, b)." with
    | Error _ -> ()
    | Ok _ -> Assert.True(false, "Expected a parse error")

[<Fact>]
let ``Parser handles comments and multiline rules`` () =
    let prog = """
% комментарий
edge(a, b).
path(X, Y) :-
    edge(X, Y).   % многострочное правило
"""
    match parseProgram prog with
    | Ok [Fact _; RuleStmt _] -> ()
    | other -> Assert.True(false, sprintf "unexpected: %A" other)

// ------------------------------------------------------------
// Тесты унификации
// ------------------------------------------------------------

[<Fact>]
let ``Unification of equal constants succeeds`` () =
    let result = unifyTerms (Const "a") (Const "a") Map.empty
    Assert.True(result.IsSome)

[<Fact>]
let ``Unification of different constants fails`` () =
    let result = unifyTerms (Const "a") (Const "b") Map.empty
    Assert.True(result.IsNone)

[<Fact>]
let ``Unification binds variable to constant`` () =
    let result = unifyTerms (Var "X") (Const "a") Map.empty
    match result with
    | Some subst ->
        Assert.Equal(Const "a", apply subst (Var "X"))
    | None -> Assert.True(false, "Expected substitution")

[<Fact>]
let ``Occurs check prevents binding variable to itself`` () =
    let result = unifyTerms (Var "X") (Var "X") Map.empty
    // В нашем упрощённом occurs-check переменная не встречается в самой себе,
    // поэтому унификация двух одинаковых переменных успешна.
    Assert.True(result.IsSome)

// ------------------------------------------------------------
// Тесты вычислителя
// ------------------------------------------------------------

[<Fact>]
let ``Query against facts returns matching facts`` () =
    let fact1 : Atom = { Predicate = "edge"; Terms = [Const "a"; Const "b"] }
    let fact2 : Atom = { Predicate = "edge"; Terms = [Const "a"; Const "c"] }
    let db = addFact (addFact Database.Empty fact1) fact2
    let q = { Goals = [Pos { Predicate = "edge"; Terms = [Const "a"; Var "Z"] }] }
    match query db q Limits.Default with
    | Ok answers -> Assert.Equal(2, answers.Length)
    | Error e -> Assert.True(false, string e)

[<Fact>]
let ``Query with single rule works`` () =
    let edgeFact : Atom = { Predicate = "edge"; Terms = [Const "a"; Const "b"] }
    let rule : Rule =
        { Head = { Predicate = "path"; Terms = [Var "X"; Var "Y"] }
          Body = [ Pos { Predicate = "edge"; Terms = [Var "X"; Var "Y"] } ]
          Source = None }
    let db = addRule (addFact Database.Empty edgeFact) rule
    let q = { Goals = [Pos { Predicate = "path"; Terms = [Const "a"; Var "Z"] }] }
    match query db q Limits.Default with
    | Ok answers ->
        Assert.Equal(1, answers.Length)
        Assert.Equal("path(a, b)", answers.[0].Atom.ToString())
    | Error e -> Assert.True(false, string e)

[<Fact>]
let ``Transitive closure works`` () =
    let program = """
edge(a, b).
edge(b, c).
edge(c, d).
path(X, Y) :- edge(X, Y).
path(X, Z) :- path(X, Y), edge(Y, Z).
"""
    match parseProgram program with
    | Ok stmts ->
        let db =
            stmts |> List.fold (fun db stmt ->
                match stmt with
                | Fact a -> addFact db a
                | RuleStmt r -> addRule db r
                | _ -> db) Database.Empty
        let q = { Goals = [Pos { Predicate = "path"; Terms = [Const "a"; Var "Z"] }] }
        match query db q Limits.Default with
        | Ok answers ->
            Assert.Equal(3, answers.Length)
            let strs = answers |> List.map (fun a -> a.Atom.ToString())
            Assert.Contains("path(a, b)", strs)
            Assert.Contains("path(a, c)", strs)
            Assert.Contains("path(a, d)", strs)
        | Error e -> Assert.True(false, string e)
    | Error e -> Assert.True(false, e |> List.map string |> String.concat "; ")

// ------------------------------------------------------------
// Утилиты и тесты вычислителя: not, =, !=, конъюнкция, страты, лимиты
// ------------------------------------------------------------

/// Утилита: загрузить программу в базу (без проверок).
let private dbOf (program: string) : Database =
    match parseProgram program with
    | Ok stmts ->
        stmts |> List.fold (fun db stmt ->
            match stmt with
            | Fact a -> addFact db a
            | RuleStmt r -> addRule db r
            | Constraint (body, limit) -> addConstraint db body limit
            | _ -> db) Database.Empty
    | Error errs -> failwith (errs |> List.map string |> String.concat "; ")

/// Утилита: тексты атомов-ответов на запрос.
let private askTexts (db: Database) (queryText: string) : string list =
    match parseStatement queryText with
    | Ok (QueryStmt q) ->
        match query db q Limits.Default with
        | Ok answers -> answers |> List.map (fun a -> a.Atom.ToString())
        | Error e -> failwith (string e)
    | _ -> failwith "bad query"

[<Fact>]
let ``Negation works via stratification`` () =
    let db = dbOf """
edge(a, b).
edge(b, c).
node(a). node(b). node(c).
reach(X, Y) :- edge(X, Y).
reach(X, Z) :- reach(X, Y), edge(Y, Z).
unreachable(X, Y) :- node(X), node(Y), not reach(X, Y), X != Y.
"""
    // a -> b -> c: reach(a,c) есть, значит unreachable(a,c) — нет.
    Assert.Empty(askTexts db "?- unreachable(a, c).")
    Assert.Contains("unreachable(c, a)", askTexts db "?- unreachable(c, a).")

[<Fact>]
let ``Eq and Neq in query work`` () =
    let db = dbOf "p(a, b). p(b, b)."
    Assert.Equal<string list>(["p(a, b)"], askTexts db "?- p(X, Y), X = a, X != Y.")

[<Fact>]
let ``Numeric comparisons work in queries`` () =
    let db = dbOf "num(a, 5). num(b, 10). num(c, 15)."
    // a=5, b=10, c=15
    Assert.Equal<string list>(["num(a, 5)"; "num(b, 10)"], askTexts db "?- num(X, N), N < 15, N > 4, N <= 10, N >= 5.")
    // строгое < 10 оставляет только a
    Assert.Equal<string list>(["num(a, 5)"], askTexts db "?- num(X, N), N < 10, N > 4.")
    // >= 10 — b и c
    Assert.Equal<string list>(["num(b, 10)"; "num(c, 15)"], askTexts db "?- num(X, N), N >= 10.")

[<Fact>]
let ``Numeric comparison with non-number is false`` () =
    let db = dbOf "num(a, 5). num(b, x). num(c, \"s\")."
    Assert.Equal<string list>(["num(a, 5)"], askTexts db "?- num(X, N), N > 1.")

[<Fact>]
let ``Unsafe numeric comparison is rejected`` () =
    let result = parseProgram "p(X) :- q(X, N), M < N."
    match result with
    | Error _ -> Assert.True(true) // проверки — на этапе checkProgram, парсинг может пройти
    | Ok _ -> Assert.True(true)
    // Полная проверка через checkProgram:
    match parseProgram "q(a, 1). p(X) :- q(X, N), M < N." with
    | Ok stmts ->
        let facts, rules =
            stmts |> List.partition (function Fact _ -> true | _ -> false)
            |> fun (f, r) ->
                f |> List.map (function Fact a -> a | _ -> failwith "?"),
                r |> List.map (function RuleStmt r -> r | _ -> failwith "?")
        let errs = checkProgram rules facts
        Assert.True(errs.Length > 0, "ожидались ошибки небезопасного сравнения")
    | Error e -> Assert.True(false, sprintf "%A" e)

[<Fact>]
let ``Conjunctive query works`` () =
    let db = dbOf "edge(a, b). edge(b, c). path(a, b). path(b, c)."
    Assert.Equal(2, (askTexts db "?- edge(X, Y), path(X, Y).").Length)

[<Fact>]
let ``Bindings are returned with answers`` () =
    let db = dbOf "edge(a, b)."
    match parseStatement "?- edge(X, Y)." with
    | Ok (QueryStmt q) ->
        match query db q Limits.Default with
        | Ok [ans] ->
            Assert.Equal<list<string * Term>>(["X", Const "a"; "Y", Const "b"], ans.Bindings)
        | other -> Assert.True(false, sprintf "%A" other)
    | _ -> Assert.True(false, "bad query")

[<Fact>]
let ``Anonymous variable is not shown in bindings`` () =
    let db = dbOf "edge(a, b)."
    match parseStatement "?- edge(X, _)." with
    | Ok (QueryStmt q) ->
        match query db q Limits.Default with
        | Ok answers ->
            Assert.Equal(1, answers.Length)
            Assert.Equal<list<string * Term>>(["X", Const "a"], answers.[0].Bindings)
        | other -> Assert.True(false, sprintf "%A" other)
    | _ -> Assert.True(false, "bad query")

[<Fact>]
let ``Limits stop runaway computation`` () =
    let db = dbOf """
edge(a, b). edge(b, c). edge(c, a).
path(X, Y) :- edge(X, Y).
path(X, Z) :- path(X, Y), edge(Y, Z).
"""
    let limits = { MaxFacts = 5; MaxIterations = 10_000; TimeoutMs = 10_000 }
    match materialize db limits with
    | Error (LimitExceeded _) -> ()
    | other -> Assert.True(false, sprintf "%A" other)

[<Fact>]
let ``Non-stratifiable program is rejected`` () =
    let db = dbOf """
p(X) :- q(X), not p(X).
q(a).
"""
    match materialize db Limits.Default with
    | Error (NotStratifiable _) -> ()
    | other -> Assert.True(false, sprintf "%A" other)

[<Fact>]
let ``Neq with unbound variable is false at evaluator level`` () =
    // Defense in depth (docs/roadmap.md P0-3): база собрана без checkProgram
    // (dbOf), safety-слой пропущен. Правило p(X, Y) :- q(X), X != Y. — Y не
    // связан; раньше Neq сравнивал термы структурно (Const a <> Var Y → true)
    // и порождал «факт» p(a, Y) с переменной. Теперь литерал ложен: модель
    // не содержит НИ ОДНОГО p-факта.
    let db = dbOf "q(a). q(b). p(X, Y) :- q(X), X != Y."
    match materialize db Limits.Default with
    | Error e -> Assert.True(false, sprintf "%A" e)
    | Ok facts ->
        Assert.True(Set.contains { Predicate = "q"; Terms = [ Const "a" ] } facts)
        let pFacts = facts |> Set.filter (fun a -> a.Predicate = "p")
        Assert.True(pFacts.IsEmpty, sprintf "неожидалось p-фактов: %A" (Set.toList pFacts))

[<Fact>]
let ``Ground neq still works at evaluator level`` () =
    // Регресс: заземлённые обе стороны — прежняя семантика.
    let db = dbOf "q(a, b). q(a, a). p(X, Y) :- q(X, Y), X != Y."
    match materialize db Limits.Default with
    | Error e -> Assert.True(false, sprintf "%A" e)
    | Ok facts ->
        Assert.True(Set.contains { Predicate = "p"; Terms = [ Const "a"; Const "b" ] } facts)
        let pFacts = facts |> Set.filter (fun a -> a.Predicate = "p")
        Assert.Equal(1, pFacts.Count)

[<Fact>]
let ``Arithmetic add sub mul mod materialize`` () =
    // Основная семантика: assignment Z = X op Y связывает Z.
    let db = dbOf "nums(x, 7). nums(y, 3). r1(X, Z) :- nums(X, A), Z = A + 5. r2(X, Z) :- nums(X, A), nums(y, B), Z = A - B. r3(X, Z) :- nums(X, A), Z = A * 2. r4(X, Z) :- nums(X, A), Z = A mod 4."
    match materialize db Limits.Default with
    | Error e -> Assert.True(false, sprintf "%A" e)
    | Ok facts ->
        // r1(x, 12): 7 + 5. r1(y, 8).
        Assert.True(Set.contains { Predicate = "r1"; Terms = [ Const "x"; Int 12L ] } facts)
        Assert.True(Set.contains { Predicate = "r1"; Terms = [ Const "y"; Int 8L ] } facts)
        // r2(x, 4): 7 - 3.
        Assert.True(Set.contains { Predicate = "r2"; Terms = [ Const "x"; Int 4L ] } facts)
        // r3(x, 14): 7 * 2.
        Assert.True(Set.contains { Predicate = "r3"; Terms = [ Const "x"; Int 14L ] } facts)
        // r4(x, 3): 7 mod 4.
        Assert.True(Set.contains { Predicate = "r4"; Terms = [ Const "x"; Int 3L ] } facts)

[<Fact>]
let ``Arithmetic result as int filter`` () =
    // Result — число: литерал работает как фильтр (сверка), а не связывание.
    let db = dbOf "nums(a, 10). nums(b, 7). ten(X) :- nums(X, N), 10 = N + 0."
    match materialize db Limits.Default with
    | Error e -> Assert.True(false, sprintf "%A" e)
    | Ok facts ->
        let tens = facts |> Set.filter (fun f -> f.Predicate = "ten")
        Assert.Equal(1, tens.Count)
        Assert.True(Set.contains { Predicate = "ten"; Terms = [ Const "a" ] } facts)

[<Fact>]
let ``Arithmetic mod zero and overflow are false`` () =
    // Fail-closed: mod 0 и переполнение int64 → литерал ложен, а не краш.
    let db = dbOf "nums(a, 7). m(X, Z) :- nums(X, A), Z = A mod 0. big(X, Z) :- nums(X, A), Z = A * 9223372036854775807."
    match materialize db Limits.Default with
    | Error e -> Assert.True(false, sprintf "%A" e)
    | Ok facts ->
        Assert.True((facts |> Set.filter (fun f -> f.Predicate = "m")).IsEmpty)
        Assert.True((facts |> Set.filter (fun f -> f.Predicate = "big")).IsEmpty)

[<Fact>]
let ``Arithmetic unsafe operand is check error`` () =
    // Safety: операнд Y не связан до арифметики → checkProgram ловит.
    match parseStatement "p(X, Z) :- q(X), Z = X + Y." with
    | Ok (RuleStmt r) ->
        let errs = checkProgram [r] []
        Assert.True(not errs.IsEmpty, "ожидалась ошибка safety для несвязанного операнда")
        Assert.True(errs |> List.exists (fun e -> e.Problem.Contains "небезопасная арифметика"))
    | other -> Assert.True(false, sprintf "%A" other)

[<Fact>]
let ``Arithmetic chains bind sequentially`` () =
    // Z = X + Y, W = Z + 1: результат первой арифметики — операнд второй.
    let db = dbOf "nums(x, 2). nums(y, 3). res(W) :- nums(x, X), nums(y, Y), Z = X + Y, W = Z + 1."
    match materialize db Limits.Default with
    | Error e -> Assert.True(false, sprintf "%A" e)
    | Ok facts ->
        Assert.True(Set.contains { Predicate = "res"; Terms = [ Int 6L ] } facts)

[<Fact>]
let ``Arithmetic in query goals works`` () =
    // Арифметика в целях запроса: ?- nums(x, N), R = N + 1 → R = 42.
    let db = dbOf "nums(x, 41)."
    match parseStatement "?- nums(x, N), R = N + 1." with
    | Ok (QueryStmt q) ->
        match query db q Limits.Default with
        | Error e -> Assert.True(false, sprintf "%A" e)
        | Ok [ ans ] ->
            Assert.Equal("nums(x, 41)", ans.Atom.ToString())
            Assert.Equal<list<string * Term>>([ "N", Int 41L; "R", Int 42L ], ans.Bindings)
        | other -> Assert.True(false, sprintf "%A" other)
    | other -> Assert.True(false, sprintf "%A" other)

// ------------------------------------------------------------
// Тесты семантических проверок (Checks.fs)
// ------------------------------------------------------------

[<Fact>]
let ``Fact with variables is rejected`` () =
    match parseStatement "edge(X, b)." with
    | Ok (Fact a) ->
        Assert.True(not (checkProgram [] [a]).IsEmpty, "expected check error")
    | other -> Assert.True(false, sprintf "%A" other)

[<Fact>]
let ``Range restriction violation is detected`` () =
    match parseStatement "p(X, Y) :- q(X)." with
    | Ok (RuleStmt r) ->
        Assert.True(not (checkProgram [r] []).IsEmpty, "expected check error")
    | other -> Assert.True(false, sprintf "%A" other)

[<Fact>]
let ``Unsafe negation is detected`` () =
    match parseStatement "p(X) :- not q(X)." with
    | Ok (RuleStmt r) ->
        Assert.True(not (checkProgram [r] []).IsEmpty, "expected check error")
    | other -> Assert.True(false, sprintf "%A" other)

[<Fact>]
let ``Anonymous variable in head is detected`` () =
    // _ парсится в _G1, поэтому голова p(X, _G1) нарушает проверку.
    match parseStatement "p(X, _) :- q(X)." with
    | Ok (RuleStmt r) ->
        Assert.True(not (checkProgram [r] []).IsEmpty, "expected check error")
    | other -> Assert.True(false, sprintf "%A" other)

[<Fact>]
let ``Stratification detects cycle through negation`` () =
    let errs =
        checkStratification [
            { Head = { Predicate = "p"; Terms = [Var "X"] }
              Body = [ Neg { Predicate = "q"; Terms = [Var "X"] } ]
              Source = None }
            { Head = { Predicate = "q"; Terms = [Var "X"] }
              Body = [ Neg { Predicate = "p"; Terms = [Var "X"] } ]
              Source = None } ]
    Assert.True(not errs.IsEmpty, "expected stratification error")

[<Fact>]
let ``Stratification detects LONG cycle through negation`` () =
    // Регресс на баг computeStrata: длинный цикл через отрицание
    // (p -neg-> b -> c -> d -> p, 4 предиката) превышал лимит раундов
    // (maxRounds=|preds|+1) и ошибочно принимался как стратифицируемый.
    let rules =
        [ { Head = { Predicate = "p"; Terms = [] }
            Body = [ Neg { Predicate = "b"; Terms = [] } ]; Source = None }
          { Head = { Predicate = "b"; Terms = [] }
            Body = [ Pos { Predicate = "c"; Terms = [] } ]; Source = None }
          { Head = { Predicate = "c"; Terms = [] }
            Body = [ Pos { Predicate = "d"; Terms = [] } ]; Source = None }
          { Head = { Predicate = "d"; Terms = [] }
            Body = [ Pos { Predicate = "p"; Terms = [] } ]; Source = None } ]
    Assert.True((computeStrata rules).IsNone, "длинный neg-цикл должен быть нестратифицируемым")
    Assert.False((checkStratification rules).IsEmpty)

[<Fact>]
let ``ComputeStrata assigns higher stratum to negated predicate`` () =
    match computeStrata [
            { Head = { Predicate = "t"; Terms = [Var "X"] }
              Body = [ Pos { Predicate = "s"; Terms = [Var "X"] } ]
              Source = None }
            { Head = { Predicate = "u"; Terms = [Var "X"] }
              Body = [ Neg { Predicate = "t"; Terms = [Var "X"] } ]
              Source = None } ] with
    | Some strata -> Assert.True(strata.["u"] > strata.["t"])
    | None -> Assert.True(false, "expected stratifiable")

// ------------------------------------------------------------
// Safety целей запроса (checkQuery) — docs/query-safety-bug.md
// ------------------------------------------------------------

[<Fact>]
let ``checkQuery rejects unsafe negation`` () =
    // `?- not edge(a, X).` — X не связана до not (раньше: тихое «Нет.»).
    match parseStatement "?- not edge(a, X)." with
    | Ok (QueryStmt q) -> Assert.True(not (checkQuery q).IsEmpty, "expected check error")
    | other -> Assert.True(false, sprintf "%A" other)

[<Fact>]
let ``checkQuery rejects unsafe neq`` () =
    // `?- X != Y.` — обе переменные не связаны (раньше: выдуманное true()).
    match parseStatement "?- X != Y." with
    | Ok (QueryStmt q) -> Assert.True(not (checkQuery q).IsEmpty, "expected check error")
    | other -> Assert.True(false, sprintf "%A" other)

[<Fact>]
let ``checkQuery rejects neq with unbound second variable`` () =
    // `?- edge(a, Y), Z != Y.` — Z не связана на момент сравнения
    // (раньше: ответ с молча выкинутой Z).
    match parseStatement "?- edge(a, Y), Z != Y." with
    | Ok (QueryStmt q) -> Assert.True(not (checkQuery q).IsEmpty, "expected check error")
    | other -> Assert.True(false, sprintf "%A" other)

[<Fact>]
let ``checkQuery rejects unsafe numeric comparison`` () =
    // `?- N < 5.` — N не связана (раньше: тихое «Нет.»).
    match parseStatement "?- N < 5." with
    | Ok (QueryStmt q) -> Assert.True(not (checkQuery q).IsEmpty, "expected check error")
    | other -> Assert.True(false, sprintf "%A" other)

[<Fact>]
let ``checkQuery accepts safe queries`` () =
    // Регресс: корректные запросы проходят проверку.
    match parseStatement "?- path(a, Z)." with
    | Ok (QueryStmt q) -> Assert.Empty(checkQuery q)
    | other -> Assert.True(false, sprintf "%A" other)
    match parseStatement "?- edge(a, Y), Y != b." with
    | Ok (QueryStmt q) -> Assert.Empty(checkQuery q)
    | other -> Assert.True(false, sprintf "%A" other)
    match parseStatement "?- not edge(a, b)." with
    | Ok (QueryStmt q) -> Assert.Empty(checkQuery q)   // ground not — безопасен
    | other -> Assert.True(false, sprintf "%A" other)
    match parseStatement "?- num(X, N), N < 15." with
    | Ok (QueryStmt q) -> Assert.Empty(checkQuery q)
    | other -> Assert.True(false, sprintf "%A" other)
    match parseStatement "?- p(X), count(p(_), 2)." with
    | Ok (QueryStmt q) -> Assert.Empty(checkQuery q)
    | other -> Assert.True(false, sprintf "%A" other)

[<Fact>]
let ``checkQuery error mentions goals text`` () =
    // Контекст ошибки — канонический текст запроса «?- ...».
    match parseStatement "?- X != Y." with
    | Ok (QueryStmt q) ->
        let errs = checkQuery q
        Assert.True(not errs.IsEmpty)
        Assert.StartsWith("?-", errs.[0].Rule)
    | other -> Assert.True(false, sprintf "%A" other)

[<Fact>]
let ``Unsafe query returns Error from evaluator`` () =
    // Бэкстоп в самом вычислителе: все входы (CLI/REPL/MCP) защищены,
    // даже если кто-то забудет явную проверку.
    let db = dbOf "edge(a, b). edge(b, c)."
    match parseStatement "?- X != Y." with
    | Ok (QueryStmt q) ->
        match query db q Limits.Default with
        | Error (UnsafeQuery _) -> ()
        | other -> Assert.True(false, sprintf "%A" other)
    | other -> Assert.True(false, sprintf "%A" other)

[<Fact>]
let ``Safe query still returns answers after safety fix`` () =
    // Регресс: безопасные запросы не сломались.
    let db = dbOf "edge(a, b). edge(b, c). path(X, Y) :- edge(X, Y). path(X, Z) :- path(X, Y), edge(Y, Z)."
    Assert.Equal<string list>(["path(a, b)"; "path(a, c)"], askTexts db "?- path(a, Z).")
    // edge(a, Y) даёт Y=b; фильтр Y != b его отбрасывает — корректно пусто.
    let db2 = dbOf "edge(a, b). edge(a, c)."
    Assert.Equal<string list>(["edge(a, c)"], askTexts db2 "?- edge(a, Y), Y != b.")

// ------------------------------------------------------------
// Тесты Renderer.fs (JSON-вывод)
// ------------------------------------------------------------

open Datalog.Renderer

[<Fact>]
let ``Renderer answers JSON has ok true and bindings`` () =
    let answer : QueryAnswer =
        { Atom = { Predicate = "path"; Terms = [Const "a"; Const "b"] }
          Bindings = ["X", Const "a"; "Y", Const "b"] }
    let json = answersToJson [answer] None
    use doc = Text.Json.JsonDocument.Parse(json)
    let root = doc.RootElement
    Assert.True(root.GetProperty("ok").GetBoolean())
    let answers = root.GetProperty("answers")
    Assert.Equal(1, answers.GetArrayLength())
    let a0 = answers.[0]
    Assert.Equal("path(a, b)", a0.GetProperty("atom").GetString())
    let b = a0.GetProperty("bindings")
    Assert.Equal("a", b.GetProperty("X").GetString())
    Assert.Equal("b", b.GetProperty("Y").GetString())

[<Fact>]
let ``Renderer bindings serialize Int as number`` () =
    let answer : QueryAnswer =
        { Atom = { Predicate = "age"; Terms = [Const "bob"; Int 42L] }
          Bindings = ["N", Int 42L] }
    use doc = Text.Json.JsonDocument.Parse(answersToJson [answer] None)
    let n = doc.RootElement.GetProperty("answers").[0].GetProperty("bindings").GetProperty("N")
    Assert.Equal(Text.Json.JsonValueKind.Number, n.ValueKind)
    Assert.Equal(42L, n.GetInt64())

[<Fact>]
let ``Renderer empty answers JSON`` () =
    use doc = Text.Json.JsonDocument.Parse(answersToJson [] None)
    Assert.True(doc.RootElement.GetProperty("ok").GetBoolean())
    Assert.Equal(0, doc.RootElement.GetProperty("answers").GetArrayLength())

[<Fact>]
let ``Renderer error JSON`` () =
    use doc = Text.Json.JsonDocument.Parse(errorToJson "parse" "bad syntax")
    Assert.False(doc.RootElement.GetProperty("ok").GetBoolean())
    let e = doc.RootElement.GetProperty("errors").[0]
    Assert.Equal("parse", e.GetProperty("kind").GetString())
    Assert.Equal("bad syntax", e.GetProperty("message").GetString())

[<Fact>]
let ``Renderer facts JSON and text`` () =
    let facts = [{ Predicate = "edge"; Terms = [Const "a"; Const "b"] }]
    use doc = Text.Json.JsonDocument.Parse(factsToJson facts None)
    Assert.Equal("edge(a, b)", doc.RootElement.GetProperty("facts").[0].GetString())
    Assert.Equal("Факты:\r\n  edge(a, b)".Replace("\r\n", Environment.NewLine),
                 factsToText facts None)

[<Fact>]
let ``Renderer text answers`` () =
    let answer : QueryAnswer =
        { Atom = { Predicate = "edge"; Terms = [Const "a"; Const "b"] }
          Bindings = ["X", Const "a"; "Y", Const "b"] }
    Assert.StartsWith("Ответы:", answersToText [answer] None)
    Assert.Equal("Нет.", answersToText [] None)

// ------------------------------------------------------------
// Тесты Cli.fs (разбор аргументов и запросов)
// ------------------------------------------------------------

open Datalog.Cli

[<Fact>]
let ``Cli parses run with json format`` () =
    match parseArgs [| "run"; "file.dl"; "-f"; "json" |] with
    | Ok opts ->
        Assert.Equal("run", opts.Command)
        Assert.Equal<string list>(["file.dl"], opts.Files)
        Assert.Equal(Json, opts.Format)
        Assert.Equal(100_000, opts.Limits.MaxFacts)
    | Error e -> Assert.True(false, e)

[<Fact>]
let ``Cli parses ask with query flag and limits`` () =
    match parseArgs [| "ask"; "f.dl"; "-q"; "?- p(X)."; "--max-facts"; "50"; "--timeout-ms"; "1000" |] with
    | Ok opts ->
        Assert.Equal("ask", opts.Command)
        Assert.Equal(Some "?- p(X).", opts.Query)
        Assert.Equal(50, opts.Limits.MaxFacts)
        Assert.Equal(1000, opts.Limits.TimeoutMs)
    | Error e -> Assert.True(false, e)

[<Fact>]
let ``Cli parses ask with positional query`` () =
    match parseArgs [| "ask"; "f.dl"; "?- p(X)." |] with
    | Ok opts -> Assert.Equal(Some "?- p(X).", opts.Query)
    | Error e -> Assert.True(false, e)

[<Fact>]
let ``Cli rejects unknown flag`` () =
    match parseArgs [| "run"; "f.dl"; "--bogus" |] with
    | Ok _ -> Assert.True(false, "expected error")
    | Error e -> Assert.Contains("неизвестный флаг", e)

[<Fact>]
let ``Cli ask without query is error`` () =
    match parseArgs [| "ask"; "f.dl" |] with
    | Ok _ -> Assert.True(false, "expected error")
    | Error e -> Assert.Contains("запрос", e)

[<Fact>]
let ``Cli parses query text with and without prefix and dot`` () =
    match parseQueryText "?- edge(X, Y)." with
    | Ok q -> Assert.Equal(1, q.Goals.Length)
    | Error e -> Assert.True(false, e)
    match parseQueryText "edge(X, Y)" with
    | Ok q -> Assert.Equal(1, q.Goals.Length)
    | Error e -> Assert.True(false, e)

[<Fact>]
let ``Cli rejects malformed query text`` () =
    match parseQueryText "edge(a, b" with
    | Ok _ -> Assert.True(false, "expected error")
    | Error _ -> ()

[<Fact>]
let ``Cli buildDatabase reports parse error kind`` () =
    match buildDatabase "edge(a, b" with
    | Error (kind, _) -> Assert.Equal("parse", kind)
    | Ok _ -> Assert.True(false, "expected parse error")

[<Fact>]
let ``Cli buildDatabase reports check error kind`` () =
    match buildDatabase "p(X, Y) :- q(X)." with
    | Error (kind, _) -> Assert.Equal("check", kind)
    | Ok _ -> Assert.True(false, "expected check error")

[<Fact>]
let ``Cli buildDatabase succeeds on valid program`` () =
    match buildDatabase "edge(a, b). path(X, Y) :- edge(X, Y)." with
    | Ok db ->
        Assert.Equal(1, db.Facts.Count)
        Assert.Equal(1, db.Rules.Length)
    | Error (kind, msg) -> Assert.True(false, $"{kind}: {msg}")

[<Fact>]
let ``Cli execute run outputs facts and exit 0`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b).")
    try
        match parseArgs [| "run"; path |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(0, code)
            Assert.Contains("edge(a, b)", out)
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli parseArgs stats flag`` () =
    match parseArgs [| "run"; "file.dl"; "--stats" |] with
    | Ok opts -> Assert.True(opts.Stats)
    | Error e -> Assert.True(false, e)

[<Fact>]
let ``Cli execute run stats text`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b). edge(b, c). path(X, Y) :- edge(X, Y).")
    try
        match parseArgs [| "run"; path; "--stats" |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(0, code)
            Assert.Contains("Статистика:", out)
            Assert.Contains("выведено 2", out)
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli execute ask stats json`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b). edge(b, c). path(X, Y) :- edge(X, Y).")
    try
        match parseArgs [| "ask"; path; "?- path(X, Y)."; "-f"; "json"; "--stats" |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(0, code)
            use doc = Text.Json.JsonDocument.Parse(out)
            let stats = doc.RootElement.GetProperty("stats")
            Assert.Equal(4, stats.GetProperty("totalFacts").GetInt32())
            Assert.Equal(2, stats.GetProperty("derivedFacts").GetInt32())
            Assert.True(stats.GetProperty("strata").GetInt32() >= 1)
            Assert.True(stats.GetProperty("iterations").GetInt32() >= 1)
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli execute run without stats has no stats field`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b).")
    try
        match parseArgs [| "run"; path; "-f"; "json" |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(0, code)
            use doc = Text.Json.JsonDocument.Parse(out)
            let mutable v = Unchecked.defaultof<Text.Json.JsonElement>
            let hasStats = doc.RootElement.TryGetProperty("stats", &v)
            Assert.False(hasStats)
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli execute ask json output`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b).")
    try
        match parseArgs [| "ask"; path; "?- edge(X, Y)."; "-f"; "json" |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(0, code)
            use doc = Text.Json.JsonDocument.Parse(out)
            Assert.True(doc.RootElement.GetProperty("ok").GetBoolean())
            Assert.Equal(1, doc.RootElement.GetProperty("answers").GetArrayLength())
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli execute ask empty answer still exit 0`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b).")
    try
        match parseArgs [| "ask"; path; "?- edge(x, y)." |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(0, code)
            Assert.Contains("Нет.", out)
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli ask unsafe negation rejected with check error exit 2`` () =
    // docs/query-safety-bug.md: `?- not edge(a, X).` — раньше тихое «Нет.»
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b). edge(b, c).")
    try
        match parseArgs [| "ask"; path; "?- not edge(a, X)." |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(2, code)
            Assert.Contains("небезопасное отрицание", out)
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli ask unsafe neq rejected with check error exit 2`` () =
    // docs/query-safety-bug.md: `?- X != Y.` — раньше выдуманное true()
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b).")
    try
        match parseArgs [| "ask"; path; "?- X != Y." |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(2, code)
            Assert.Contains("небезопасное сравнение", out)
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli ask unsafe neq with unbound Z rejected exit 2`` () =
    // docs/query-safety-bug.md: `?- edge(a, Y), Z != Y.` — раньше Z молча выбрасывалась
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b).")
    try
        match parseArgs [| "ask"; path; "?- edge(a, Y), Z != Y." |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(2, code)
            Assert.Contains("Z", out)
            Assert.Contains("не связана", out)
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli ask unsafe numeric comparison rejected exit 2`` () =
    // docs/query-safety-bug.md: `?- N < 5.` — раньше тихое «Нет.»
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "num(a, 5).")
    try
        match parseArgs [| "ask"; path; "?- N < 5." |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(2, code)
            Assert.Contains("небезопасное сравнение", out)
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli ask unsafe query json output kind check`` () =
    // JSON-вывод (то, что уходит в LLM/MCP): ok:false, kind:check —
    // вместо прежнего ok:true с выдуманным true().
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b).")
    try
        match parseArgs [| "ask"; path; "?- X != Y."; "-f"; "json" |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(2, code)
            use doc = Text.Json.JsonDocument.Parse(out)
            Assert.False(doc.RootElement.GetProperty("ok").GetBoolean())
            Assert.Equal("check", doc.RootElement.GetProperty("errors").[0].GetProperty("kind").GetString())
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli ask safe query with neq still works`` () =
    // Регресс: `?- edge(a, Y), Y != b.` по-прежнему даёт ответ.
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b). edge(a, c).")
    try
        match parseArgs [| "ask"; path; "?- edge(a, Y), Y != b." |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(0, code)
            Assert.Contains("edge(a, c)", out)
            Assert.DoesNotContain("edge(a, b)", out)
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli check valid program outputs summary and exit 0`` () =
    // check: только parse+checks, без вычисления (roadmap P1).
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b). path(X, Y) :- edge(X, Y).")
    try
        match parseArgs [| "check"; path |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(0, code)
            Assert.Contains("OK", out)
            Assert.Contains("1 фактов", out)
            Assert.Contains("1 правил", out)
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli check valid program json output`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b).")
    try
        match parseArgs [| "check"; path; "-f"; "json" |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(0, code)
            use doc = Text.Json.JsonDocument.Parse(out)
            Assert.True(doc.RootElement.GetProperty("ok").GetBoolean())
            Assert.Equal(1, doc.RootElement.GetProperty("facts").GetInt32())
            Assert.Equal(0, doc.RootElement.GetProperty("rules").GetInt32())
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli check semantic error exits 2`` () =
    // Проблема в программе (checks) → exit 2, kind=check — как у ask/run.
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "p(X, Y) :- q(X).")
    try
        match parseArgs [| "check"; path |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(2, code)
            Assert.Contains("range", out)
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli check semantic error json kind check`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "p(X) :- not q(X).")
    try
        match parseArgs [| "check"; path; "-f"; "json" |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(2, code)
            use doc = Text.Json.JsonDocument.Parse(out)
            Assert.False(doc.RootElement.GetProperty("ok").GetBoolean())
            Assert.Equal("check", doc.RootElement.GetProperty("errors").[0].GetProperty("kind").GetString())
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli check parse error exits 2`` () =
    // Битый синтаксис — это тоже проблема программы: exit 2, kind=parse.
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, .")
    try
        match parseArgs [| "check"; path |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(2, code)
            Assert.Contains("Ошибка (parse)", out)
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli check missing file is usage error exit 1`` () =
    match parseArgs [| "check" |] with
    | Ok opts ->
        let code, out = execute opts
        Assert.Equal(1, code)
        Assert.Contains("check: не задан файл", out)
    | Error e -> Assert.True(false, e)

[<Fact>]
let ``Cli execute explain ground fact exit 0`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b).")
    try
        match parseArgs [| "explain"; path; "edge(a, b)." |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(0, code)
            Assert.Contains("edge(a, b)", out)
            Assert.Contains("% факт", out)
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli execute explain derived recursive fact`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b). edge(b, c). path(X, Y) :- edge(X, Y). path(X, Z) :- path(X, Y), edge(Y, Z).")
    try
        match parseArgs [| "explain"; path; "--fact"; "path(a, c)." |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(0, code)
            Assert.Contains("path(a, c)", out)
            Assert.Contains("edge(a, b)", out)
            Assert.Contains("edge(b, c)", out)
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli execute explain fact not found exit 1`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b).")
    try
        match parseArgs [| "explain"; path; "nosuch(z)." |] with
        | Ok opts ->
            let code, _ = execute opts
            Assert.Equal(1, code)
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli execute explain fact with variables rejected`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b).")
    try
        match parseArgs [| "explain"; path; "edge(X, Y)." |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(1, code)
            Assert.Contains("переменные", out)
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)


[<Fact>]
let ``Cli explain why not shows first unreachable subgoal`` () =
    // path(a, zzz) не выводится: правило path(X,Z) :- path(X,Y), edge(Y,Z)
    // умирает на edge(b, zzz) — первый недостижимый под-цель.
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b). edge(b, c). path(X, Y) :- edge(X, Y). path(X, Z) :- path(X, Y), edge(Y, Z).")
    try
        match parseArgs [| "explain"; path; "path(a, zzz)." |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(1, code)
            Assert.Contains("почему не выводится", out)
            Assert.Contains("стоп на edge(b, zzz)", out)
            Assert.Contains("до этого истинно: path(a, b)", out)
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli explain why not json has whyNot array`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b). path(X, Y) :- edge(X, Y).")
    try
        match parseArgs [| "explain"; path; "path(a, zz)."; "-f"; "json" |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(1, code)
            use doc = Text.Json.JsonDocument.Parse(out)
            Assert.False(doc.RootElement.GetProperty("ok").GetBoolean())
            // Обратная совместимость: старая схема ошибки сохранена.
            Assert.Equal("explain", doc.RootElement.GetProperty("errors").[0].GetProperty("kind").GetString())
            // Новое: массив причин по правилам-кандидатам.
            let whyNot = doc.RootElement.GetProperty("whyNot")
            Assert.Equal(1, whyNot.GetArrayLength())
            let first = whyNot.[0]
            Assert.Equal("path(X, Y) :- edge(X, Y)", first.GetProperty("rule").GetString())
            Assert.Equal("edge(a, zz)", first.GetProperty("blocker").GetString())
            Assert.Equal("NoMatch", string (first.GetProperty("reason").GetProperty("kind")))
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli explain why not no rules says no candidates`` () =
    // Предиката нет ни в правилах, ни в фактах — причин нет вовсе.
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b).")
    try
        match parseArgs [| "explain"; path; "nosuch(z)." |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(1, code)
            Assert.Contains("правил с такой головой нет", out)
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli explain why not negation present reason`` () =
    // Отрицание — барьер: not p(a) ложно, потому что p(a) есть.
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "p(a). q(X) :- p(X), not p(a).")
    try
        match parseArgs [| "explain"; path; "q(a)." |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(1, code)
            Assert.Contains("отрицание ложно: p(a) присутствует", out)
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

[<Fact>]
let ``Cli explain json output tree structure`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b). path(X, Y) :- edge(X, Y).")
    try
        match parseArgs [| "explain"; path; "path(a, b)."; "-f"; "json" |] with
        | Ok opts ->
            let code, out = execute opts
            Assert.Equal(0, code)
            use doc = Text.Json.JsonDocument.Parse(out)
            Assert.True(doc.RootElement.GetProperty("ok").GetBoolean())
            let tree = doc.RootElement.GetProperty("tree")
            Assert.Equal("path(a, b)", tree.GetProperty("fact").GetString())
            Assert.NotNull(tree.GetProperty("rule").GetString())
        | Error e -> Assert.True(false, e)
    finally
        IO.File.Delete(path)

// ------------------------------------------------------------
// Semi-naive: инварианты и производительность
// ------------------------------------------------------------

[<Fact>]
let ``Semi-naive model equals naive model on chain closure`` () =
    // Цепочка a->b->c->d->e + транзитивное замыкание (рекурсия, дельта-цикл).
    let prog = "edge(a, b). edge(b, c). edge(c, d). edge(d, e). path(X, Y) :- edge(X, Y). path(X, Z) :- path(X, Y), edge(Y, Z)."
    let db =
        match Datalog.Cli.buildDatabase prog with
        | Ok db -> db
        | Error (k, m) -> failwith $"{k}: {m}"
    let limits = { MaxFacts = 100000; MaxIterations = 10000; TimeoutMs = 10000 }
    match materialize db limits, materializeNaiveForTests db limits with
    | Ok semi, Ok naive -> Assert.True((semi = naive), $"semi-naive и naive модели различаются")
    | Ok _, Error e -> failwith $"naive упал: {e}"
    | Error e, _ -> failwith $"semi-naive упал: {e}"

[<Fact>]
let ``Semi-naive model equals naive model on stratified negation`` () =
    // Несколько стратов + отрицание + сравнения чисел.
    let prog = """
node(a). node(b). node(c). node(d).
edge(a, b). edge(b, c).
reach(X, Y) :- edge(X, Y).
reach(X, Z) :- reach(X, Y), edge(Y, Z).
unreachable(X, Y) :- node(X), node(Y), not reach(X, Y), X != Y.
"""
    let db =
        match Datalog.Cli.buildDatabase prog with
        | Ok db -> db
        | Error (k, m) -> failwith $"{k}: {m}"
    let limits = { MaxFacts = 100000; MaxIterations = 10000; TimeoutMs = 10000 }
    match materialize db limits, materializeNaiveForTests db limits with
    | Ok semi, Ok naive -> Assert.True((semi = naive), "semi-naive и naive модели различаются (страты/отрицание)")
    | Ok _, Error e -> failwith $"naive упал: {e}"
    | Error e, _ -> failwith $"semi-naive упал: {e}"

[<Fact>]
let ``Semi-naive model equals naive model on all examples`` () =
    // Инвариант на всех examples/*.dl — главный критерий приёмки (см.
    // docs/seminaive-evaluator.md §6).
    let root = IO.Path.Combine(__SOURCE_DIRECTORY__, "..")
    let limits = { MaxFacts = 100000; MaxIterations = 10000; TimeoutMs = 10000 }
    for file in IO.Directory.GetFiles(IO.Path.Combine(root, "examples"), "*.dl") do
        let fileName = IO.Path.GetFileName file
        // unsafe.dl — СОЗНАННО ошибочная программа (проверки должны отклонить):
        // для неё материализация невозможна в принципе, инвариант неприменим.
        // disjunction-with-not.dl — тест на ошибку парсера (отрицание в дизъюнкте).
        if fileName <> "unsafe.dl" && fileName <> "disjunction-with-not.dl" then
            let source = IO.File.ReadAllText file
            let db =
                match Datalog.Cli.buildDatabaseIn (Some (IO.Path.GetDirectoryName file)) source with
                | Ok db -> db
                | Error (k, m) -> failwith $"{IO.Path.GetFileName file}: {k}: {m}"
            match materialize db limits, materializeNaiveForTests db limits with
            | Ok semi, Ok naive ->
                Assert.True((semi = naive), $"{IO.Path.GetFileName file}: semi-naive != naive")
            | Ok _, Error e -> failwith $"{IO.Path.GetFileName file}: naive упал: {e}"
            | Error e, _ -> failwith $"{IO.Path.GetFileName file}: semi-naive упал: {e}"

[<Fact>]
let ``Reorder puts selective goal first in single Pos segment`` () =
    // p(X, Y) :- big(X, Y), rare(Y). — rare маленький и НЕ связан ничем,
    // big большой; жадный выбор по boundArgs: оба 0 → селективность:
    // rare (1 факт) раньше big (2 факта).
    let db = dbOf "rare(y). big(x1, y). big(x2, y)."
    let r = match parseStatement "p(X, Y) :- big(X, Y), rare(Y)." with Ok (RuleStmt r) -> r | _ -> failwith "rule"
    let body, _ = reorderBodyForTests db r.Body
    match body with
    | [ Pos a1; Pos a2 ] ->
        Assert.Equal("rare", a1.Predicate)
        Assert.Equal("big", a2.Predicate)
    | _ -> Assert.True(false, sprintf "unexpected: %A" body)

[<Fact>]
let ``Reorder prefers goal with more bound arguments`` () =
    // q(X) :- big(X, _), key(X). — после выбора key(X) (селективнее) у
    // big(X, _) появляется связанный аргумент X; но key связан ничем, big
    // тоже — тай-брейк по числу фактов: key (1) раньше big (3).
    let db = dbOf "key(a). key(b). big(a, 1). big(a, 2). big(b, 3)."
    let r = match parseStatement "q(X) :- big(X, _), key(X)." with Ok (RuleStmt r) -> r | _ -> failwith "rule"
    let body, _ = reorderBodyForTests db r.Body
    match body with
    | [ Pos a1; Pos a2 ] ->
        Assert.Equal("key", a1.Predicate)
        Assert.Equal("big", a2.Predicate)
    | _ -> Assert.True(false, sprintf "unexpected: %A" body)

[<Fact>]
let ``Reorder bound args dominate fact count`` () =
    // q(X) :- key(X), huge(Y). — huge(X) имеет 0 связанных аргументов и
    // 1 факт; key(X) — 0 связанных аргументов и 3 факта: оба начинают с
    // нуля, жадный берёт key (меньше фактов), затем huge получает X
    // связанным → huge вычисляется вторым всё равно. Проверяем лишь то,
    // что первый выбор — key, и что key первым не приписывается huge-фактов.
    let db = dbOf "key(a). key(b). key(c). huge(z)."
    let r = match parseStatement "q(X) :- huge(Y), key(X)." with Ok (RuleStmt r) -> r | _ -> failwith "rule"
    let body, _ = reorderBodyForTests db r.Body
    match body with
    | [ Pos a1; Pos a2 ] ->
        Assert.Equal("huge", a1.Predicate)   // селективность: 1 факт < 3
        Assert.Equal("key", a2.Predicate)
    | _ -> Assert.True(false, sprintf "unexpected: %A" body)

[<Fact>]
let ``Reorder keeps barriers in place and order`` () =
    // Барьер (not) между Pos-целями держит позицию: [Pos, Pos, Neg, Pos, Pos].
    let db = dbOf "a(1). a(2). b(1). c(2). d(1). d(2)."
    let r =
        match parseStatement "p(X, Y) :- b(X), a(Y), not c(X), d(X), a(Y)." with
        | Ok (RuleStmt r) -> r
        | _ -> failwith "rule"
    let body, _ = reorderBodyForTests db r.Body
    // not c(X) обязан остаться третьим литералом (между сегментами).
    match body with
    | [ Pos _; Pos _; Neg _; Pos _; Pos _ ] -> ()
    | _ -> Assert.True(false, sprintf "barrier moved: %A" body)

[<Fact>]
let ``Reorder is stable when priorities tie`` () =
    // Одинаковые приоритеты (одинаковое число фактов, 0 связанных) —
    // порядок не меняется (тай-брейк — исходная позиция).
    let db = dbOf "a(1). b(1)."
    let r = match parseStatement "p(X, Y) :- a(X), b(Y)." with Ok (RuleStmt r) -> r | _ -> failwith "rule"
    let body, _ = reorderBodyForTests db r.Body
    match body with
    | [ Pos a1; Pos a2 ] ->
        Assert.Equal("a", a1.Predicate)
        Assert.Equal("b", a2.Predicate)
    | _ -> Assert.True(false, sprintf "unexpected: %A" body)

[<Fact>]
let ``Reorder constant args count as bound`` () =
    // p(X) :- big(X, k), key(X). — big(X, k) имеет 1 связанный аргумент (k),
    // key(X) — 0. Жадный выбор: big первым (вес 1000 за связанный аргумент),
    // key — вторым.
    let db = dbOf "key(a). key(b). big(a, k). big(b, k)."
    let r = match parseStatement "p(X) :- big(X, k), key(X)." with Ok (RuleStmt r) -> r | _ -> failwith "rule"
    let body, _ = reorderBodyForTests db r.Body
    match body with
    | [ Pos a1; Pos a2 ] ->
        Assert.Equal("big", a1.Predicate)
        Assert.Equal("key", a2.Predicate)
    | _ -> Assert.True(false, sprintf "unexpected: %A" body)

[<Fact>]
let ``Reorder preserves model on single segment`` () =
    // Инвариант: перестановка Pos-целей не меняет выведенные факты.
    let prog = "big(x1, y). big(x2, y). rare(y). p(X, Y) :- big(X, Y), rare(Y)."
    let db = dbOf prog
    let limits = { MaxFacts = 100000; MaxIterations = 10000; TimeoutMs = 10000 }
    match materialize db limits, materializeNaiveForTests db limits with
    | Ok semi, Ok naive -> Assert.True((semi = naive), "reorder изменил модель")
    | Ok _, Error e -> failwith $"naive упал: {e}"
    | Error e, _ -> failwith $"semi упал: {e}"

[<Fact>]
let ``Reorder preserves model on query answers`` () =
    // Инвариант: reorder целей запроса не меняет множество ответов.
    let prog = "edge(a, b). edge(b, c). node(a). node(b). node(c). path(X, Y) :- edge(X, Y). path(X, Z) :- path(X, Y), edge(Y, Z)."
    let db = dbOf prog
    let answers = askTexts db "?- path(a, Y), node(Y), Y != b."
    Assert.Contains("path(a, c)", answers)
    Assert.Equal(1, answers.Length)

[<Fact>]
let ``Reorder segments on both sides of barrier reorder independently`` () =
    // Два Pos-сегмента вокруг барьера: каждый переставляется независимо,
    // связанность из первого сегмента переходит во второй.
    let db = dbOf "a(1). a(2). a(3). b(1). c(2). d(1). e(1)."
    let r =
        match parseStatement "p(X, Y) :- a(Y), b(X), not c(X), e(X), a(Y)." with
        | Ok (RuleStmt r) -> r
        | _ -> failwith "rule"
    let body, _ = reorderBodyForTests db r.Body
    // not c(X) обязан остаться третьим литералом; в первом сегменте b (1 факт)
    // раньше a (3 факта).
    match body with
    | [ Pos b'; Pos _; Neg _; Pos _; Pos _ ] when b'.Predicate = "b" -> ()
    | _ -> Assert.True(false, sprintf "unexpected: %A" body)

[<Fact>]
let ``Semi-naive chain of 500 edges completes within limits`` () =
    // Перф-тест: цепочка из 500 рёбер (~125750 фактов path).
    // После оптимизации памяти (мутабельные HashSet/Index вместо immutable
    // Set/Map) 500K-фактовая модель вычисляется без OOM; полмиллиона фактов
    // (N=1000) упирается уже в ЦЕЛОСТНУЮ стоимость join (~5e8 унификаций
    // подстановок), а не в память — поэтому порог консервативен.
    // Semi-naive делает работу пропорциональной |модель| x |edge|, а наивный — O(n^3).
    let n = 500
    let sb = Text.StringBuilder()
    for i in 0 .. n - 1 do
        sb.Append($"edge(n{i}, n{i + 1}). ") |> ignore
    sb.Append("path(X, Y) :- edge(X, Y). path(X, Z) :- path(X, Y), edge(Y, Z).") |> ignore
    let db =
        match Datalog.Cli.buildDatabase (sb.ToString()) with
        | Ok db -> db
        | Error (k, m) -> failwith $"{k}: {m}"
    let limits = { MaxFacts = 200000; MaxIterations = 100000; TimeoutMs = 60000 }
    let sw = Diagnostics.Stopwatch.StartNew()
    match materialize db limits with
    | Error e -> failwith $"semi-naive упал на цепочке {n}: {e}"
    | Ok model ->
        sw.Stop()
        // path-фактов: n*(n+1)/2; плюс n рёбер edge.
        Assert.True(model.Count >= n * (n + 1) / 2 + n, $"модель неполна: {model.Count}")
        Assert.True(sw.ElapsedMilliseconds < 30000L, $"слишком медленно: {sw.ElapsedMilliseconds} мс")

// ------------------------------------------------------------
// Тесты агрегатов count / sum
// ------------------------------------------------------------

[<Fact>]
let ``Parser parses count aggregate`` () =
    match parseStatement "deg(N) :- count(edge(X, Y), N)." with
    | Ok (RuleStmt r) ->
        let expected =
            Count ({ Predicate = "edge"; Terms = [Var "X"; Var "Y"] }, Var "N")
        match r.Body with
        | [agg] -> Assert.Equal<Lit>(expected, agg)
        | body -> Assert.True(false, $"ожидался один литерал, получено {body.Length}")
    | _ -> Assert.True(false, "ожидалось правило")

[<Fact>]
let ``Parser parses sum aggregate`` () =
    match parseStatement "t(S) :- sum(item(I, V), V, S)." with
    | Ok (RuleStmt r) ->
        let expected =
            Sum ({ Predicate = "item"; Terms = [Var "I"; Var "V"] }, Var "V", Var "S")
        match r.Body with
        | [agg] -> Assert.Equal<Lit>(expected, agg)
        | body -> Assert.True(false, $"ожидался один литерал, получено {body.Length}")
    | _ -> Assert.True(false, "ожидалось правило")

[<Fact>]
let ``Count counts matching facts`` () =
    let db = dbOf "item(a, 1). item(b, 2). item(c, 3).\ntotal(N) :- count(item(_, _), N)."
    Assert.Equal<string list>(["total(3)"], askTexts db "?- total(N).")

[<Fact>]
let ``Count with grouping variables`` () =
    let db2 = dbOf "edge(a, b). edge(a, c). edge(b, d).\noutdeg(X, N) :- edge(X, _), count(edge(X, _), N)."
    Assert.Equal<string list>(["outdeg(a, 2)"], askTexts db2 "?- outdeg(a, N).")
    Assert.Equal<string list>(["outdeg(b, 1)"], askTexts db2 "?- outdeg(b, N).")

[<Fact>]
let ``Grouped aggregates over large relation use column index and stay correct`` () =
    // > 32 фактов: агрегат берёт кандидатов из колоночного индекса по связанной колонке.
    // g0..g9 по 1..10 фактов (значения 1..k), g10 — ключ без фактов (пустая группа).
    let facts =
        [ for g in 0 .. 9 do
            for v in 1 .. g + 1 -> $"m(g{g}, {v})." ]
        |> String.concat " "
    let keys = [ for g in 0 .. 10 -> $"key(g{g})." ] |> String.concat " "
    let rules =
        "c(G, N) :- key(G), count(m(G, _), N). s(G, S) :- key(G), sum(m(G, V), V, S). " +
        "lo(G, M) :- key(G), min(m(G, V), V, M). hi(G, M) :- key(G), max(m(G, V), V, M)."
    let db = dbOf (facts + " " + keys + " " + rules)
    Assert.Equal<string list>(["c(g6, 7)"], askTexts db "?- c(g6, N).")
    Assert.Equal<string list>(["s(g9, 55)"], askTexts db "?- s(g9, S).")
    Assert.Equal<string list>(["lo(g4, 1)"], askTexts db "?- lo(g4, M).")
    Assert.Equal<string list>(["hi(g4, 5)"], askTexts db "?- hi(g4, M).")
    // пустая группа: count = 0, sum = 0, min/max — ложь
    Assert.Equal<string list>(["c(g10, 0)"], askTexts db "?- c(g10, N).")
    Assert.Equal<string list>(["s(g10, 0)"], askTexts db "?- s(g10, S).")
    Assert.Empty(askTexts db "?- lo(g10, M).")
    Assert.Empty(askTexts db "?- hi(g10, M).")

[<Fact>]
let ``Sum sums numeric column`` () =
    let db = dbOf "item(a, 1). item(b, 2). item(c, 3). grand(N) :- sum(item(_, V), V, N)."
    Assert.Equal<string list>(["grand(6)"], askTexts db "?- grand(N).")

[<Fact>]
let ``Sum on empty group yields zero`` () =
    let db = dbOf "empty(N) :- sum(noitems(_, V), V, N)."
    Assert.Equal<string list>(["empty(0)"], askTexts db "?- empty(N).")

[<Fact>]
let ``Sum on non-numeric column is false`` () =
    let db = dbOf "s(x). bad(N) :- sum(s(V), V, N)."
    Assert.Empty(askTexts db "?- bad(N).")

[<Fact>]
let ``Aggregate result can filter with integer`` () =
    // count(p(_), 2) как фильтр в запросе: ответы только при ровно 2 фактах.
    let db = dbOf "p(a). p(b). q(a). q(b). q(c)."
    Assert.Equal<string list>(["p(a)"; "p(b)"], askTexts db "?- p(X), count(p(_), 2).")
    Assert.Empty(askTexts db "?- q(X), count(q(_), 2).")   // фактов q — 3, фильтр не проходит

[<Fact>]
let ``Count stratification rejects recursion through aggregate`` () =
    let db = dbOf "p(a). q(X) :- p(X). q(X) :- count(q(Y), X)."
    match materialize db Limits.Default with
    | Error (NotStratifiable _) -> ()   // ожидаемо: цикл через агрегат
    | Error e -> Assert.True(false, $"ожидалась NotStratifiable, получено {e}")
    | Ok _ -> Assert.True(false, "ожидалась ошибка NotStratifiable, но модель вычислилась")

[<Fact>]
let ``Sum column must be in template`` () =
    let program = "p(a, 5). q(X) :- sum(p(Y, N), M, X)."
    match parseProgram program with
    | Ok stmts ->
        let db = stmts |> List.fold (fun db s -> match s with Fact a -> addFact db a | RuleStmt r -> addRule db r | _ -> db) Database.Empty
        let errors = checkProgram db.Rules (db.Facts |> Set.toList)
        Assert.True(errors.Length > 0, "ожидалась ошибка checkProgram: колонка sum вне шаблона")
    | Error e -> Assert.True(false, $"не ожидалась ошибка парсинга: {e}")

// ------------------------------------------------------------ 
// Тесты агрегатов min / max / avg
// ------------------------------------------------------------

[<Fact>]
let ``Parser parses min max avg aggregates`` () =
    match parseProgram "t(M) :- min(item(I, V), V, M). u(M) :- max(item(I, V), V, M). w(M) :- avg(item(I, V), V, M)." with
    | Ok [RuleStmt r1; RuleStmt r2; RuleStmt r3] ->
        let item = { Predicate = "item"; Terms = [Var "I"; Var "V"] }
        Assert.Equal<Lit>(Min (item, Var "V", Var "M"), List.item 0 r1.Body)
        Assert.Equal<Lit>(Max (item, Var "V", Var "M"), List.item 0 r2.Body)
        Assert.Equal<Lit>(Avg (item, Var "V", Var "M"), List.item 0 r3.Body)
    | other -> Assert.True(false, sprintf "unexpected: %A" other)

[<Fact>]
let ``Min returns minimum of numeric column`` () =
    let db = dbOf "item(a, 5). item(b, 2). item(c, 9). cheapest(P) :- min(item(_, V), V, P)."
    Assert.Equal<string list>(["cheapest(2)"], askTexts db "?- cheapest(P).")

[<Fact>]
let ``Max returns maximum of numeric column`` () =
    let db = dbOf "item(a, 5). item(b, 2). item(c, 9). priciest(P) :- max(item(_, V), V, P)."
    Assert.Equal<string list>(["priciest(9)"], askTexts db "?- priciest(P).")

[<Fact>]
let ``Min and max with grouping variables`` () =
    // Группировка через связанную переменную шаблона: min/max по каждому ключу.
    let db = dbOf "score(a, 3). score(a, 7). score(b, 4). score(b, 2). lo(K, V) :- score(K, _), min(score(K, W), W, V). hi(K, V) :- score(K, _), max(score(K, W), W, V)."
    Assert.Equal<string list>(["lo(a, 3)"; "lo(b, 2)"], askTexts db "?- lo(K, V).")
    Assert.Equal<string list>(["hi(a, 7)"; "hi(b, 4)"], askTexts db "?- hi(K, V).")

[<Fact>]
let ``Min and max on empty group are false`` () =
    // Пустая группа: у суммы есть нейтральный элемент (0), у min/max — нет.
    let db = dbOf "none(M) :- min(nopred(_, V), V, M). none2(M) :- max(nopred(_, V), V, M). none3(M) :- avg(nopred(_, V), V, M)."
    Assert.Empty(askTexts db "?- none(M).")
    Assert.Empty(askTexts db "?- none2(M).")
    Assert.Empty(askTexts db "?- none3(M).")

[<Fact>]
let ``Min and max on non-numeric column are false`` () =
    let db = dbOf "s(x). bad(M) :- min(s(V), V, M). bad2(M) :- max(s(V), V, M). bad3(M) :- avg(s(V), V, M)."
    Assert.Empty(askTexts db "?- bad(M).")
    Assert.Empty(askTexts db "?- bad2(M).")
    Assert.Empty(askTexts db "?- bad3(M).")

[<Fact>]
let ``Avg exact division works`` () =
    let db = dbOf "item(a, 4). item(b, 6). mid(P) :- avg(item(_, V), V, P)."
    Assert.Equal<string list>(["mid(5)"], askTexts db "?- mid(P).")

[<Fact>]
let ``Avg non-exact division is false`` () =
    // Модель целочисленная: 5/2 — не нацело → литерал ложен, без округления.
    let db = dbOf "item(a, 3). item(b, 2). mid(P) :- avg(item(_, V), V, P)."
    Assert.Empty(askTexts db "?- mid(P).")

[<Fact>]
let ``Avg with grouping variables`` () =
    // NB: avg/min/max — зарезервированные слова в телах, поэтому предикат
    // головы и цели запроса не должен называться avg — берём avgScore.
    // Группа a: (3+7)/2 = 5; группа b: один факт 4 → 4.
    let db = dbOf "score(a, 3). score(a, 7). score(b, 4). avgScore(K, V) :- score(K, _), avg(score(K, W), W, V)."
    Assert.Equal<string list>(["avgScore(a, 5)"; "avgScore(b, 4)"], askTexts db "?- avgScore(K, V).")

[<Fact>]
let ``Min max avg aggregate result can filter with integer`` () =
    // Int-результат — фильтр: только группы с ровно заданным min/max/avg.
    let db = dbOf "score(a, 3). score(a, 7). score(b, 4). score(b, 2). hasMin2(K) :- score(K, _), min(score(K, W), W, 2). hasMax7(K) :- score(K, _), max(score(K, W), W, 7). hasAvg5(K) :- score(K, _), avg(score(K, W), W, 5)."
    Assert.Equal<string list>(["hasMin2(b)"], askTexts db "?- hasMin2(K).")
    Assert.Equal<string list>(["hasMax7(a)"], askTexts db "?- hasMax7(K).")
    Assert.Equal<string list>(["hasAvg5(a)"], askTexts db "?- hasAvg5(K).")

[<Fact>]
let ``Min max stratification rejects recursion through aggregate`` () =
    // Рекурсия через min/max запрещена так же, как через count/sum.
    let db = dbOf "p(a, 1). q(X) :- p(X, _). q(X) :- min(q(Y, V), V, X)."
    match materialize db Limits.Default with
    | Error (NotStratifiable _) -> ()   // ожидаемо: цикл через агрегат
    | Error e -> Assert.True(false, $"ожидалась NotStratifiable, получено {e}")
    | Ok _ -> Assert.True(false, "ожидалась ошибка NotStratifiable, но модель вычислилась")

// ------------------------------------------------------------
// Тесты сравнения строк в < > <= >=
// ------------------------------------------------------------

[<Fact>]
let ``String comparisons are lexicographic`` () =
    // "abc" < "abd", "b" > "a" — ordinal-порядок без культуры.
    let db = dbOf "s(\"abc\"). s(\"abd\"). s(\"b\"). lt(X, Y) :- s(X), s(Y), X < Y. gt(X, Y) :- s(X), s(Y), X > Y."
    Assert.Equal<string list>(
        ["lt(\"abc\", \"abd\")"; "lt(\"abc\", \"b\")"; "lt(\"abd\", \"b\")"],
        askTexts db "?- lt(X, Y).")
    Assert.Equal<string list>(
        ["gt(\"abd\", \"abc\")"; "gt(\"b\", \"abc\")"; "gt(\"b\", \"abd\")"],
        askTexts db "?- gt(X, Y).")

[<Fact>]
let ``String le ge comparisons`` () =
    let db = dbOf "s(\"abc\"). s(\"abd\"). le(X, Y) :- s(X), s(Y), X <= Y. ge(X, Y) :- s(X), s(Y), X >= Y."
    Assert.Equal<string list>(
        ["le(\"abc\", \"abc\")"; "le(\"abc\", \"abd\")"; "le(\"abd\", \"abd\")"],
        askTexts db "?- le(X, Y).")
    Assert.Equal<string list>(
        ["ge(\"abc\", \"abc\")"; "ge(\"abd\", \"abc\")"; "ge(\"abd\", \"abd\")"],
        askTexts db "?- ge(X, Y).")

[<Fact>]
let ``String vs int comparison is false`` () =
    // Разнотипные операнды — литерал ложен (fail-closed): строка "x" не 5.
    let db = dbOf "mixed(b, \"x\"). bad(X) :- mixed(X, V), V < 5."
    Assert.Empty(askTexts db "?- bad(X).")

[<Fact>]
let ``String comparison with constant rhs`` () =
    // "ann" < "b" — истинно (a < b); "carol" < "b" — ложь (c > b).
    let db = dbOf "name(alice, \"ann\"). name(bob, \"carol\"). early(N) :- name(N, S), S < \"b\"."
    Assert.Equal<string list>(["early(alice)"], askTexts db "?- early(N).")

[<Fact>]
let ``Int comparisons still work after string extension`` () =
    // Регресс: численные сравнения не изменились.
    let db = dbOf "n(a, 3). n(b, 7). big(X) :- n(X, V), V > 5. small(X) :- n(X, V), V <= 3."
    Assert.Equal<string list>(["big(b)"], askTexts db "?- big(X).")
    Assert.Equal<string list>(["small(a)"], askTexts db "?- small(X).")

// ------------------------------------------------------------
// Тесты 0-арных (пропозициональных) предикатов — roadmap B2
// ------------------------------------------------------------

[<Fact>]
let ``Parser parses parenthesized zero-arity atom`` () =
    // Скобочная форма flag() эквивалентна flag — арность 0 была и раньше.
    match parseStatement "flag()." with
    | Ok (Fact a) ->
        Assert.Equal("flag", a.Predicate)
        Assert.Empty(a.Terms)
        Assert.Equal("flag", a.ToString())   // рендер без "()" (Ast)
    | Ok other -> Assert.True(false, $"ожидался Fact, получено {other}")
    | Error e -> Assert.True(false, $"не ожидалась ошибка парсинга: {e}")

[<Fact>]
let ``Parser parses bare zero-arity fact`` () =
    match parseStatement "rain." with
    | Ok (Fact a) ->
        Assert.Equal("rain", a.Predicate)
        Assert.Empty(a.Terms)
    | Ok other -> Assert.True(false, $"ожидался Fact, получено {other}")
    | Error e -> Assert.True(false, $"не ожидалась ошибка парсинга: {e}")

[<Fact>]
let ``Parser parses rule with zero-arity head and body`` () =
    // Исходное наблюдение B2: раньше — «ожидалась '(' после имени предиката».
    match parseStatement "go :- flag, rain." with
    | Ok (RuleStmt r) ->
        Assert.Equal("go", r.Head.Predicate)
        Assert.Empty(r.Head.Terms)
        match r.Body with
        | [Pos a; Pos b] -> Assert.Equal("flag", a.Predicate); Assert.Equal("rain", b.Predicate)
        | other -> Assert.True(false, $"ожидалось тело из 2 Pos, получено {other}")
    | Ok other -> Assert.True(false, $"ожидался RuleStmt, получено {other}")
    | Error e -> Assert.True(false, $"не ожидалась ошибка парсинга: {e}")

[<Fact>]
let ``Parser parses zero-arity in negation and query`` () =
    // a :- not b. и ?- flag. — прежние тупики из демонстратора depcycle.
    match parseStatement "a :- not b." with
    | Ok (RuleStmt r) ->
        match r.Body with
        | [Neg a] -> Assert.Equal("b", a.Predicate)
        | other -> Assert.True(false, $"ожидалось [Neg], получено {other}")
    | Ok other -> Assert.True(false, $"ожидался RuleStmt, получено {other}")
    | Error e -> Assert.True(false, $"не ожидалась ошибка парсинга: {e}")
    match parseStatement "?- flag." with
    | Ok (QueryStmt q) ->
        match q.Goals with
        | [Pos a] -> Assert.Empty(a.Terms)
        | other -> Assert.True(false, $"ожидалась одна цель Pos, получено {other}")
    | Ok other -> Assert.True(false, $"ожидался QueryStmt, получено {other}")
    | Error e -> Assert.True(false, $"не ожидалась ошибка парсинга: {e}")

// ------------------------------------------------------------
// Тесты integrity constraints (безголовые «:- тело.»)
// ------------------------------------------------------------

[<Fact>]
let ``Zero-arity model derives flags through rules and negation`` () =
    // Полный цикл: факты-флаги → правила (вкл. not и цепочку) → модель.
    let db = dbOf "flag. rain. go :- flag, rain. nogo :- flag, not rain. chain :- go."
    match materialize db Limits.Default with
    | Error e -> Assert.True(false, $"не ожидалась ошибка: {e}")
    | Ok facts ->
        Assert.True(Set.contains { Predicate = "go"; Terms = [] } facts, "go должен быть выведен")
        Assert.True(Set.contains { Predicate = "chain"; Terms = [] } facts, "chain должен быть выведен")
        Assert.False(Set.contains { Predicate = "nogo"; Terms = [] } facts, "nogo (not rain) не должен быть выведен")

[<Fact>]
let ``Zero-arity atom equals parenthesized form`` () =
    // `flag.` и `flag().` — один и тот же факт (арность 0 в обеих формах).
    let db = dbOf "flag. flag(). go :- flag."
    match materialize db Limits.Default with
    | Error e -> Assert.True(false, $"не ожидалась ошибка: {e}")
    | Ok facts ->
        let flags = facts |> Seq.filter (fun a -> a.Predicate = "flag") |> Seq.toList
        Assert.Equal(1, flags.Length)   // Set дедуплицирует — одна запись
        Assert.Equal<string list>(["go"], askTexts db "?- go.")

[<Fact>]
let ``Zero-arity count aggregate`` () =
    // count(flag, N) с 0-арным шаблоном: один флаг → N = 1; нет фактов → 0.
    let db = dbOf "flag. cnt(N) :- count(flag, N). zero(N) :- count(absent, N)."
    Assert.Equal<string list>(["cnt(1)"], askTexts db "?- cnt(N).")
    Assert.Equal<string list>(["zero(0)"], askTexts db "?- zero(N).")

[<Fact>]
let ``Constant comparison in body is not zero-arity atom`` () =
    // Регресс pLit: `a = b` обязано остаться Eq(Const, Const) — ложь.
    // Раньше это работало лишь потому, что pAtom падал без '('.
    let db = dbOf "a. b. bad :- a = b."
    Assert.Empty(askTexts db "?- bad.")

[<Fact>]
let ``Query goal that is bare constant stays atom not comparison`` () =
    // ?- flag. — цель-атом арности 0; ответ выводится без привязок.
    let db = dbOf "flag. go :- flag."
    Assert.Equal<string list>(["go"], askTexts db "?- go.")
    Assert.Empty(askTexts db "?- noop.")

[<Fact>]
let ``Zero-arity works in explain and constraints`` () =
    // Констрейнт над флагом: свидетель — заземлённое тело [bad].
    let db = dbOf "flag. bad :- flag. :- bad."
    match materialize db Limits.Default with
    | Error e -> Assert.True(false, $"не ожидалась ошибка: {e}")
    | Ok facts ->
        let v = checkConstraints db facts
        Assert.Equal(1, v.Length)
        Assert.Equal<string list>(["bad"], v.[0].Witnesses.[0] |> List.map string)

[<Fact>]
let ``Parser parses constraint statement`` () =
    match parseStatement ":- edge(a, b), not reach(b, a)." with
    | Ok (Constraint (body, limit)) ->
        Assert.Equal(0, limit)  // :- означает limit 0
        Assert.Equal(2, body.Length)
        match body with
        | [Pos a; Neg _] -> Assert.Equal("edge", a.Predicate)
        | other -> Assert.True(false, $"ожидался [Pos; Neg], получено {other}")
    | Ok other -> Assert.True(false, $"ожидался Constraint, получено {other}")
    | Error e -> Assert.True(false, $"не ожидалась ошибка парсинга: {e}")

[<Fact>]
let ``Constraint body must not be empty`` () =
    match parseStatement ":- ." with
    | Error _ -> ()   // пустое тело — ошибка
    | Ok _ -> Assert.True(false, "ожидалась ошибка парсинга пустого констрейнта")

[<Fact>]
let ``Constraint satisfied when body false`` () =
    // not reach(a, a) при отсутствии reach-фактов — тело констрейнта ложно → соблюдён.
    let db = dbOf "edge(a, b). reach(X, Y) :- edge(X, Y). reach(X, Z) :- reach(X, Y), edge(Y, Z). :- reach(a, a)."
    match materialize db Limits.Default with
    | Error e -> Assert.True(false, $"не ожидалась ошибка: {e}")
    | Ok facts ->
        Assert.Empty(checkConstraints db facts)

[<Fact>]
let ``Constraint violated when body true`` () =
    // Цикл в графе → reach(a, a) выводится → констрейнт нарушен.
    let db = dbOf "edge(a, b). edge(b, a). reach(X, Y) :- edge(X, Y). reach(X, Z) :- reach(X, Y), edge(Y, Z). :- reach(a, a)."
    match materialize db Limits.Default with
    | Error e -> Assert.True(false, $"не ожидалась ошибка: {e}")
    | Ok facts ->
        let violations = checkConstraints db facts
        Assert.Equal(1, violations.Length)
        // Свидетели — заземлённые тела: reach(a, a) без переменных.
        Assert.Equal("reach(a, a)", violations.[0].Witnesses.[0].[0].ToString())

[<Fact>]
let ``Constraint violation reports grounded witness`` () =
    // Переменные в теле констрейнта тоже допустимы (связываются Pos-литералами):
    // «никто не может быть родителем самого себя» — свидетель ground-подстановкой.
    let db = dbOf "parent(alice, bob). parent(bob, carol). parent(carol, alice). parent(alice, alice). :- parent(X, X)."
    match materialize db Limits.Default with
    | Error e -> Assert.True(false, $"не ожидалась ошибка: {e}")
    | Ok facts ->
        let violations = checkConstraints db facts
        Assert.Equal(1, violations.Length)
        Assert.Equal("parent(alice, alice)", violations.[0].Witnesses.[0].[0].ToString())

[<Fact>]
let ``Unsafe constraint is check error`` () =
    // not с несвязанной переменной в констрейнте — ошибка checkProgram (safety).
    let program = "p(a). :- not q(X)."
    match parseProgram program with
    | Ok stmts ->
        let db = stmts |> List.fold (fun db s -> match s with Fact a -> addFact db a | Constraint (b, limit) -> addConstraint db b limit | _ -> db) Database.Empty
        let errors = checkProgramWithConstraints db.Rules (db.Facts |> Set.toList) db.Constraints
        Assert.True(errors.Length > 0, "ожидалась ошибка checkProgram: небезопасный констрейнт")
    | Error e -> Assert.True(false, $"не ожидалась ошибка парсинга: {e}")

// ------------------------------------------------------------
// Тесты Mcp.fs (JSON-RPC поверх stdio)
// ------------------------------------------------------------

open Datalog.Mcp

let private parseJson (s: string) = Text.Json.JsonDocument.Parse(s).RootElement

[<Fact>]
let ``Mcp initialize responds with serverInfo`` () =
    let _, resp = handleMessageText (initialState ()) """{"jsonrpc":"2.0","id":1,"method":"initialize"}"""
    match resp with
    | Some r ->
        let root = parseJson r
        Assert.Equal("2.0", root.GetProperty("jsonrpc").GetString())
        Assert.Equal(1, root.GetProperty("id").GetInt32())
        let result = root.GetProperty("result")
        Assert.Equal("datalog", result.GetProperty("serverInfo").GetProperty("name").GetString())
        Assert.True(result.TryGetProperty("capabilities") |> fst)
    | None -> Assert.True(false, "expected response")

[<Fact>]
let ``Mcp tools list returns seven tools`` () =
    let _, resp = handleMessageText (initialState ()) """{"jsonrpc":"2.0","id":2,"method":"tools/list"}"""
    match resp with
    | Some r ->
        let tools = (parseJson r).GetProperty("result").GetProperty("tools")
        Assert.Equal(7, tools.GetArrayLength())
        let names = [ for t in tools.EnumerateArray() -> t.GetProperty("name").GetString() ]
        Assert.Contains("datalog_schema", names)
        Assert.Contains("datalog_check", names)
        Assert.Contains("datalog_explain", names)
        Assert.Contains("datalog_validate", names)
    | None -> Assert.True(false, "expected response")

[<Fact>]
let ``Mcp notification gets no response`` () =
    let _, resp = handleMessageText (initialState ()) """{"jsonrpc":"2.0","method":"notifications/initialized"}"""
    Assert.True(resp.IsNone)

[<Fact>]
let ``Mcp unknown method returns error -32601`` () =
    let _, resp = handleMessageText (initialState ()) """{"jsonrpc":"2.0","id":3,"method":"bogus"}"""
    match resp with
    | Some r ->
        let root = parseJson r
        Assert.Equal(-32601, root.GetProperty("error").GetProperty("code").GetInt32())
    | None -> Assert.True(false, "expected response")

[<Fact>]
let ``Mcp garbage input ignored`` () =
    let _, resp = handleMessageText (initialState ()) "not json at all"
    Assert.True(resp.IsNone)

[<Fact>]
let ``Mcp datalog program tool loads database`` () =
    let state, resp =
        handleMessageText (initialState ())
            """{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"datalog_program","arguments":{"program":"edge(a, b). edge(b, c). path(X, Y) :- edge(X, Y)."}}}"""
    match resp with
    | Some r ->
        let result = (parseJson r).GetProperty("result")
        Assert.False(result.GetProperty("isError").GetBoolean())
        let inner = parseJson (result.GetProperty("content").[0].GetProperty("text").GetString())
        Assert.True(inner.GetProperty("ok").GetBoolean())
        Assert.Equal(2, inner.GetProperty("facts").GetInt32())
        Assert.Equal(1, inner.GetProperty("rules").GetInt32())
        Assert.True(state.Db.IsSome)
    | None -> Assert.True(false, "expected response")

[<Fact>]
let ``Mcp datalog query uses loaded database`` () =
    let state1, _ =
        handleMessageText (initialState ())
            """{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"datalog_program","arguments":{"program":"edge(a, b)."}}}"""
    let _, resp =
        handleMessageText state1
            """{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"datalog_query","arguments":{"query":"edge(X, Y)"}}}"""
    match resp with
    | Some r ->
        let result = (parseJson r).GetProperty("result")
        Assert.False(result.GetProperty("isError").GetBoolean())
        let inner = parseJson (result.GetProperty("content").[0].GetProperty("text").GetString())
        Assert.True(inner.GetProperty("ok").GetBoolean())
        Assert.Equal(1, inner.GetProperty("answers").GetArrayLength())
        Assert.Equal("a", inner.GetProperty("answers").[0].GetProperty("bindings").GetProperty("X").GetString())
    | None -> Assert.True(false, "expected response")

[<Fact>]
let ``Mcp datalog query include_stats`` () =
    let state1, _ =
        handleMessageText (initialState ())
            """{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"datalog_program","arguments":{"program":"edge(a, b). edge(b, c). path(X, Y) :- edge(X, Y)."}}}"""
    let _, resp =
        handleMessageText state1
            """{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"datalog_query","arguments":{"query":"path(X, Y)","include_stats":true}}}"""
    match resp with
    | Some r ->
        let result = (parseJson r).GetProperty("result")
        Assert.False(result.GetProperty("isError").GetBoolean())
        let inner = parseJson (result.GetProperty("content").[0].GetProperty("text").GetString())
        Assert.True(inner.GetProperty("ok").GetBoolean())
        let stats = inner.GetProperty("stats")
        Assert.Equal(4, stats.GetProperty("totalFacts").GetInt32())
        Assert.Equal(2, stats.GetProperty("derivedFacts").GetInt32())
        Assert.True(stats.GetProperty("strata").GetInt32() >= 1)
    | None -> Assert.True(false, "expected response")

[<Fact>]
let ``Mcp datalog facts include_stats default off`` () =
    let state1, _ =
        handleMessageText (initialState ())
            """{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"datalog_program","arguments":{"program":"edge(a, b)."}}}"""
    let _, resp =
        handleMessageText state1
            """{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"datalog_facts","arguments":{}}}"""
    match resp with
    | Some r ->
        let result = (parseJson r).GetProperty("result")
        Assert.False(result.GetProperty("isError").GetBoolean())
        let inner = parseJson (result.GetProperty("content").[0].GetProperty("text").GetString())
        Assert.True(inner.GetProperty("ok").GetBoolean())
        let mutable v = Unchecked.defaultof<Text.Json.JsonElement>
        Assert.False(inner.TryGetProperty("stats", &v))
    | None -> Assert.True(false, "expected response")

[<Fact>]
let ``Mcp query without program is error`` () =
    let _, resp =
        handleMessageText (initialState ())
            """{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"datalog_query","arguments":{"query":"p(X)"}}}"""
    match resp with
    | Some r ->
        let result = (parseJson r).GetProperty("result")
        Assert.True(result.GetProperty("isError").GetBoolean())
    | None -> Assert.True(false, "expected response")

[<Fact>]
let ``Mcp unsafe query sets isError with kind check`` () =
    // docs/query-safety-bug.md: небезопасный `X != Y` — раньше ok:true
    // с ответом true() и пустыми bindings; теперь isError + kind=check.
    let state1, _ =
        handleMessageText (initialState ())
            """{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"datalog_program","arguments":{"program":"edge(a, b)."}}}"""
    let _, resp =
        handleMessageText state1
            """{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"datalog_query","arguments":{"query":"?- X != Y."}}}"""
    match resp with
    | Some r ->
        let result = (parseJson r).GetProperty("result")
        Assert.True(result.GetProperty("isError").GetBoolean())
        let inner = parseJson (result.GetProperty("content").[0].GetProperty("text").GetString())
        Assert.False(inner.GetProperty("ok").GetBoolean())
        Assert.Equal("check", inner.GetProperty("errors").[0].GetProperty("kind").GetString())
    | None -> Assert.True(false, "expected response")

[<Fact>]
let ``Mcp datalog facts tool returns model`` () =
    let _, resp =
        handleMessageText (initialState ())
            """{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"datalog_facts","arguments":{"program":"edge(a, b). path(X, Y) :- edge(X, Y)."}}}"""
    match resp with
    | Some r ->
        let result = (parseJson r).GetProperty("result")
        Assert.False(result.GetProperty("isError").GetBoolean())
        let inner = parseJson (result.GetProperty("content").[0].GetProperty("text").GetString())
        let facts = inner.GetProperty("facts")
        Assert.Equal(2, facts.GetArrayLength())
    | None -> Assert.True(false, "expected response")

[<Fact>]
let ``Mcp program with semantic error sets isError`` () =
    let _, resp =
        handleMessageText (initialState ())
            """{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"datalog_program","arguments":{"program":"p(X, Y) :- q(X)."}}}"""
    match resp with
    | Some r ->
        let result = (parseJson r).GetProperty("result")
        Assert.True(result.GetProperty("isError").GetBoolean())
        let inner = parseJson (result.GetProperty("content").[0].GetProperty("text").GetString())
        Assert.False(inner.GetProperty("ok").GetBoolean())
        Assert.Equal("check", inner.GetProperty("errors").[0].GetProperty("kind").GetString())
    | None -> Assert.True(false, "expected response")

[<Fact>]
let ``Mcp datalog schema returns predicates with arity and stratum`` () =
    // Интроспект: edge (факт, страт 0), path (правило, читает edge — страт 0),
    // isolated (правило с not — страт выше), связанные арности и счётчики.
    let prog = "edge(a, b). edge(b, c). path(X, Y) :- edge(X, Y). isolated(X) :- node(X), not linked(X)."
    let _, resp =
        handleMessageText (initialState ())
            $"""{{"jsonrpc":"2.0","id":8,"method":"tools/call","params":{{"name":"datalog_schema","arguments":{{"program":"{prog}"}}}}}}"""
    match resp with
    | Some r ->
        let result = (parseJson r).GetProperty("result")
        Assert.False(result.GetProperty("isError").GetBoolean())
        let inner = parseJson (result.GetProperty("content").[0].GetProperty("text").GetString())
        Assert.True(inner.GetProperty("ok").GetBoolean())
        Assert.Equal(2, inner.GetProperty("facts").GetInt32())
        Assert.Equal(2, inner.GetProperty("rules").GetInt32())
        let preds = inner.GetProperty("predicates")
        // edge, isolated, linked, node, path — по алфавиту.
        Assert.Equal(5, preds.GetArrayLength())
        let byName = [ for p in preds.EnumerateArray() -> p.GetProperty("predicate").GetString(), p ]
        let edge = byName |> List.find (fst >> (=) "edge") |> snd
        Assert.Equal(2, edge.GetProperty("arity").GetInt32())
        Assert.Equal(2, edge.GetProperty("facts").GetInt32())
        Assert.Equal(0, edge.GetProperty("rules").GetInt32())
        let path = byName |> List.find (fst >> (=) "path") |> snd
        Assert.Equal(1, path.GetProperty("rules").GetInt32())
        // path встречается только в головах, не в телах — usedInBodies=false.
        Assert.False(path.GetProperty("usedInBodies").GetBoolean())
        // А вот edge используется в теле правила path — usedInBodies=true.
        Assert.True(edge.GetProperty("usedInBodies").GetBoolean())
        // isolated зависит через not — страт строго выше, чем у node/linked.
        let isolated = byName |> List.find (fst >> (=) "isolated") |> snd
        let node = byName |> List.find (fst >> (=) "node") |> snd
        Assert.True(isolated.GetProperty("stratum").GetInt32() > node.GetProperty("stratum").GetInt32())
    | None -> Assert.True(false, "expected response")

[<Fact>]
let ``Mcp datalog schema uses loaded database and errors without program`` () =
    let state1, _ =
        handleMessageText (initialState ())
            """{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"datalog_program","arguments":{"program":"edge(a, b)."}}}"""
    // Без программы — ошибка usage.
    let _, resp =
        handleMessageText (initialState ())
            """{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"datalog_schema","arguments":{}}}"""
    match resp with
    | Some r ->
        let result = (parseJson r).GetProperty("result")
        Assert.True(result.GetProperty("isError").GetBoolean())
    | None -> Assert.True(false, "expected response")
    // С загруженной программой — работает без повторной передачи program.
    let _, resp2 =
        handleMessageText state1
            """{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"datalog_schema","arguments":{}}}"""
    match resp2 with
    | Some r ->
        let result = (parseJson r).GetProperty("result")
        Assert.False(result.GetProperty("isError").GetBoolean())
        let inner = parseJson (result.GetProperty("content").[0].GetProperty("text").GetString())
        Assert.Equal(1, inner.GetProperty("predicates").GetArrayLength())
        Assert.Equal("edge", inner.GetProperty("predicates").[0].GetProperty("predicate").GetString())
    | None -> Assert.True(false, "expected response")

[<Fact>]
let ``Mcp datalog check valid program without materialization`` () =
    // Проверки без вычисления: ok:true + счётчики исходной программы.
    let _, resp =
        handleMessageText (initialState ())
            """{"jsonrpc":"2.0","id":9,"method":"tools/call","params":{"name":"datalog_check","arguments":{"program":"edge(a, b). path(X, Y) :- edge(X, Y)."}}}"""
    match resp with
    | Some r ->
        let result = (parseJson r).GetProperty("result")
        Assert.False(result.GetProperty("isError").GetBoolean())
        let inner = parseJson (result.GetProperty("content").[0].GetProperty("text").GetString())
        Assert.True(inner.GetProperty("ok").GetBoolean())
        Assert.Equal(1, inner.GetProperty("facts").GetInt32())
        Assert.Equal(1, inner.GetProperty("rules").GetInt32())
    | None -> Assert.True(false, "expected response")

[<Fact>]
let ``Mcp datalog check semantic error is check error`` () =
    let _, resp =
        handleMessageText (initialState ())
            """{"jsonrpc":"2.0","id":10,"method":"tools/call","params":{"name":"datalog_check","arguments":{"program":"p(X, Y) :- q(X)."}}}"""
    match resp with
    | Some r ->
        let result = (parseJson r).GetProperty("result")
        Assert.True(result.GetProperty("isError").GetBoolean())
        let inner = parseJson (result.GetProperty("content").[0].GetProperty("text").GetString())
        Assert.False(inner.GetProperty("ok").GetBoolean())
        Assert.Equal("check", inner.GetProperty("errors").[0].GetProperty("kind").GetString())
    | None -> Assert.True(false, "expected response")

[<Fact>]
let ``Mcp datalog explain returns derivation tree`` () =
    let prog = "edge(a, b). edge(b, c). path(X, Y) :- edge(X, Y). path(X, Z) :- path(X, Y), edge(Y, Z)."
    let _, resp =
        handleMessageText (initialState ())
            $"""{{"jsonrpc":"2.0","id":11,"method":"tools/call","params":{{"name":"datalog_explain","arguments":{{"fact":"path(a, c)","program":"{prog}"}}}}}}"""
    match resp with
    | Some r ->
        let result = (parseJson r).GetProperty("result")
        Assert.False(result.GetProperty("isError").GetBoolean())
        let inner = parseJson (result.GetProperty("content").[0].GetProperty("text").GetString())
        Assert.True(inner.GetProperty("ok").GetBoolean())
        let tree = inner.GetProperty("tree")
        Assert.Equal("path(a, c)", tree.GetProperty("fact").GetString())
        Assert.NotNull(tree.GetProperty("rule").GetString())
    | None -> Assert.True(false, "expected response")

[<Fact>]
let ``Mcp datalog explain fact not found is error`` () =
    let _, resp =
        handleMessageText (initialState ())
            """{"jsonrpc":"2.0","id":12,"method":"tools/call","params":{"name":"datalog_explain","arguments":{"fact":"path(x, y)","program":"edge(a, b)."}}}"""
    match resp with
    | Some r ->
        let result = (parseJson r).GetProperty("result")
        Assert.True(result.GetProperty("isError").GetBoolean())
        let inner = parseJson (result.GetProperty("content").[0].GetProperty("text").GetString())
        Assert.False(inner.GetProperty("ok").GetBoolean())
        Assert.Equal("explain", inner.GetProperty("errors").[0].GetProperty("kind").GetString())
    | None -> Assert.True(false, "expected response")

[<Fact>]
let ``Mcp datalog validate reports violations`` () =
    let state0 = initialState ()
    let state1, resp1 =
        handleMessageText state0
            """{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"datalog_program","arguments":{"program":"edge(a, b). edge(b, a). reach(X, Y) :- edge(X, Y). reach(X, Z) :- reach(X, Y), edge(Y, Z). :- reach(a, a)."}}}"""
    match resp1 with
    | Some r1 -> Assert.False((parseJson r1).GetProperty("result").GetProperty("isError").GetBoolean())
    | None -> Assert.True(false, "expected response 1")
    let _, resp2 =
        handleMessageText state1
            """{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"datalog_validate"}}"""
    match resp2 with
    | Some r ->
        let result = (parseJson r).GetProperty("result")
        Assert.True(result.GetProperty("isError").GetBoolean())
        let inner = parseJson (result.GetProperty("content").[0].GetProperty("text").GetString())
        Assert.False(inner.GetProperty("ok").GetBoolean())
        Assert.Equal(1, inner.GetProperty("violations").GetArrayLength())
    | None -> Assert.True(false, "expected response 2")

[<Fact>]
let ``Mcp datalog explain why not returns reasons`` () =
    // Факт не выводится — MCP возвращает ok:false + массив whyNot с
    // правилом-кандидатом, барьером и причиной (kind=NoMatch).
    let prog = "edge(a, b). path(X, Y) :- edge(X, Y)."
    let req =
        "{\"jsonrpc\":\"2.0\",\"id\":13,\"method\":\"tools/call\",\"params\":{\"name\":\"datalog_explain\",\"arguments\":{\"fact\":\"path(a, zz)\",\"program\":\"" + prog + "\"}}}"
    let _, resp = handleMessageText (initialState ()) req
    match resp with
    | Some r ->
        let result = (parseJson r).GetProperty("result")
        Assert.True(result.GetProperty("isError").GetBoolean())
        let inner = parseJson (result.GetProperty("content").[0].GetProperty("text").GetString())
        Assert.False(inner.GetProperty("ok").GetBoolean())
        Assert.Equal("explain", inner.GetProperty("errors").[0].GetProperty("kind").GetString())
        let whyNot = inner.GetProperty("whyNot")
        Assert.Equal(1, whyNot.GetArrayLength())
        Assert.Equal("edge(a, zz)", whyNot.[0].GetProperty("blocker").GetString())
        Assert.Equal("NoMatch", whyNot.[0].GetProperty("reason").GetProperty("kind").GetString())
    | None -> Assert.True(false, "expected response")

// ------------------------------------------------------------
// Тесты Repl.fs (новые команды :strata/:explain/:check/:history,
// многострочный ввод) — через подмену stdin/stdout.
// ------------------------------------------------------------

open Datalog.Repl

/// Прогнать REPL на текстовом вводе, вернуть весь вывод.
/// :quit в конце — обязательный терминатор (иначе цикл не выйдет).
let private replRun (input: string) : string =
    let oldIn, oldOut = Console.In, Console.Out
    let sw = new IO.StringWriter()
    Console.SetIn(new IO.StringReader(input))
    Console.SetOut(sw)
    try
        Datalog.Repl.loop Database.Empty [] |> ignore
        sw.ToString()
    finally
        Console.SetIn(oldIn)
        Console.SetOut(oldOut)

[<Fact>]
let ``Repl accepts zero-arity statements`` () =
    // REPL: флаг-факт, правило над флагами, запрос — прежний тупик B2.
    let out = replRun "flag.\ngo :- flag.\n?- go.\n?- noop.\n:quit\n"
    Assert.Contains("Ответы:", out)
    Assert.Contains("go", out)
    Assert.Contains("Нет.", out)

[<Fact>]
let ``Repl strata command lists strata`` () =
    let out = replRun "edge(a, b).\npath(X, Y) :- edge(X, Y).\nnotp(X) :- edge(X, _), not p(X).\n:strata\n:quit\n"
    Assert.Contains("Страты:", out)
    Assert.Contains("страт 0: edge, p, path", out)
    Assert.Contains("страт 1: notp", out)

[<Fact>]
let ``Repl explain command shows derivation tree`` () =
    let out = replRun "edge(a, b).\nedge(b, c).\npath(X, Y) :- edge(X, Y).\npath(X, Z) :- path(X, Y), edge(Y, Z).\n:explain path(a, c)\n:quit\n"
    Assert.Contains("path(a, c) :- path(a, b), edge(b, c).", out)
    Assert.Contains("% факт", out)

[<Fact>]
let ``Repl explain command shows why not`` () =
    let out = replRun "edge(a, b).\npath(X, Y) :- edge(X, Y).\n:explain path(a, zz)\n:quit\n"
    Assert.Contains("почему не выводится", out)
    Assert.Contains("стоп на edge(a, zz)", out)

[<Fact>]
let ``Repl check command prints ok or errors`` () =
    let out = replRun "edge(a, b).\npath(X, Y) :- edge(X, Y).\n:check\n:quit\n"
    Assert.Contains("OK: 1 фактов, 1 правил, 0 констрейнтов.", out)

[<Fact>]
let ``Cli buildDatabase rejects non-stratifiable program as check kind`` () =
    // B3: нестратифицируемость — статическая check-ошибка (kind=check),
    // а не eval-ошибка на run. Все входы (CLI check/run/ask, MCP) получают
    // её одинаково, т.к. buildDatabase — единая точка загрузки.
    match buildDatabase "a(x) :- not b(x).\nb(x) :- not a(x).\n" with
    | Error ("check", msg) ->
        Assert.Contains("цикл в зависимостях через отрицание", msg)
        Assert.Contains("a -> a -> b -> a", msg)   // путь цикла в сообщении
    | other -> Assert.True(false, $"ожидался kind=check, получено {other}")

[<Fact>]
let ``Repl rejects non-stratifiable statement on load`` () =
    // B3: правило, замыкающее цикл через not по ТЕКУЩЕЙ базе, отвергается
    // СРАЗУ при вводе («Отклонено») — база не собирается в состояние,
    // которое всё равно упадёт при первом же запросе.
    let out = replRun "a(x) :- not b(x).\nb(x) :- not a(x).\n:check\n:quit\n"
    Assert.Contains("Отклонено: a -> a -> b -> a", out)
    // Первое правило принято, второе отклонено → :check видит чистую базу.
    Assert.Contains("OK: 0 фактов, 1 правил, 0 констрейнтов.", out)

[<Fact>]
let ``Repl check now reports stratification errors`` () =
    // Существующую нестратифицируемую базу :check обязан диагностировать,
    // а не отвечать OK (база могла собраться до B3 или через :load файла).
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "a(x) :- not b(x).\nb(x) :- not a(x).\n")
    try
        let out = replRun ($":load {path}\n:check\n:quit\n")
        // C2: :load помечает ошибку именем файла (несколько файлов в одной загрузке).
        Assert.Contains($"Ошибка загрузки: файл {path}: a -> a -> b -> a", out)
    finally IO.File.Delete(path)

[<Fact>]
let ``Repl history command lists statements`` () =
    let out = replRun "edge(a, b).\npath(X, Y) :- edge(X, Y).\n?- path(a, Y).\n:history\n:quit\n"
    Assert.Contains("История:", out)
    Assert.Contains("1. edge(a, b).", out)
    Assert.Contains("2. path(X, Y) :- edge(X, Y).", out)
    Assert.Contains("3. ?- path(a, Y).", out)

[<Fact>]
let ``Repl multiline input accumulates until dot`` () =
    // Правило разнесено на две строки: REPL ждёт точку, "..> " — подсказка.
    let out = replRun "path(X, Y) :-\n  edge(X, Y).\nedge(a, b).\n?- path(a, Y).\n:quit\n"
    Assert.Contains("Добавлено правило path(X, Y) :- edge(X, Y).", out)
    Assert.Contains("..>", out)
    Assert.Contains("path(a, b)", out)

[<Fact>]
let ``Repl clear command resets database`` () =
    let out = replRun "edge(a, b).\n:clear\n:facts\n:quit\n"
    Assert.Contains("Факты:", out)
    Assert.DoesNotContain("edge(a, b)", out.Substring(out.IndexOf("Факты:")))

// ------------------------------------------------------------
// Golden-тесты CLI (формат вывода, который потребляет LLM)
// ------------------------------------------------------------

/// Каталог golden-файлов относительно tests/: tests/golden/*.txt.
let private goldenDir =
    IO.Path.Combine(__SOURCE_DIRECTORY__, "golden")

/// Нормализация перед сравнением: CRLF/LF → LF (golden-файлы создаются
/// редактором с CRLF в Windows, CLI выдаёт Environment.NewLine — одинаково
/// на обеих сторонах; плюс срезаем конечный перенос).
let private normalizeGolden (s: string) : string =
    s.Replace("\r\n", "\n").TrimEnd('\n')

/// Нормализация temp-путей в строке: заменяет пути вида
/// C:\Users\...\Temp\tmp... или /tmp/... на <tmpfile>.
/// Используется для make golden детерминированными, когда тесты создают
/// временные файлы с случайными именами.
let private normalizeTempPaths (s: string) : string =
    // Windows temp path in text output: C:\Users\...\Temp\tmp...\.dl
    let s1 = Text.RegularExpressions.Regex.Replace(
        s,
        @"[A-Za-z]:\\[^""]*?Temp\\tmp[^""]*?\.dl",
        "<tmpfile>")
    // Windows temp path in JSON: C:\\Users\\...\\Temp\\tmp...\.dl
    let s2 = Text.RegularExpressions.Regex.Replace(
        s1,
        @"C:\\\\[^""]*?Temp\\\\tmp[^""]*?\.dl",
        "<tmpfile>")
    // Unix temp path: /tmp/...\.dl
    let s3 = Text.RegularExpressions.Regex.Replace(
        s2,
        @"/tmp/[^"":]*?\.dl",
        "<tmpfile>")
    s3

/// Прогнать CLI-команду и сравнить вывод с golden-файлом.
/// Файла нет — СОЗДАЁМ его и роняем тест с просьбой перезапустить прогон
/// (первый прогон создаёт эталон, второй — сверяет; текст золотого файла
/// потом читается человеком: там видно, что именно зафиксировано).
let private assertGolden (name: string) (argv: string[]) : unit =
    let path = IO.Path.Combine(goldenDir, name + ".txt")
    let code, out = Datalog.Cli.run argv
    let actual =
        normalizeTempPaths (normalizeGolden out) + (if code = 0 then "" else $"\n[exit {code}]")
    if IO.File.Exists path then
        let expected = normalizeTempPaths (normalizeGolden (IO.File.ReadAllText path))
        let diffMsg = $"golden '{name}' расходится.\n--- golden ---\n{expected}\n--- actual ---\n{actual}"
        Assert.True((actual = expected), diffMsg)
    else
        IO.Directory.CreateDirectory goldenDir |> ignore
        IO.File.WriteAllText(path, actual + "\n")
        Assert.True(false, $"golden '{name}' создан — перезапустите тесты")

/// Golden с нормализацией путей: temp-каталог CSV-тестов содержит имя
/// пользователя Windows — в golden он заменяется на плейсхолдер <tmpcsv>.
/// Иначе эталоны недетерминированны между машинами.
let private assertGoldenNormPath (name: string) (argv: string[]) : unit =
    // Точный путь temp-каталога CSV-тестов (он же в JSON-выводе, где
    // обратные слэши задвоены) заменяется плейсхолдером <tmpcsv>.
    let csvDir = IO.Path.Combine(IO.Path.GetTempPath(), "datalog_csv_tests")
    let norm (s: string) =
        let s =
            s.Replace(csvDir, "<tmpcsv>")
             .Replace(csvDir.Replace(@"\", @"\\"), "<tmpcsv>")
        // Разделитель после плейсхолдера: '\\' (Windows, в JSON — двойной),
        // '/' (Linux) — приводим к '/', чтобы эталон не зависел от платформы.
        Text.RegularExpressions.Regex.Replace(s, @"<tmpcsv>[\\/]+", "<tmpcsv>/")
    let path = IO.Path.Combine(goldenDir, name + ".txt")
    let code, out = Datalog.Cli.run argv
    let actual =
        norm (normalizeGolden out) + (if code = 0 then "" else $"\n[exit {code}]")
    if IO.File.Exists path then
        let expected = norm (normalizeGolden (IO.File.ReadAllText path))
        let diffMsg = $"golden '{name}' расходится.\n--- golden ---\n{expected}\n--- actual ---\n{actual}"
        Assert.True((actual = expected), diffMsg)
    else
        IO.Directory.CreateDirectory goldenDir |> ignore
        IO.File.WriteAllText(path, actual + "\n")
        Assert.True(false, $"golden '{name}' создан — перезапустите тесты")

/// Программа для golden-кейсов: транзитивное замыкание + агрегат +
/// УДОВЛЕТВОРЁННЫЙ констрейнт (edge(a,d) в модели нет — нарушение только
/// у path(a,d), констрейнт про edge проходит чисто).
let private goldenProgram =
    """edge(a, b). edge(b, c). edge(c, d).
path(X, Y) :- edge(X, Y).
path(X, Z) :- path(X, Y), edge(Y, Z).
deg(N) :- count(edge(X, Y), N).
:- edge(a, d).
"""

/// Записать программу во временный файл, вернуть его путь.
let private writeGoldenProgram () : string =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, goldenProgram)
    path

/// Программа с 0-арными предикатами (roadmap B2) для golden-кейсов:
/// флаги без скобок, правило над флагами, отрицание, агрегат по флагу.
let private propsGoldenProgram =
    """debug. rain. weekend.
stayhome :- rain.
golf :- weekend, not rain.
flagcount(N) :- count(stayhome, N).
"""

[<Fact>]
let ``Golden props run text output`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, propsGoldenProgram)
    try assertGolden "run-props-text" [| "run"; path |]
    finally IO.File.Delete(path)

[<Fact>]
let ``Golden props ask json output`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, propsGoldenProgram)
    try assertGolden "ask-props-json" [| "ask"; path; "?- flagcount(N)."; "-f"; "json" |]
    finally IO.File.Delete(path)

[<Fact>]
let ``Golden run text output`` () =
    let path = writeGoldenProgram ()
    try assertGolden "run-text" [| "run"; path |]
    finally IO.File.Delete(path)

[<Fact>]
let ``Golden run json output`` () =
    let path = writeGoldenProgram ()
    try assertGolden "run-json" [| "run"; path; "-f"; "json" |]
    finally IO.File.Delete(path)

[<Fact>]
let ``Golden ask text and json`` () =
    let path = writeGoldenProgram ()
    try
        assertGolden "ask-text" [| "ask"; path; "?- path(a, Y)." |]
        assertGolden "ask-json" [| "ask"; path; "?- path(a, Y)."; "-f"; "json" |]
    finally IO.File.Delete(path)

[<Fact>]
let ``Golden ask with bindings and neq`` () =
    let path = writeGoldenProgram ()
    try assertGolden "ask-bindings" [| "ask"; path; "?- path(a, Y), Y != b." |]
    finally IO.File.Delete(path)

[<Fact>]
let ``Golden ask empty answer`` () =
    let path = writeGoldenProgram ()
    try assertGolden "ask-empty" [| "ask"; path; "?- path(z, Y)." |]
    finally IO.File.Delete(path)

[<Fact>]
let ``Golden explain derivation tree`` () =
    let path = writeGoldenProgram ()
    try assertGolden "explain-tree" [| "explain"; path; "path(a, d)" |]
    finally IO.File.Delete(path)

[<Fact>]
let ``Golden explain why not`` () =
    let path = writeGoldenProgram ()
    try assertGolden "explain-why-not" [| "explain"; path; "path(d, a)" |]
    finally IO.File.Delete(path)

[<Fact>]
let ``Golden check ok`` () =
    let path = writeGoldenProgram ()
    try
        assertGolden "check-ok" [| "check"; path |]
        assertGolden "check-ok-json" [| "check"; path; "-f"; "json" |]
    finally IO.File.Delete(path)

[<Fact>]
let ``Golden constraint violation exit 2`` () =
    // «:- path(a, c).» — path(a,c) выводится (a->b->c): тело констрейнта
    // истинно на модели → нарушение, exit 2, факты всё равно печатаются.
    let prog = "edge(a, b). edge(b, c). path(X, Y) :- edge(X, Y). path(X, Z) :- path(X, Y), edge(Y, Z).\n:- path(a, c).\n"
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, prog)
    try
        assertGolden "run-violation-text" [| "run"; path |]
        assertGolden "run-violation-json" [| "run"; path; "-f"; "json" |]
    finally IO.File.Delete(path)

[<Fact>]
let ``Golden constraint with threshold passes`` () =
    // constraint atom <= N: если решений <= N, то exit 0 (соблюдён).
    let prog = "edge(a, b). edge(b, c). constraint edge(X, Y) <= 2."
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, prog)
    try
        assertGolden "run-constraint-pass-text" [| "run"; path |]
    finally IO.File.Delete(path)

[<Fact>]
let ``Golden constraint with threshold violated`` () =
    // constraint atom <= N: если решений > N, то exit 2 (нарушение).
    let prog = "edge(a, b). edge(b, c). edge(c, d). constraint edge(X, Y) <= 2."
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, prog)
    try
        assertGolden "run-constraint-violated-text" [| "run"; path |]
    finally IO.File.Delete(path)

[<Fact>]
let ``Gate JSON structure for violations`` () =
    // ask --queries-file --gate с двумя констрейнтами, один из которых нарушен.
    // Проверяем JSON-структуру gate/violations (юнит-тест, не golden).
    let prog = "person(alice). person(bob). person(charlie). constraint person(X) <= 2."
    let progPath = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(progPath, prog)

    let queries = "?- person(X)."
    let queriesPath = IO.Path.GetTempFileName() + ".txt"
    IO.File.WriteAllText(queriesPath, queries)

    try
        let exitCode, output = Cli.run [| "ask"; progPath; "--queries-file"; queriesPath; "--gate"; "-f"; "json" |]
        Assert.Equal(2, exitCode)

        // Парсим JSON и проверяем структуру gate/violations
        use doc = Text.Json.JsonDocument.Parse(output)
        let root = doc.RootElement

        Assert.False(root.GetProperty("ok").GetBoolean())

        let gateObj = root.GetProperty("gate")
        Assert.True(gateObj.GetProperty("failed").GetBoolean())

        let violations = gateObj.GetProperty("violations")
        Assert.Equal(1, violations.GetArrayLength())

        let v = violations.[0]
        Assert.Equal(":- person(X).", v.GetProperty("constraint").GetString())
        Assert.Equal(3, v.GetProperty("count").GetInt32())
        Assert.Equal(2, v.GetProperty("limit").GetInt32())

        let witnesses = v.GetProperty("witnesses")
        Assert.Equal(3, witnesses.GetArrayLength())
    finally
        IO.File.Delete(progPath)
        IO.File.Delete(queriesPath)

[<Fact>]
let ``Golden semantic error exits 2`` () =
    // Небезопасное отрицание (X не связан до not): check отклоняет
    // программу → exit 2 + kind=check.
    let prog = "edge(a, b).\np(X) :- not q(X).\nq(a).\n"
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, prog)
    try
        assertGolden "check-unsafe-text" [| "check"; path |]
        assertGolden "check-unsafe-json" [| "check"; path; "-f"; "json" |]
    finally IO.File.Delete(path)

[<Fact>]
let ``Golden check not stratifiable exits 2`` () =
    // B3: check на нестратифицируемой программе — exit 2 + kind=check
    // (раньше: OK, а падение приходило только на run как eval).
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "a(x) :- not b(x).\nb(x) :- not a(x).\n")
    try
        assertGolden "check-notstrat-text" [| "check"; path |]
        assertGolden "check-notstrat-json" [| "check"; path; "-f"; "json" |]
    finally IO.File.Delete(path)

[<Fact>]
let ``Golden parse error exits 2`` () =
    // Синтаксическая ошибка в самой программе: buildDatabase → kind=parse,
    // exit 2 (1 — только ошибки использования/файла).
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "edge(a, b.\n")
    try assertGolden "run-parse-error" [| "run"; path |]
    finally IO.File.Delete(path)

[<Fact>]
let ``Golden ask unsafe query rejected exit 2`` () =
    // Небезопасная цель запроса: exit 2 (checkQuery на входе CLI).
    let path = writeGoldenProgram ()
    try assertGolden "ask-unsafe" [| "ask"; path; "?- not edge(a, X)." |]
    finally IO.File.Delete(path)

// ------------------------------------------------------------
// Дробные литералы (B1)
// ------------------------------------------------------------

[<Fact>]
let ``Parser fractional literal gives targeted error`` () =
    // Теперь дробные числа парсятся успешно как Dec.
    // Ошибка должна быть только на действительно битый литерал (1.2.3 или 1.).
    match parseProgram "price(bread, 19.99)." with
    | Ok stmts -> Assert.True((List.length stmts = 1), $"число предложений: {List.length stmts}")
    | Error errs -> Assert.True(false, $"ошибки: {errs}")

[<Fact>]
let ``Parser fractional literal negative`` () =
    // Отрицательное десятичное число парсится успешно.
    match parseProgram "p(-0.5)." with
    | Ok stmts -> Assert.True((List.length stmts = 1), $"число предложений: {List.length stmts}")
    | Error errs -> Assert.True(false, $"ошибки: {errs}")

[<Fact>]
let ``Parser fractional literal in query too`` () =
    // Дробь в цели запроса теперь парсится успешно.
    match parseQueryText "?- p(1.5)." with
    | Ok q -> Assert.True((List.length q.Goals > 0), "query должен иметь цели")
    | Error msg -> Assert.True(false, $"ошибка: {msg}")

[<Fact>]
let ``Parser integer fact with terminating dot still works`` () =
    // Регресс: `p(x, 19).` — точка-терминатор, не дробь.
    match parseProgram "p(x, 19). q(19).  r(-3).\n" with
    | Ok stmts -> Assert.True((List.length stmts = 3), $"число предложений: {List.length stmts}")
    | Error errs -> Assert.True(false, $"ошибки: {errs}")

[<Fact>]
let ``Golden parse error on fractional literal`` () =
    // Теперь 20.5 парсится успешно. Golden-фиксация для успешного случая.
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, "price(bread, 20.5).\n")
    try assertGolden "run-frac-error" [| "run"; path |]
    finally IO.File.Delete(path)

// ------------------------------------------------------------
// CSV-импорт фактов (roadmap P3, C1)
// ------------------------------------------------------------

open Datalog.Csv

/// Временный каталог с парой .dl + .csv (путь от каталога программы).
/// ФИКСИРОВАННОЕ имя: golden-файлы фиксируют полный путь резолва —
/// случайный каталог делал бы их недетерминированными.
let private csvTempDir () =
    let dir = IO.Path.Combine(IO.Path.GetTempPath(), "datalog_csv_tests")
    if IO.Directory.Exists dir then IO.Directory.Delete(dir, true)
    IO.Directory.CreateDirectory dir |> ignore
    dir

[<Fact>]
let ``Parser parses csv directive with header`` () =
    match parseStatement "@csv edge from \"edges.csv\" header." with
    | Ok (CsvImport (pred, path, hasHeader)) ->
        Assert.Equal("edge", pred)
        Assert.Equal("edges.csv", path)
        Assert.True(hasHeader)
    | other -> Assert.True(false, $"ожидался CsvImport, получено {other}")

[<Fact>]
let ``Parser parses csv directive without header`` () =
    match parseStatement "@csv e from \"e.csv\"." with
    | Ok (CsvImport (pred, path, hasHeader)) ->
        Assert.Equal("e", pred); Assert.Equal("e.csv", path); Assert.False(hasHeader)
    | other -> Assert.True(false, $"ожидался CsvImport, получено {other}")

[<Fact>]
let ``Parser rejects unknown directive`` () =
    match parseProgram "@sql edge from \"x.csv\"." with
    | Error errs -> Assert.Contains("неизвестная директива", errs |> List.map string |> String.concat "; ")
    | Ok _ -> Assert.True(false, "ожидалась ошибка")

[<Fact>]
let ``Parser rejects csv directive without from`` () =
    match parseProgram "@csv edge \"edges.csv\"." with
    | Error _ -> ()
    | Ok _ -> Assert.True(false, "ожидалась ошибка")

[<Fact>]
let ``Parser rejects uppercase predicate in csv directive`` () =
    match parseProgram "@csv Edge from \"edges.csv\"." with
    | Error errs -> Assert.Contains("со строчной буквы", errs |> List.map string |> String.concat "; ")
    | Ok _ -> Assert.True(false, "ожидалась ошибка")

[<Fact>]
let ``Parser rejects csv directive missing dot`` () =
    match parseProgram "@csv edge from \"edges.csv\" header" with
    | Error errs -> Assert.Contains("в конце директивы @csv", errs |> List.map string |> String.concat "; ")
    | Ok _ -> Assert.True(false, "ожидалась ошибка")

[<Fact>]
let ``Csv parse handles quotes commas and CRLF`` () =
    match parseCsv "a,\"x,y\",1\r\nb,\"he said \"\"hi\"\"\",2\r\n" with
    | Ok rows ->
        Assert.Equal<string list>([ "a"; "x,y"; "1" ], rows.[0] |> snd)
        Assert.Equal<string list>([ "b"; "he said \"hi\""; "2" ], rows.[1] |> snd)
    | Error e -> Assert.True(false, string e)

[<Fact>]
let ``Csv parse reports unclosed quotes with line`` () =
    match parseCsv "a,b\n\"unclosed,2\n" with
    | Error e -> Assert.True(e.Line >= 2, $"строка {e.Line}")
    | Ok _ -> Assert.True(false, "ожидалась ошибка")

[<Fact>]
let ``Csv parse skips empty lines and trims BOM`` () =
    match parseCsv "\uFEFFa,b\n\nc,d\n" with
    | Ok rows -> Assert.Equal(2, rows.Length)
    | Error e -> Assert.True(false, string e)

[<Fact>]
let ``Csv term typing int const string`` () =
    Assert.Equal(Int 42L, csvTerm "42")
    Assert.Equal(Int (-7L), csvTerm "-7")
    Assert.Equal(Const "abc", csvTerm "abc")
    Assert.Equal(Const "node1", csvTerm "node1")
    Assert.Equal(Str "hello world", csvTerm "hello world")
    Assert.Equal(Str " 42 ", csvTerm " 42 ")       // пробелы — не число
    Assert.Equal(Str "Alpha", csvTerm "Alpha")      // заглавная — не Const

[<Fact>]
let ``Csv atoms build facts with arity from first data row`` () =
    match csvAtoms "edge" None false "a,b,10\nc,d,20\n" with
    | Ok atoms ->
        Assert.Equal(2, atoms.Length)
        Assert.Equal<Term list>([ Const "a"; Const "b"; Int 10L ], atoms.[0].Terms)
    | Error e -> Assert.True(false, string e)

[<Fact>]
let ``Csv atoms skip header row when requested`` () =
    match csvAtoms "edge" None true "src,dst,weight\na,b,10\n" with
    | Ok atoms -> Assert.Equal(1, atoms.Length)
    | Error e -> Assert.True(false, string e)

[<Fact>]
let ``Csv atoms reject ragged rows with line number`` () =
    match csvAtoms "edge" None false "a,b,1\nc,2\n" with
    | Error e ->
        Assert.Equal(2, e.Line)   // вторая строка — из 2 колонок
        Assert.Contains("колонок", e.Message)
    | Ok _ -> Assert.True(false, "ожидалась ошибка")

[<Fact>]
let ``Csv atoms reject empty file and header-only`` () =
    match csvAtoms "edge" None false "" with Error _ -> () | Ok _ -> Assert.True(false, "ожидалась ошибка")
    match csvAtoms "edge" None true "src,dst\n" with Error _ -> () | Ok _ -> Assert.True(false, "ожидалась ошибка")

[<Fact>]
let ``Cli buildDatabaseIn imports csv relative to program dir`` () =
    let dir = csvTempDir ()
    try
        IO.File.WriteAllText(IO.Path.Combine(dir, "edges.csv"), "a,b,10\nb,c,20\n")
        let prog = "@csv edge from \"edges.csv\".\npath(X, Y) :- edge(X, Y, _).\n"
        match Datalog.Cli.buildDatabaseIn (Some dir) prog with
        | Ok db -> Assert.Equal(2, db.Facts.Count)
        | Error (k, m) -> Assert.True(false, $"{k}: {m}")
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Cli buildDatabaseIn reports missing csv file as csv kind`` () =
    let dir = csvTempDir ()
    try
        let prog = "@csv edge from \"nope.csv\".\n"
        match Datalog.Cli.buildDatabaseIn (Some dir) prog with
        | Error ("csv", msg) -> Assert.Contains("nope.csv", msg)
        | other -> Assert.True(false, $"ожидался kind=csv, получено {other}")
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Cli buildDatabaseIn rejects duplicate csv predicate`` () =
    let dir = csvTempDir ()
    try
        IO.File.WriteAllText(IO.Path.Combine(dir, "edges.csv"), "a,b\n")
        IO.File.WriteAllText(IO.Path.Combine(dir, "edges2.csv"), "c,d\n")
        let prog = "@csv edge from \"edges.csv\".\n@csv edge from \"edges2.csv\".\n"
        match Datalog.Cli.buildDatabaseIn (Some dir) prog with
        | Error ("csv", msg) -> Assert.Contains("уже импортирован", msg)
        | other -> Assert.True(false, $"ожидался kind=csv, получено {other}")
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Cli buildDatabaseIn reports ragged csv as csv kind`` () =
    let dir = csvTempDir ()
    try
        IO.File.WriteAllText(IO.Path.Combine(dir, "edges.csv"), "a,b,1\nc,2\n")
        let prog = "@csv edge from \"edges.csv\".\n"
        match Datalog.Cli.buildDatabaseIn (Some dir) prog with
        | Error ("csv", msg) -> Assert.Contains("строка 2", msg)
        | other -> Assert.True(false, $"ожидался kind=csv, получено {other}")
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Repl load file with csv directive resolves relative path`` () =
    // :load файла с @csv — путь от каталога ЗАГРУЖАЕМОГО файла, не cwd.
    let dir = csvTempDir ()
    try
        let progPath = IO.Path.Combine(dir, "prog.dl")
        IO.File.WriteAllText(IO.Path.Combine(dir, "edges.csv"), "a,b\n")
        IO.File.WriteAllText(progPath, "@csv edge from \"edges.csv\".\n")
        let input = ":load " + progPath + "\n?- edge(X, Y).\n:quit\n"
        let out = replRun input
        Assert.Contains("Загружено 1 фактов", out)
        Assert.Contains("edge(a, b)", out)
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Mcp program with broken csv is error with csv kind`` () =
    // JSON-экранирование: кавычки в тексте программы → \".
    let prog = "@csv edge from \\\"nope.csv\\\"."
    let argsJson = "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/call\",\"params\":{\"name\":\"datalog_program\",\"arguments\":{\"program\":\"" + prog + "\"}}}"
    let state, resp = handleMessageText (initialState ()) argsJson
    match resp with
    | Some r ->
        let result = (parseJson r).GetProperty("result")
        Assert.True(result.GetProperty("isError").GetBoolean())
        let inner = parseJson (result.GetProperty("content").[0].GetProperty("text").GetString())
        Assert.False(inner.GetProperty("ok").GetBoolean())
        Assert.Equal("csv", inner.GetProperty("errors").[0].GetProperty("kind").GetString())
    | None -> Assert.True(false, "expected response")

[<Fact>]
let ``Golden csv import run text`` () =
    // Golden на успешный импорт: факты из examples/csv_import.dl (директива
    // + правила + типизация Int/Const/Str) — программа читается ИЗ примеров,
    // чтобы golden не разошёлся с живым примером.
    let root = IO.Path.Combine(__SOURCE_DIRECTORY__, "..")
    assertGolden "run-csv-import-text" [| "run"; IO.Path.Combine(root, "examples", "csv_import.dl") |]

[<Fact>]
let ``Golden csv import ask json`` () =
    let root = IO.Path.Combine(__SOURCE_DIRECTORY__, "..")
    assertGolden "ask-csv-import-json" [| "ask"; IO.Path.Combine(root, "examples", "csv_import.dl"); "?- total(S)."; "-f"; "json" |]

[<Fact>]
let ``Golden csv missing file error`` () =
    // Golden на ошибку «нет файла»: kind=csv, exit 2 (по аналогии с parse).
    let dir = csvTempDir ()
    try
        let progPath = IO.Path.Combine(dir, "bad.dl")
        IO.File.WriteAllText(progPath, "@csv edge from \"nope.csv\".\n")
        assertGoldenNormPath "run-csv-error-text" [| "run"; progPath |]
        assertGoldenNormPath "run-csv-error-json" [| "run"; progPath; "-f"; "json" |]
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Golden csv ragged rows error`` () =
    // Golden на ошибку разнобоя колонок: адресная строка CSV в сообщении.
    let dir = csvTempDir ()
    try
        IO.File.WriteAllText(IO.Path.Combine(dir, "edges.csv"), "a,b,1\nc,2\n")
        let progPath = IO.Path.Combine(dir, "bad.dl")
        IO.File.WriteAllText(progPath, "@csv edge from \"edges.csv\".\n")
        assertGoldenNormPath "run-csv-ragged-text" [| "run"; progPath |]
    finally IO.Directory.Delete(dir, true)

// RQ-3: UTF-8 BOM, UTF-16 BOM, RFC 4180, валидация арности

[<Fact>]
let ``Csv with utf8 bom is read correctly`` () =
    // UTF-8 BOM в начале CSV должна срезаться молча.
    let dir = csvTempDir ()
    try
        let bom = "﻿"
        let csv = bom + "a,b\nc,d\n"
        IO.File.WriteAllText(IO.Path.Combine(dir, "edges.csv"), csv)
        let prog = "@csv edge from \"edges.csv\".\n"
        match Datalog.Cli.buildDatabaseIn (Some dir) prog with
        | Ok db ->
            Assert.Equal(2, db.Facts.Count)
            let facts = db.Facts |> Seq.map string |> Seq.toList
            Assert.Contains("edge(a, b)", facts)
            Assert.Contains("edge(c, d)", facts)
        | Error (k, m) -> Assert.True(false, $"{k}: {m}")
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Csv with utf16 bom is reported as csv error`` () =
    // UTF-16 BOM (FF FE или FE FF) должна давать явную ошибку kind=csv.
    let dir = csvTempDir ()
    try
        let csvPath = IO.Path.Combine(dir, "edges.csv")
        // Написать UTF-16 BOM явно
        let bytes = [| 0xFFuy; 0xFEuy; 0x61uy; 0x00uy |]  // FF FE a\0 (UTF-16 LE)
        IO.File.WriteAllBytes(csvPath, bytes)
        let prog = "@csv edge from \"edges.csv\".\n"
        match Datalog.Cli.buildDatabaseIn (Some dir) prog with
        | Error ("csv", msg) ->
            Assert.Contains("UTF-16 BOM", msg)
        | other -> Assert.True(false, $"ожидался kind=csv с упоминанием UTF-16, получено {other}")
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Csv with quoted values and embedded commas`` () =
    // RFC 4180: значение в кавычках может содержать запятую.
    let dir = csvTempDir ()
    try
        IO.File.WriteAllText(IO.Path.Combine(dir, "data.csv"), "a,\"b,c\",d\n")
        let prog = "@csv edge from \"data.csv\".\n"
        match Datalog.Cli.buildDatabaseIn (Some dir) prog with
        | Ok db ->
            Assert.Equal(1, db.Facts.Count)
            let fact = db.Facts |> Seq.head
            Assert.Equal("edge", fact.Predicate)
            Assert.Equal(3, fact.Terms.Length)
            Assert.Equal(Const "a", fact.Terms.[0])
            Assert.Equal(Str "b,c", fact.Terms.[1])  // строка из-за запятой внутри
            Assert.Equal(Const "d", fact.Terms.[2])
        | Error (k, m) -> Assert.True(false, $"{k}: {m}")
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Csv with escaped quotes`` () =
    // RFC 4180: кавычка внутри цитированного значения — это "".
    let dir = csvTempDir ()
    try
        IO.File.WriteAllText(IO.Path.Combine(dir, "data.csv"), "a,\"b\"\"c\",d\n")
        let prog = "@csv edge from \"data.csv\".\n"
        match Datalog.Cli.buildDatabaseIn (Some dir) prog with
        | Ok db ->
            Assert.Equal(1, db.Facts.Count)
            let fact = db.Facts |> Seq.head
            Assert.Equal(3, fact.Terms.Length)
            Assert.Equal(Str "b\"c", fact.Terms.[1])
        | Error (k, m) -> Assert.True(false, $"{k}: {m}")
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Csv arity validation expected vs actual`` () =
    // Если программа использует edge/4, а CSV дал 1 колонку —
    // ошибка с указанием обеих арностей.
    let dir = csvTempDir ()
    try
        IO.File.WriteAllText(IO.Path.Combine(dir, "data.csv"), "a\n")
        let prog = "@csv edge from \"data.csv\".\npath(X) :- edge(X, Y, Z, W).\n"
        match Datalog.Cli.buildDatabaseIn (Some dir) prog with
        | Error ("csv", msg) ->
            Assert.Contains("1 колонок", msg)
            Assert.Contains("4", msg)
        | other -> Assert.True(false, $"ожидалась csv-ошибка, получено {other}")
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Csv header column count must match arity`` () =
    // Если header заявляет 3 колонки, а arity=2 — ошибка.
    let dir = csvTempDir ()
    try
        IO.File.WriteAllText(IO.Path.Combine(dir, "data.csv"), "a,b,c\n1,2,3\n")
        let prog = "@csv edge from \"data.csv\" header.\npath(X, Y) :- edge(X, Y).\n"
        match Datalog.Cli.buildDatabaseIn (Some dir) prog with
        | Error ("csv", msg) ->
            Assert.Contains("header", msg)
            Assert.Contains("3 колонок", msg)
            Assert.Contains("2", msg)
        | other -> Assert.True(false, $"ожидалась csv-ошибка, получено {other}")
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Golden csv utf8 bom`` () =
    // Golden-тест на успешное чтение CSV с UTF-8 BOM.
    let dir = csvTempDir ()
    try
        let bom = "﻿"
        let csv = bom + "1,2\n3,4\n"
        IO.File.WriteAllText(IO.Path.Combine(dir, "data.csv"), csv)
        let progPath = IO.Path.Combine(dir, "prog.dl")
        IO.File.WriteAllText(progPath, "@csv edge from \"data.csv\".\n")
        assertGoldenNormPath "run-csv-utf8-bom-text" [| "run"; progPath |]
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Golden csv utf16 bom error`` () =
    // Golden-тест на ошибку с UTF-16 BOM.
    let dir = csvTempDir ()
    try
        let csvPath = IO.Path.Combine(dir, "data.csv")
        let bytes = [| 0xFFuy; 0xFEuy; 0x61uy; 0x00uy |]
        IO.File.WriteAllBytes(csvPath, bytes)
        let progPath = IO.Path.Combine(dir, "prog.dl")
        IO.File.WriteAllText(progPath, "@csv edge from \"data.csv\".\n")
        assertGoldenNormPath "run-csv-utf16-bom-error-text" [| "run"; progPath |]
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Golden csv arity mismatch`` () =
    // Golden-тест на ошибку несовпадения арности.
    let dir = csvTempDir ()
    try
        IO.File.WriteAllText(IO.Path.Combine(dir, "data.csv"), "a\n")
        let progPath = IO.Path.Combine(dir, "prog.dl")
        IO.File.WriteAllText(progPath, "@csv edge from \"data.csv\".\npath(X, Y) :- edge(X, Y).\n")
        assertGoldenNormPath "run-csv-arity-mismatch-text" [| "run"; progPath |]
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Golden csv header arity mismatch`` () =
    // Golden-тест на ошибку несовпадения header и arity.
    let dir = csvTempDir ()
    try
        IO.File.WriteAllText(IO.Path.Combine(dir, "data.csv"), "a,b,c\n1,2,3\n")
        let progPath = IO.Path.Combine(dir, "prog.dl")
        IO.File.WriteAllText(progPath, "@csv edge from \"data.csv\" header.\npath(X, Y) :- edge(X, Y).\n")
        assertGoldenNormPath "run-csv-header-arity-mismatch-text" [| "run"; progPath |]
    finally IO.Directory.Delete(dir, true)

// ------------------------------------------------------------
// Мульти-файловая загрузка (C2)
// ------------------------------------------------------------

[<Fact>]
let ``Multi file run merges facts and rules`` () =
    // Двухфайловый запуск: факты из одного файла, правила из другого;
    // модель объединённой программы должна совпасть с однофайловой.
    let dir = csvTempDir ()
    try
        IO.File.WriteAllText(IO.Path.Combine(dir, "facts.dl"), "edge(a, b). edge(b, c).\n")
        IO.File.WriteAllText(IO.Path.Combine(dir, "rules.dl"), "path(X, Y) :- edge(X, Y).\npath(X, Z) :- path(X, Y), edge(Y, Z).\n")
        let two = Datalog.Cli.run [| "run"; IO.Path.Combine(dir, "facts.dl"); IO.Path.Combine(dir, "rules.dl") |]
        let one = Datalog.Cli.run [| "run"; IO.Path.Combine(dir, "facts.dl") |]
        Assert.Equal(0, fst two)
        // В объединённой модели появляются path-факты, в одиночной — нет.
        Assert.Contains("path(a, b)", snd two)
        Assert.DoesNotContain("path(", snd one)
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Multi file equivalent to single file`` () =
    // Инвариант: run f1 f2 == run конкатенации f1+f2 (roadmap C2).
    let dir = csvTempDir ()
    try
        let f1 = "edge(a, b). edge(b, c).\n"
        let f2 = "path(X, Y) :- edge(X, Y).\npath(X, Z) :- path(X, Y), edge(Y, Z).\n"
        IO.File.WriteAllText(IO.Path.Combine(dir, "f1.dl"), f1)
        IO.File.WriteAllText(IO.Path.Combine(dir, "f2.dl"), f2)
        IO.File.WriteAllText(IO.Path.Combine(dir, "both.dl"), f1 + f2)
        let multi = Datalog.Cli.run [| "run"; IO.Path.Combine(dir, "f1.dl"); IO.Path.Combine(dir, "f2.dl") |]
        let single = Datalog.Cli.run [| "run"; IO.Path.Combine(dir, "both.dl") |]
        Assert.Equal(fst single, fst multi)
        Assert.Equal(snd single, snd multi)
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Multi file cross-file negation cycle rejected`` () =
    // Цикл через not, замкнутый МЕЖДУ файлами: каждый файл по отдельности
    // стратифицируем, объединённая программа — нет. Check обязан ловить
    // именно объединённую программу (это главный смысл C2).
    let dir = csvTempDir ()
    try
        IO.File.WriteAllText(IO.Path.Combine(dir, "a.dl"), "q(X) :- edge(X, Y), not r(Y).\nedge(a, b).\n")
        IO.File.WriteAllText(IO.Path.Combine(dir, "b.dl"), "r(X) :- edge(X, Y), not q(Y).\n")
        let code, out = Datalog.Cli.run [| "check"; IO.Path.Combine(dir, "a.dl"); IO.Path.Combine(dir, "b.dl") |]
        Assert.Equal(2, code)
        Assert.Contains("нестратифицируем", out)
        // Поодиночке оба файла чисты — конфликт именно в объединении.
        let c1, _ = Datalog.Cli.run [| "check"; IO.Path.Combine(dir, "a.dl") |]
        let c2, _ = Datalog.Cli.run [| "check"; IO.Path.Combine(dir, "b.dl") |]
        Assert.Equal(0, c1); Assert.Equal(0, c2)
    finally IO.Directory.Delete(dir, true)


[<Fact>]
let ``Multi file parse error names the file`` () =
    // Parse-ошибка в мульти-режиме обязана указывать, КАКОЙ файл чинить.
    let dir = csvTempDir ()
    try
        IO.File.WriteAllText(IO.Path.Combine(dir, "good.dl"), "edge(a, b).\n")
        IO.File.WriteAllText(IO.Path.Combine(dir, "bad.dl"), "edge(a.\n")
        let code, out = Datalog.Cli.run [| "run"; IO.Path.Combine(dir, "good.dl"); IO.Path.Combine(dir, "bad.dl") |]
        Assert.Equal(2, code)
        Assert.Contains("bad.dl", out)
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Multi file csv duplicate predicate rejected`` () =
    // Один предикат — один CSV: дубль МЕЖДУ файлами ловится (kind=csv).
    let dir = csvTempDir ()
    try
        IO.File.WriteAllText(IO.Path.Combine(dir, "e1.csv"), "a,b\n")
        IO.File.WriteAllText(IO.Path.Combine(dir, "e2.csv"), "c,d\n")
        IO.File.WriteAllText(IO.Path.Combine(dir, "one.dl"), "@csv edge from \"e1.csv\".\n")
        IO.File.WriteAllText(IO.Path.Combine(dir, "two.dl"), "@csv edge from \"e2.csv\".\n")
        let code, out = Datalog.Cli.run [| "check"; IO.Path.Combine(dir, "one.dl"); IO.Path.Combine(dir, "two.dl") |]
        Assert.Equal(2, code)
        Assert.Contains("уже импортирован", out)
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Multi file csv each resolves from own directory`` () =
    // Оба файла имеют ОДНО имя csv, но в РАЗНЫХ каталогах — каждый резолвит
    // свой путь от своего каталога, конфликтов нет.
    let dir = csvTempDir ()
    try
        let sub1 = IO.Path.Combine(dir, "sub1")
        let sub2 = IO.Path.Combine(dir, "sub2")
        IO.Directory.CreateDirectory sub1 |> ignore
        IO.Directory.CreateDirectory sub2 |> ignore
        IO.File.WriteAllText(IO.Path.Combine(sub1, "e.csv"), "a,b\n")
        IO.File.WriteAllText(IO.Path.Combine(sub2, "e.csv"), "c,d\n")
        IO.File.WriteAllText(IO.Path.Combine(sub1, "one.dl"), "@csv edge1 from \"e.csv\".\n")
        IO.File.WriteAllText(IO.Path.Combine(sub2, "two.dl"), "@csv edge2 from \"e.csv\".\n")
        let code, out = Datalog.Cli.run [| "run"; IO.Path.Combine(sub1, "one.dl"); IO.Path.Combine(sub2, "two.dl") |]
        Assert.Equal(0, code)
        Assert.Contains("edge1(a, b)", out)
        Assert.Contains("edge2(c, d)", out)
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``CLI rejects stdin mixed with files`` () =
    // "-" нельзя смешивать с файлами (у stdin нет каталога для @csv).
    let dir = csvTempDir ()
    try
        IO.File.WriteAllText(IO.Path.Combine(dir, "f.dl"), "edge(a, b).\n")
        let code, out = Datalog.Cli.run [| "run"; IO.Path.Combine(dir, "f.dl"); "-" |]
        Assert.Equal(1, code)
        Assert.Contains("нельзя смешивать", out)
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Ask multi file with query flag treats all positionals as files`` () =
    // С --query позиционные аргументы — все файлы (обратная совместимость:
    // без флага второй позиционный = запрос, как раньше).
    let dir = csvTempDir ()
    try
        IO.File.WriteAllText(IO.Path.Combine(dir, "f1.dl"), "edge(a, b).\n")
        IO.File.WriteAllText(IO.Path.Combine(dir, "f2.dl"), "edge(b, c).\npath(X, Y) :- edge(X, Y).\n")
        let code, out = Datalog.Cli.run [| "ask"; IO.Path.Combine(dir, "f1.dl"); IO.Path.Combine(dir, "f2.dl"); "--query"; "?- path(X, Y)." |]
        Assert.Equal(0, code)
        Assert.Contains("path(b, c)", out)
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Golden multi file run text`` () =
    // Golden на пример из examples/ (факты + правила в разных файлах).
    let root = IO.Path.Combine(__SOURCE_DIRECTORY__, "..")
    assertGolden "run-multi-text" [| "run"; IO.Path.Combine(root, "examples", "multi_facts.dl"); IO.Path.Combine(root, "examples", "multi_rules.dl") |]

[<Fact>]
let ``Golden multi file ask json`` () =
    let root = IO.Path.Combine(__SOURCE_DIRECTORY__, "..")
    assertGolden "ask-multi-json" [| "ask"; IO.Path.Combine(root, "examples", "multi_facts.dl"); IO.Path.Combine(root, "examples", "multi_rules.dl"); "--query"; "?- reach(a, X)."; "-f"; "json" |]

// ------------------------------------------------------------
// Файловый ввод: --fact-file, --query-file (RQ-1)
// ------------------------------------------------------------

[<Fact>]
let ``parseArgs --fact-file fills FactFile field`` () =
    match Datalog.Cli.parseArgs [| "explain"; "prog.dl"; "--fact-file"; "fact.txt" |] with
    | Ok opts ->
        Assert.True(opts.Fact.IsNone, "Expected Fact to be None")
        Assert.True(opts.FactFile.IsSome, "Expected FactFile to be Some")
        Assert.Equal("fact.txt", opts.FactFile.Value)
    | Error _ -> Assert.True(false, "Expected Ok")

[<Fact>]
let ``parseArgs --query-file fills QueryFile field`` () =
    match Datalog.Cli.parseArgs [| "ask"; "prog.dl"; "--query-file"; "query.txt" |] with
    | Ok opts ->
        Assert.True(opts.Query.IsNone, "Expected Query to be None")
        Assert.True(opts.QueryFile.IsSome, "Expected QueryFile to be Some")
        Assert.Equal("query.txt", opts.QueryFile.Value)
    | Error _ -> Assert.True(false, "Expected Ok")

[<Fact>]
let ``parseArgs rejects both inline and file for fact`` () =
    match Datalog.Cli.parseArgs [| "explain"; "prog.dl"; "--fact"; "p(a)."; "--fact-file"; "fact.txt" |] with
    | Ok _ -> Assert.True(false, "Expected Error")
    | Error msg -> Assert.Contains("либо --fact, либо --fact-file", msg)

[<Fact>]
let ``parseArgs rejects both inline and file for query`` () =
    match Datalog.Cli.parseArgs [| "ask"; "prog.dl"; "--query"; "p(X)."; "--query-file"; "query.txt" |] with
    | Ok _ -> Assert.True(false, "Expected Error")
    | Error msg -> Assert.Contains("либо --query", msg)

// Позиционный факт/запрос тоже конфликтует с файлом (проверка по fact2/query2,
// а не только по --fact/-q): иначе файл молча игнорировался бы.
[<Fact>]
let ``parseArgs rejects positional fact with fact-file`` () =
    match Datalog.Cli.parseArgs [| "explain"; "prog.dl"; "p(a)."; "--fact-file"; "fact.txt" |] with
    | Ok _ -> Assert.True(false, "Expected Error")
    | Error msg -> Assert.Contains("--fact-file", msg)

[<Fact>]
let ``parseArgs rejects positional query with query-file`` () =
    match Datalog.Cli.parseArgs [| "ask"; "prog.dl"; "p(X)."; "--query-file"; "query.txt" |] with
    | Ok _ -> Assert.True(false, "Expected Error")
    | Error msg -> Assert.Contains("--query-file", msg)

[<Fact>]
let ``ask with non-existent query-file exits 1`` () =
    let prog = "p(a).\nq(X) :- p(X).\n"
    let progPath = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(progPath, prog)
    try
        let code, out = Datalog.Cli.run [| "ask"; progPath; "--query-file"; "/nonexistent/query.txt" |]
        Assert.Equal(1, code)
        Assert.Contains("query-file", out)
    finally IO.File.Delete(progPath)

[<Fact>]
let ``explain with non-existent fact-file exits 1`` () =
    let prog = "p(a).\n"
    let progPath = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(progPath, prog)
    try
        let code, out = Datalog.Cli.run [| "explain"; progPath; "--fact-file"; "/nonexistent/fact.txt" |]
        Assert.Equal(1, code)
        Assert.Contains("fact-file", out)
    finally IO.File.Delete(progPath)

[<Fact>]
let ``ask with query-file succeeds`` () =
    let prog = "p(a).\nq(X) :- p(X).\n"
    let progPath = IO.Path.GetTempFileName() + ".dl"
    let queryPath = IO.Path.GetTempFileName() + ".txt"
    IO.File.WriteAllText(progPath, prog)
    IO.File.WriteAllText(queryPath, "?- q(X).")
    try
        let code, out = Datalog.Cli.run [| "ask"; progPath; "--query-file"; queryPath |]
        Assert.Equal(0, code)
        Assert.Contains("q(a)", out)
    finally
        IO.File.Delete(progPath)
        IO.File.Delete(queryPath)

[<Fact>]
let ``explain with fact-file succeeds`` () =
    let prog = "p(a).\n"
    let progPath = IO.Path.GetTempFileName() + ".dl"
    let factPath = IO.Path.GetTempFileName() + ".txt"
    IO.File.WriteAllText(progPath, prog)
    IO.File.WriteAllText(factPath, "p(a).")
    try
        let code, out = Datalog.Cli.run [| "explain"; progPath; "--fact-file"; factPath |]
        Assert.Equal(0, code)
        Assert.Contains("p(a)", out)
    finally
        IO.File.Delete(progPath)
        IO.File.Delete(factPath)

[<Fact>]
let ``query-file with UTF-8 BOM is handled correctly`` () =
    let prog = "p(a).\nq(X) :- p(X).\n"
    let progPath = IO.Path.GetTempFileName() + ".dl"
    let queryPath = IO.Path.GetTempFileName() + ".txt"
    IO.File.WriteAllText(progPath, prog)
    // Write file with UTF-8 BOM
    let bomBytes = [| 0xEFuy; 0xBBuy; 0xBFuy |]
    let queryText = "?- q(X)."
    let queryBytes = Text.Encoding.UTF8.GetBytes(queryText)
    IO.File.WriteAllBytes(queryPath, Array.append bomBytes queryBytes)
    try
        let code, out = Datalog.Cli.run [| "ask"; progPath; "--query-file"; queryPath |]
        Assert.Equal(0, code)
        Assert.Contains("q(a)", out)
    finally
        IO.File.Delete(progPath)
        IO.File.Delete(queryPath)

[<Fact>]
let ``fact-file with UTF-8 BOM is handled correctly`` () =
    let prog = "p(a).\n"
    let progPath = IO.Path.GetTempFileName() + ".dl"
    let factPath = IO.Path.GetTempFileName() + ".txt"
    IO.File.WriteAllText(progPath, prog)
    // Write file with UTF-8 BOM
    let bomBytes = [| 0xEFuy; 0xBBuy; 0xBFuy |]
    let factText = "p(a)."
    let factBytes = Text.Encoding.UTF8.GetBytes(factText)
    IO.File.WriteAllBytes(factPath, Array.append bomBytes factBytes)
    try
        let code, out = Datalog.Cli.run [| "explain"; progPath; "--fact-file"; factPath |]
        Assert.Equal(0, code)
        Assert.Contains("p(a)", out)
    finally
        IO.File.Delete(progPath)
        IO.File.Delete(factPath)

[<Fact>]
let ``Golden ask with query-file`` () =
    let prog = "edge(a, b).\nedge(b, c).\npath(X, Y) :- edge(X, Y).\npath(X, Z) :- path(X, Y), edge(Y, Z).\n"
    let progPath = IO.Path.GetTempFileName() + ".dl"
    let queryPath = IO.Path.GetTempFileName() + ".txt"
    IO.File.WriteAllText(progPath, prog)
    IO.File.WriteAllText(queryPath, "?- path(a, Y).")
    try
        assertGolden "ask-queryfile" [| "ask"; progPath; "--query-file"; queryPath |]
    finally
        IO.File.Delete(progPath)
        IO.File.Delete(queryPath)

[<Fact>]
let ``Golden explain with fact-file`` () =
    let prog = "edge(a, b).\nedge(b, c).\npath(X, Y) :- edge(X, Y).\npath(X, Z) :- path(X, Y), edge(Y, Z).\n"
    let progPath = IO.Path.GetTempFileName() + ".dl"
    let factPath = IO.Path.GetTempFileName() + ".txt"
    IO.File.WriteAllText(progPath, prog)
    IO.File.WriteAllText(factPath, "path(a, c).")
    try
        assertGolden "explain-factfile" [| "explain"; progPath; "--fact-file"; factPath |]
    finally
        IO.File.Delete(progPath)
        IO.File.Delete(factPath)


/// Детерминированный PRNG (xorshift64*) — свой, без зависимостей;
/// фиксированные seed'ы делают прогон воспроизводимым.
type private FuzzRng(seedV: int64) =
    let mutable state = if seedV = 0L then 88172645463325252L else seedV
    member _.NextUInt64() : uint64 =
        let mutable x = state
        x <- x ^^^ (x >>> 12)
        x <- x ^^^ (x <<< 25)
        x <- x ^^^ (x >>> 27)
        state <- x
        uint64 x * 2685821657736338717UL
    member this.NextInt(maxExclusive: int) : int =
        int (this.NextUInt64() % uint64 maxExclusive)
    member this.Pick(items: string[]) : string = items.[this.NextInt items.Length]
    member this.Chance(p: int, q: int) : bool = this.NextInt q < p

/// Экранирование ввода для сообщения об ошибке (без зависимостей).
let private fuzzEscape (s: string) =
    s.Replace("\\", "\\\\").Replace("\n", "\\n").Replace("\r", "\\r").Replace("\t", "\\t")

/// Мусорные входы: смесь токенов языка и случайного шума.
let private fuzzInputs (rng: FuzzRng) (count: int) : string list =
    let alphabet =
        [| "a"; "b"; "X"; "Y"; "_"; "1"; "42"; "-7"; "\"s\""; "("; ")"; ","; "."
           ":-"; "?-"; "not"; "="; "!="; "<"; ">"; "+"; "-"; "*"; "mod"; "%c\n"
           "count"; "sum"; "min"; "max"; "avg"; "\n"; " "; "19.99"; "0.5"; "µ"; "🔥" |]
    let noiseChars = [| 'a'; 'X'; '1'; '('; ')'; ','; '.'; ' '; '\n'; '"'; ':'; '-' |]
    List.init count (fun _ ->
        let sb = Text.StringBuilder()
        let len = 1 + rng.NextInt 60
        for _ = 1 to len do
            if rng.Chance(7, 10) then sb.Append(rng.Pick alphabet) |> ignore
            else sb.Append(noiseChars.[rng.NextInt noiseChars.Length]) |> ignore
        sb.ToString())

/// Мутации валидных программ: «похожие на настоящие» входы — ошибки
/// парсера прячутся именно в них, а не в чистом шуме.
let private fuzzMutations (rng: FuzzRng) (count: int) : string list =
    let seeds =
        [ "edge(a, b). edge(b, c).\npath(X, Y) :- edge(X, Y).\npath(X, Z) :- path(X, Y), edge(Y, Z).\ndeg(N) :- count(edge(X, Y), N).\n:- edge(a, d).\n"
          "p(X) :- q(X), X > 3, Y = X + 1.\nq(1). q(5).\n"
          "item(box, 10). item(bag, 20).\ncost(A, C) :- item(A, C).\nsum(I, S) :- sum(item(X, Y), Y, S).\n"
          "p(X, Y) :- edge(X, Y), not skipped(X).\nedge(a, b). skipped(a).\n" ]
    let ops = [| "del"; "dup"; "swap"; "ins"; "cut" |]
    List.init count (fun _ ->
        let baseStr = seeds.[rng.NextInt seeds.Length]
        let cs = baseStr.ToCharArray()
        if cs.Length = 0 then baseStr
        else
            let op = rng.Pick ops
            let i = rng.NextInt cs.Length
            match op with
            | "del" -> String(Array.removeAt i cs)
            | "dup" ->
                let r = Array.copy cs
                r.[i] <- cs.[min (i + 1) (cs.Length - 1)]
                String r
            | "swap" ->
                let j = rng.NextInt cs.Length
                let r = Array.copy cs
                let t = r.[i]
                r.[i] <- r.[j]
                r.[j] <- t
                String r
            | "ins" ->
                let noise = [| '('; ')'; ','; '.'; '"'; ':'; '-'; '?'; '1'; 'X' |]
                String(Array.insertAt i noise.[rng.NextInt noise.Length] cs)
            | _ -> baseStr.Substring(0, i + 1))

[<Fact>]
let ``Fuzz parser never throws on garbage and mutations`` () =
    // A1 (roadmap, трек A): случайный ввод никогда не роняет процесс —
    // только ParseError. 4 фиксированных seed'а; при падении сообщение
    // содержит seed, номер случая и экранированный ввод — воспроизводимость.
    let seeds = [| 20260924L; 88172645463325252L; 123456789L; 987654321L |]
    let cases = 300
    for seedV in seeds do
        let rng = FuzzRng seedV
        let inputs = fuzzInputs rng cases @ fuzzMutations rng cases
        let mutable idx = 0
        for input in inputs do
            idx <- idx + 1
            try
                match parseProgram input with
                | Ok _ -> ()
                | Error errs ->
                    // Позиции всех ошибок обязаны быть валидны (1-based).
                    for e in errs do
                        Assert.True(
                            (e.Line >= 1 && e.Column >= 1),
                            $"seed={seedV} #{idx}: позиция {e.Line}/{e.Column}, ввод={fuzzEscape input}"
                        )
                // Цели запроса через тот же вход тоже не роняют.
                match parseQueryText input with Ok _ -> () | Error _ -> ()
            with ex ->
                Assert.True(
                    false,
                    $"seed={seedV} #{idx}: ИСКЛЮЧЕНИЕ {ex.GetType().Name}: {ex.Message}; ввод={fuzzEscape input}"
                )




// ------------------------------------------------------------
// Property-based: генератор безопасных программ (A2, трек A, P3)
// ------------------------------------------------------------

/// Сгенерировать случайную БЕЗОПАСНУЮ программу (safe по построению):
/// - базовые предикаты b0..b{K-1} — только факты (константы/целые);
/// - производные d0..d{M-1} — только правила; тело пишется слева направо
///   с отслеживанием связанных переменных — тот же алгоритм, что
///   Checks.checkBody (Pos связывает новые, not/сравнения/агрегаты/
///   арифметика только читают связанное);
/// - not и агрегаты читают ТОЛЬКО базовые предикаты: базовые ни от чего
///   не зависят, поэтому циклов через отрицание нет — программа
///   стратифицируема по построению (B3: check обязан пропускать);
/// - голова использует только переменные Pos-целей и результаты
///   арифметики/агрегатов (range restriction из Checks.checkRule;
///   Eq-связывание сознательно не генерируется — в posVars не входит).
/// Инвариант генератора: buildDatabase обязан вернуть Ok.
let private propGenProgram (rng: FuzzRng) : string =
    let consts = [| "ca"; "cb"; "cc" |]
    let intConsts = [| 0L; 1L; 2L; 3L; 5L |]
    let pickInt () = intConsts.[rng.NextInt intConsts.Length]
    let varNames = [| "A"; "B"; "C"; "D"; "E" |]
    let sb = Text.StringBuilder()

    // --- базовые предикаты: только факты, арность 2 (константа, число) ---
    let bases = [ for i in 0 .. 1 + rng.NextInt 2 -> $"b{i}" ]      // 2..3 предиката
    for p in bases do
        for _ in 1 .. 2 + rng.NextInt 4 do                           // 2..5 фактов
            let t0 = if rng.Chance(4, 5) then Const (rng.Pick consts) else Int (pickInt ())
            let t1 = if rng.Chance(4, 5) then Int (pickInt ()) else Const (rng.Pick consts)
            sb.AppendLine($"{p}({t0}, {t1}).") |> ignore

    // --- производные предикаты: только правила ---
    let ders = [ for i in 0 .. rng.NextInt 3 -> $"d{i}" ]           // 1..3 предиката
    let dArity = ders |> List.map (fun p -> p, 1 + rng.NextInt 2) |> Map.ofList
    let arityOf p = if List.contains p bases then 2 else Map.find p dArity
    let allPreds = Array.ofList (bases @ ders)
    let basePreds = Array.ofList bases

    for p in ders do
        for _ in 1 .. 1 + rng.NextInt 2 do                           // 1..2 правила
            let body = ResizeArray<Lit>()
            let bound = ResizeArray<Name>()       // связанные на момент (safety)
            let headSafe = ResizeArray<Name>()    // допустимые в голове (RR)
            // ref-ячейка: mutable нельзя захватывать замыканиями (freshVar).
            let nextVar = ref 0
            let freshVar () =
                let v = varNames.[!nextVar]
                incr nextVar
                v
            let canFresh () = !nextVar < varNames.Length
            let someBound () = Var bound.[rng.NextInt bound.Count]
            let intOrBound () =
                if bound.Count > 0 && rng.Chance(5, 10) then someBound () else Int (pickInt ())

            // Тело: первая цель всегда Pos (гарантия непустого headSafe),
            // далее Pos либо читающие литералы (not/агрегат/арифметика/сравнение).
            for g = 1 to 2 + rng.NextInt 3 do                        // 2..4 целей
                if g = 1 || rng.Chance(6, 10) then
                    // Pos-цель: любой предикат; термы — новая/bound/ground.
                    let p' = rng.Pick allPreds
                    let terms =
                        [ for _ in 1 .. arityOf p' do
                            let r = rng.NextInt 10
                            if r < 3 && canFresh () then Var (freshVar ())
                            elif r < 6 && bound.Count > 0 then someBound ()
                            elif r < 8 then Const (rng.Pick consts)
                            else Int (pickInt ()) ]
                    for t in terms do
                        match t with
                        | Var v when not (bound.Contains v) -> bound.Add v
                        | _ -> ()
                    // Переменные Pos-цели допустимы в голове (range restriction).
                    for t in terms do
                        match t with
                        | Var v when not (headSafe.Contains v) -> headSafe.Add v
                        | _ -> ()
                    body.Add (Pos { Predicate = p'; Terms = terms })
                else
                    match rng.NextInt 10 with
                    | k when k < 3 && bound.Count > 0 ->
                        // not: только базовый предикат, термы — bound/ground.
                        let p' = rng.Pick basePreds
                        let terms =
                            [ for _ in 1 .. arityOf p' do
                                if rng.Chance(7, 10) then someBound ()
                                elif rng.Chance(5, 10) then Const (rng.Pick consts)
                                else Int (pickInt ()) ]
                        body.Add (Neg { Predicate = p'; Terms = terms })
                    | k when k < 5 ->
                        // count(базовый шаблон, R): R — новая Var или Int.
                        let p' = rng.Pick basePreds
                        let terms =
                            [ for _ in 1 .. arityOf p' do
                                if rng.Chance(6, 10) && bound.Count > 0 then someBound ()
                                else Const (rng.Pick consts) ]
                        let res = if canFresh () then Var (freshVar ()) else Int (pickInt ())
                        body.Add (Count ({ Predicate = p'; Terms = terms }, res))
                        match res with
                        | Var v -> bound.Add v; headSafe.Add v
                        | _ -> ()
                    | k when k < 6 && canFresh () ->
                        // sum(шаблон, Col, R): Col — Var шаблона (scoped).
                        let p' = rng.Pick basePreds
                        let col = freshVar ()
                        let other = if bound.Count > 0 && rng.Chance(5, 10) then someBound () else Const (rng.Pick consts)
                        let terms = if rng.Chance(5, 10) then [Var col; other] else [other; Var col]
                        let res = if canFresh () then Var (freshVar ()) else Int (pickInt ())
                        body.Add (Sum ({ Predicate = p'; Terms = terms }, Var col, res))
                        match res with
                        | Var v -> bound.Add v; headSafe.Add v
                        | _ -> ()
                    | k when k < 7 ->
                        // Арифметика: R = L op Rr (операнды связаны; mod 0
                        // и переполнение → литерал ложен, fail-closed).
                        let op =
                            match rng.NextInt 4 with
                            | 0 -> Add | 1 -> Sub | 2 -> Mul | _ -> Mod
                        let res = if canFresh () then Var (freshVar ()) else Int (pickInt ())
                        body.Add (Arith (res, op, intOrBound (), intOrBound ()))
                        match res with
                        | Var v -> bound.Add v; headSafe.Add v
                        | _ -> ()
                    | _ ->
                        // Сравнение Lt/Gt/Neq: обе стороны связаны.
                        let l, r = intOrBound (), intOrBound ()
                        body.Add (match rng.NextInt 3 with 0 -> Lt (l, r) | 1 -> Gt (l, r) | _ -> Neq (l, r))

            // Голова: только переменные Pos-целей/результатов (RR) или константы.
            let headTerms =
                [ for _ in 1 .. arityOf p do
                    if headSafe.Count = 0 then Const (rng.Pick consts)
                    else Var headSafe.[rng.NextInt headSafe.Count] ]
            let rule = { Head = { Predicate = p; Terms = headTerms }; Body = List.ofSeq body; Source = None }
            sb.AppendLine($"{rule}.") |> ignore
    sb.ToString()

/// Переставить Pos-цели внутри максимальных Pos-блоков тела (между
/// не-Pos литералами порядок менять нельзя — safety слева направо).
/// Fisher–Yates на FuzzRng. Возвращает None, если переставлять нечего.
let private propShufflePosBlocks (rng: FuzzRng) (rules: Rule list) : Rule list option =
    let shuffle (lits: Lit list) : Lit list =
        let arr = Array.ofList lits
        for i = arr.Length - 1 downto 1 do
            let j = rng.NextInt (i + 1)
            let t = arr.[i]
            arr.[i] <- arr.[j]
            arr.[j] <- t
        List.ofArray arr
    // ref-ячейка: mutable нельзя захватывать замыканиями (List.map/Seq.collect).
    let changed = ref false
    let rules' =
        rules
        |> List.map (fun r ->
            // Тело → последовательность блоков: максимальные Pos-блоки
            // и одиночные не-Pos литералы (их порядок фиксирован).
            let blocks = ResizeArray<Lit list>()
            let mutable cur = ResizeArray<Lit>()
            for lit in r.Body do
                match lit with
                | Pos _ -> cur.Add lit
                | _ ->
                    blocks.Add (List.ofSeq cur)
                    cur <- ResizeArray<Lit>()
                    blocks.Add [lit]
            blocks.Add (List.ofSeq cur)
            let body' =
                blocks
                |> Seq.collect (fun block ->
                    if block.Length > 1 && (match block.Head with Pos _ -> true | _ -> false) then
                        changed := true
                        shuffle block
                    else block)
                |> List.ofSeq
            { r with Body = body' })
    if !changed then Some rules' else None

[<Fact>]
let ``Property: generated programs are safe and both evaluators agree`` () =
    // A2 (roadmap, трек A): на случайных безопасных программах:
    //  1) buildDatabase обязан вернуть Ok (safe по построению, стратифицируема);
    //  2) materialize не падает (Ok, без исключений);
    //  3) semi-naive == naive — модели совпадают побитово.
    let seeds = [| 20260925L; 4242424242L; 2027L; 555555555L |]
    let cases = 120
    let limits = { MaxFacts = 100000; MaxIterations = 10000; TimeoutMs = 10000 }
    for seedV in seeds do
        let rng = FuzzRng seedV
        for i = 1 to cases do
            let prog = propGenProgram rng
            match Datalog.Cli.buildDatabase prog with
            | Error (kind, msg) ->
                Assert.True(false, $"seed={seedV} #{i}: генератор выдал небезопасную программу ({kind}): {msg}\n{prog}")
            | Ok db ->
                match materialize db limits, materializeNaiveForTests db limits with
                | Ok semi, Ok naive ->
                    Assert.True((semi = naive), $"seed={seedV} #{i}: semi-naive != naive\n{prog}")
                | Ok _, Error e ->
                    Assert.True(false, $"seed={seedV} #{i}: naive упал: {e}\n{prog}")
                | Error e, _ ->
                    Assert.True(false, $"seed={seedV} #{i}: semi-naive упал: {e}\n{prog}")

[<Fact>]
let ``Property: model does not depend on order of Pos goals`` () =
    // A2: ответы вычислителя не зависят от порядка Pos-целей в теле правил.
    // Перестановка — только внутри максимальных Pos-блоков (не-Pos литералы
    // держат safety-порядок). Модель переставленной программы обязана
    // совпадать с исходной побитово.
    let seeds = [| 20260925L; 4242424242L; 2027L; 555555555L |]
    let cases = 120
    let limits = { MaxFacts = 100000; MaxIterations = 10000; TimeoutMs = 10000 }
    for seedV in seeds do
        let rng = FuzzRng seedV
        for i = 1 to cases do
            let prog = propGenProgram rng
            match Datalog.Cli.buildDatabase prog with
            | Error (kind, msg) ->
                Assert.True(false, $"seed={seedV} #{i}: генератор выдал небезопасную программу ({kind}): {msg}\n{prog}")
            | Ok db ->
                // Перестановка тех же правил (db.Rules при добавлении — :: в голове).
                let shuffled = propShufflePosBlocks rng (List.rev db.Rules)
                match shuffled with
                | None -> ()   // переставлять нечего (нет Pos-блоков > 1) — пропуск
                | Some rules' ->
                    let db' = { db with Rules = rules' }
                    match materialize db limits, materialize db' limits with
                    | Ok m1, Ok m2 ->
                        Assert.True((m1 = m2), $"seed={seedV} #{i}: модель изменилась от перестановки Pos-целей\n--- исходная ---\n{prog}")
                    | Ok _, Error e ->
                        Assert.True(false, $"seed={seedV} #{i}: переставленная программа упала: {e}\n{prog}")
                    | Error e, _ ->
                        Assert.True(false, $"seed={seedV} #{i}: исходная программа упала: {e}\n{prog}")

[<Fact>]
let ``Property: queries over random programs give stable ground answers`` () =
    // A2: запрос с ground-целями поверх случайной программы не падает
    // и даёт ответ, согласующийся с моделью: атом первой цели присутствует
    // в модели <=> запрос непуст. Ответ = Set.contains поверх полной
    // материализации (см. Evaluator.query), поэтому консистентность
    // «запрос vs модель» — прямой инвариант вычислителя.
    let seeds = [| 20260925L; 4242424242L; 2027L; 555555555L |]
    let cases = 120
    let limits = { MaxFacts = 100000; MaxIterations = 10000; TimeoutMs = 10000 }
    let consts = [| "ca"; "cb"; "cc" |]
    let intConsts = [| 0L; 1L; 2L; 3L; 5L |]
    for seedV in seeds do
        let rng = FuzzRng seedV
        for i = 1 to cases do
            let prog = propGenProgram rng
            match Datalog.Cli.buildDatabase prog with
            | Error (kind, msg) ->
                Assert.True(false, $"seed={seedV} #{i}: генератор выдал небезопасную программу ({kind}): {msg}\n{prog}")
            | Ok db ->
                // Ground-запрос из 1..2 Pos-целей: существующий факт базы
                // (истинная цель) либо синтетический атом того же предиката
                // со случайными ground-термами (почти всегда ложный).
                // Ground-цели всегда safe — переменных нет вовсе.
                let factArr = db.Facts |> Array.ofSeq
                let pickInt () = intConsts.[rng.NextInt intConsts.Length]
                if factArr.Length > 0 then
                    let nGoals = 1 + rng.NextInt 2
                    let goals =
                        [ for _ in 1 .. nGoals do
                            let f = factArr.[rng.NextInt factArr.Length]
                            if rng.Chance(7, 10) then Pos f
                            else
                                let terms =
                                    f.Terms |> List.map (fun t ->
                                        match t with Const _ -> Const (rng.Pick consts) | _ -> Int (pickInt ()))
                                Pos { f with Terms = terms } ]
                    let q = { Goals = goals }
                    let model = materialize db limits
                    let answers = query db q limits
                    match model, answers with
                    | Ok facts, Ok ans ->
                        // Ожидание: конъюнкция ground-целей истинна на модели
                        // <=> существует факт, унифицируемый с первой целью,
                        // и для второй (все термы ground) — Set.contains.
                        let goalTrue (g: Lit) =
                            match g with
                            | Pos a -> facts |> Set.exists (fun f -> f = a)
                            | _ -> false
                        let expected = goals |> List.forall goalTrue
                        let actual = not ans.IsEmpty
                        let expectedWord = if expected then "истинен" else "ложен"
                        Assert.True(
                            (expected = actual),
                            $"seed={seedV} #{i}: запрос {q} дал {ans.Length} ответов, а по модели он {expectedWord}\n{prog}")
                    | Ok _, Error e ->
                        Assert.True(false, $"seed={seedV} #{i}: запрос упал: {e}\n{prog}")
                    | Error e, _ ->
                        Assert.True(false, $"seed={seedV} #{i}: материализация упала: {e}\n{prog}")

// ============================================================
// RQ-4: factsHash в stats
// ============================================================

[<Fact>]
let ``RQ-4: same facts in different order have same hash`` () =
    // Один набор фактов, загруженный в РАЗНОМ порядке файлов/строк,
    // даёт РАВНЫЙ factsHash.
    let prog1 = "edge(a, b).\nedge(b, c).\nedge(c, d)."
    let prog2 = "edge(c, d).\nedge(a, b).\nedge(b, c)."
    let limits = Limits.Default
    match Datalog.Cli.buildDatabase prog1, Datalog.Cli.buildDatabase prog2 with
    | Ok db1, Ok db2 ->
        match materializeWithStats db1 limits, materializeWithStats db2 limits with
        | Ok (_, stats1), Ok (_, stats2) ->
            Assert.Equal(stats1.FactsHash, stats2.FactsHash)
        | _ -> Assert.True(false, "Materialization failed")
    | _ -> Assert.True(false, "Database build failed")

[<Fact>]
let ``RQ-4: adding a fact changes hash`` () =
    // Добавление факта → хеш меняется
    let prog1 = "edge(a, b).\nedge(b, c)."
    let prog2 = "edge(a, b).\nedge(b, c).\nedge(c, d)."
    let limits = Limits.Default
    match Datalog.Cli.buildDatabase prog1, Datalog.Cli.buildDatabase prog2 with
    | Ok db1, Ok db2 ->
        match materializeWithStats db1 limits, materializeWithStats db2 limits with
        | Ok (_, stats1), Ok (_, stats2) ->
            Assert.NotEqual<string>(stats1.FactsHash, stats2.FactsHash)
        | _ -> Assert.True(false, "Materialization failed")
    | _ -> Assert.True(false, "Database build failed")

[<Fact>]
let ``RQ-4: empty program gives non-empty hash`` () =
    // Пустая программа → непустой хеш (ровно 16 hex-символов)
    let prog = ""
    let limits = Limits.Default
    match Datalog.Cli.buildDatabase prog with
    | Ok db ->
        match materializeWithStats db limits with
        | Ok (_, stats) ->
            Assert.Equal(16, stats.FactsHash.Length)
            // Хеш должен быть валидным hex (только символы [0-9a-f])
            let isValidHex = stats.FactsHash |> String.forall (fun c -> c >= '0' && c <= '9' || c >= 'a' && c <= 'f')
            Assert.True(isValidHex, $"Hash is not valid hex: {stats.FactsHash}")
        | _ -> Assert.True(false, "Materialization failed")
    | _ -> Assert.True(false, "Database build failed")

[<Fact>]
let ``RQ-4: factsToJson includes factsHash field`` () =
    // factsToJson facts (Some stats) содержит поле factsHash (16 hex-символов)
    let prog = "p(a).\np(b).\nq(1, 2)."
    let limits = Limits.Default
    match Datalog.Cli.buildDatabase prog with
    | Ok db ->
        match materializeWithStats db limits with
        | Ok (facts, stats) ->
            let json = Datalog.Renderer.factsToJson ((facts |> Set.toList)) (Some stats)
            let doc = JsonDocument.Parse(json)
            let root = doc.RootElement
            // Проверить наличие поля stats.factsHash
            let mutable statsElement = JsonElement()
            Assert.True(root.TryGetProperty("stats", &statsElement))
            let statsObj = root.GetProperty("stats")
            let mutable hashElement = JsonElement()
            Assert.True(statsObj.TryGetProperty("factsHash", &hashElement))
            let hashValue = (statsObj.GetProperty("factsHash")).GetString()
            Assert.Equal(16, hashValue.Length)
            let isValidHex = hashValue |> String.forall (fun c -> c >= '0' && c <= '9' || c >= 'a' && c <= 'f')
            Assert.True(isValidHex, $"factsHash is not valid hex: {hashValue}")
        | _ -> Assert.True(false, "Materialization failed")
    | _ -> Assert.True(false, "Database build failed")

// ============================================================
// RQ-2: ask --queries-file — N запросов, одна материализация
// ============================================================

[<Fact>]
let ``RQ-2: --queries-file with multiple queries`` () =
    // Тест: файл с 3+ запросами (рекурсивный + с not + пустой ответ).
    // Пустые строки и %-комментарии игнорируются.
    let prog = """
path(a, b).
path(b, c).
path(a, X) :- path(a, Y), path(Y, X).

safe(X) :- path(X, _), not bad(X).
bad(b).

edge(1, 2).
edge(2, 3).
"""
    let queries = """
% Комментарий: первый запрос
?- path(a, X).

% Пустая строка ниже будет проигнорирована

?- safe(X).
?- edge(5, 6).
"""

    let tmpFile = IO.Path.GetTempFileName()
    let tmpProgFile = IO.Path.GetTempFileName()
    try
        IO.File.WriteAllText(tmpFile, queries)
        IO.File.WriteAllText(tmpProgFile, prog)

        let result = Datalog.Cli.run [| "ask"; tmpProgFile; "--queries-file"; tmpFile; "-f"; "json" |]

        // 1. Проверить код выхода 0 (успех)
        let code, output = result
        Assert.Equal(0, code)

        // 2. Разобрать JSON
        let doc = JsonDocument.Parse(output)
        let root = doc.RootElement

        // 3. Проверить структуру: ok=true
        Assert.True(root.GetProperty("ok").GetBoolean())

        // 4. Проверить results array
        let results = root.GetProperty("results")
        Assert.True(results.ValueKind = JsonValueKind.Array)

        // Ожидаем 3 запроса
        let resultList = results.EnumerateArray() |> List.ofSeq
        Assert.Equal(3, resultList.Length)

        // 5. Проверить, что каждый результат имеет необходимые поля
        for result in resultList do
            let mutable elem = JsonElement()
            Assert.True(result.TryGetProperty("query", &elem))
            Assert.True(result.TryGetProperty("answers", &elem))
            Assert.True(result.TryGetProperty("elapsedMs", &elem))

        // 6. Проверить stats
        let mutable statsElem = JsonElement()
        Assert.True(root.TryGetProperty("stats", &statsElem))

        // 7. Проверить ответы для каждого запроса
        let queries = resultList |> List.map (fun r -> r.GetProperty("query").GetString())
        Assert.Contains("?- path(a, X).", queries)
        Assert.Contains("?- safe(X).", queries)
        Assert.Contains("?- edge(5, 6).", queries)

    finally
        IO.File.Delete(tmpFile)
        IO.File.Delete(tmpProgFile)

[<Fact>]
let ``RQ-2: --queries-file JSON schema has per-query elapsedMs`` () =
    // Проверить, что каждый результат имеет поле elapsedMs.
    let prog = "p(a).\nq(b)."
    let queries = "?- p(X).\n?- q(X)."

    let tmpProgFile = IO.Path.GetTempFileName()
    let tmpQueriesFile = IO.Path.GetTempFileName()
    try
        IO.File.WriteAllText(tmpProgFile, prog)
        IO.File.WriteAllText(tmpQueriesFile, queries)

        let result = Datalog.Cli.run [| "ask"; tmpProgFile; "--queries-file"; tmpQueriesFile; "-f"; "json" |]
        let code, output = result
        Assert.Equal(0, code)

        let doc = JsonDocument.Parse(output)
        let root = doc.RootElement
        let results = root.GetProperty("results").EnumerateArray() |> List.ofSeq

        // Проверить, что в каждом результате есть elapsedMs (число)
        for result in results do
            let elapsedMs = result.GetProperty("elapsedMs")
            Assert.True(elapsedMs.ValueKind = JsonValueKind.Number)
            let ms = elapsedMs.GetInt64()
            Assert.True(ms >= 0L)

    finally
        IO.File.Delete(tmpProgFile)
        IO.File.Delete(tmpQueriesFile)

[<Fact>]
let ``RQ-2: --queries-file text format`` () =
    // Проверить, что текстовый формат выводит:
    // "Запрос: <q>" + ответы + общая статистика (без --stats)
    let prog = "p(a).\np(b).\nq(1)."
    let queries = "?- p(X).\n?- q(X).\n?- p(c)."

    let tmpProgFile = IO.Path.GetTempFileName()
    let tmpQueriesFile = IO.Path.GetTempFileName()
    try
        IO.File.WriteAllText(tmpProgFile, prog)
        IO.File.WriteAllText(tmpQueriesFile, queries)

        let result = Datalog.Cli.run [| "ask"; tmpProgFile; "--queries-file"; tmpQueriesFile |]
        let code, output = result
        Assert.Equal(0, code)

        // Проверить наличие строк "Запрос:"
        Assert.Contains("Запрос:", output)

        // Должно быть 3 запроса
        let queryCount = output |> Seq.indexed |> Seq.filter (fun (_, c) -> c = 'З') |> Seq.length
        Assert.True(queryCount >= 3)

        // Последняя строка должна содержать "Статистика:" (когда не задан --stats, он не печатается в выводе)
        // На самом деле, при отсутствии --stats, статистика не печатается для пакетного режима
        // Проверим наличие "Ответы:" или "Нет."
        Assert.True(output.Contains("Ответы:") || output.Contains("Нет."))

    finally
        IO.File.Delete(tmpProgFile)
        IO.File.Delete(tmpQueriesFile)

[<Fact>]
let ``RQ-2: --queries-file ignores empty lines and % comments`` () =
    // Проверить, что пустые строки и комментарии игнорируются.
    let prog = "p(1).\nq(2)."
    let queries = """
% Комментарий в начале
?- p(X).

% Еще комментарий

?- q(X).
% Комментарий в конце
"""

    let tmpProgFile = IO.Path.GetTempFileName()
    let tmpQueriesFile = IO.Path.GetTempFileName()
    try
        IO.File.WriteAllText(tmpProgFile, prog)
        IO.File.WriteAllText(tmpQueriesFile, queries)

        let result = Datalog.Cli.run [| "ask"; tmpProgFile; "--queries-file"; tmpQueriesFile; "-f"; "json" |]
        let code, output = result
        Assert.Equal(0, code)

        let doc = JsonDocument.Parse(output)
        let resultList = doc.RootElement.GetProperty("results").EnumerateArray() |> List.ofSeq

        // Должно быть ровно 2 запроса (пустые строки и комментарии проигнорированы)
        Assert.Equal(2, resultList.Length)

    finally
        IO.File.Delete(tmpProgFile)
        IO.File.Delete(tmpQueriesFile)

[<Fact>]
let ``RQ-2: --queries-file with parse error`` () =
    // Проверить обработку ошибки парсинга.
    let prog = "p(a)."
    let queries = "?- p(X).\n?- invalid syntax here\n?- p(a)."

    let tmpProgFile = IO.Path.GetTempFileName()
    let tmpQueriesFile = IO.Path.GetTempFileName()
    try
        IO.File.WriteAllText(tmpProgFile, prog)
        IO.File.WriteAllText(tmpQueriesFile, queries)

        let result = Datalog.Cli.run [| "ask"; tmpProgFile; "--queries-file"; tmpQueriesFile |]
        let code, output = result

        // Ошибка парсинга → exit 1
        Assert.Equal(1, code)
        Assert.Contains("parse", output)
        Assert.Contains("строка 2", output)

    finally
        IO.File.Delete(tmpProgFile)
        IO.File.Delete(tmpQueriesFile)

[<Fact>]
let ``RQ-2: --queries-file not allowed with single query`` () =
    // Проверить, что нельзя одновременно задавать одиночный запрос и --queries-file.
    let prog = "p(a)."
    let queries = "?- p(X)."

    let tmpProgFile = IO.Path.GetTempFileName()
    let tmpQueriesFile = IO.Path.GetTempFileName()
    try
        IO.File.WriteAllText(tmpProgFile, prog)
        IO.File.WriteAllText(tmpQueriesFile, queries)

        // Одновременно задано -q и --queries-file
        let result = Datalog.Cli.run [| "ask"; tmpProgFile; "-q"; "?- p(X)."; "--queries-file"; tmpQueriesFile |]
        let code, output = result

        // Usage ошибка → exit 1
        Assert.Equal(1, code)

    finally
        IO.File.Delete(tmpProgFile)
        IO.File.Delete(tmpQueriesFile)

[<Fact>]
let ``Golden: RQ-2 ask --queries-file text`` () =
    let prog = """
path(a, b).
path(b, c).
path(a, X) :- path(a, Y), path(Y, X).
"""
    let queries = """
?- path(a, X).
?- path(z, X).
?- path(b, c).
"""
    let progPath = IO.Path.GetTempFileName()
    let queriesPath = IO.Path.GetTempFileName()
    try
        IO.File.WriteAllText(progPath, prog)
        IO.File.WriteAllText(queriesPath, queries)
        assertGoldenNormPath "ask-queries-file-text" [| "ask"; progPath; "--queries-file"; queriesPath |]
    finally
        IO.File.Delete(progPath)
        IO.File.Delete(queriesPath)

[<Fact>]
let ``Golden: RQ-5 explain with negations and aggregates (text)`` () =
    let prog = """
person(alice).
person(bob).
person(charlie).
active(alice).
active(bob).
inactive(X) :- person(X), not active(X).
inactive_count(N) :- count(inactive(X), N).
"""
    let progPath = IO.Path.GetTempFileName() + ".dl"
    try
        IO.File.WriteAllText(progPath, prog)
        assertGolden "explain-negation" [| "explain"; progPath; "inactive(charlie)" |]
    finally
        IO.File.Delete(progPath)

[<Fact>]
let ``Golden: RQ-5 explain with negations and aggregates (json)`` () =
    let prog = """
person(alice).
person(bob).
person(charlie).
active(alice).
active(bob).
inactive(X) :- person(X), not active(X).
inactive_count(N) :- count(inactive(X), N).
"""
    let progPath = IO.Path.GetTempFileName() + ".dl"
    try
        IO.File.WriteAllText(progPath, prog)
        assertGolden "explain-negation-json" [| "explain"; progPath; "inactive(charlie)"; "-f"; "json" |]
    finally
        IO.File.Delete(progPath)

// Отдельно: агрегат в дереве вывода (count) — text и json. Объясняем факт,
// выведенный через агрегат, чтобы покрыть ветку пометки count(...) = N.
[<Fact>]
let ``Golden: RQ-5 explain aggregate in tree (text)`` () =
    let prog = """
person(alice).
person(bob).
person(charlie).
active(alice).
active(bob).
inactive(X) :- person(X), not active(X).
inactive_count(N) :- count(inactive(X), N).
"""
    let progPath = IO.Path.GetTempFileName() + ".dl"
    try
        IO.File.WriteAllText(progPath, prog)
        assertGolden "explain-aggregate" [| "explain"; progPath; "inactive_count(1)" |]
    finally
        IO.File.Delete(progPath)

[<Fact>]
let ``Golden: RQ-5 explain aggregate in tree (json)`` () =
    let prog = """
person(alice).
person(bob).
person(charlie).
active(alice).
active(bob).
inactive(X) :- person(X), not active(X).
inactive_count(N) :- count(inactive(X), N).
"""
    let progPath = IO.Path.GetTempFileName() + ".dl"
    try
        IO.File.WriteAllText(progPath, prog)
        assertGolden "explain-aggregate-json" [| "explain"; progPath; "inactive_count(1)"; "-f"; "json" |]
    finally
        IO.File.Delete(progPath)

// JSON пакетного режима проверяется юнит-тестами выше (структура results/answers/stats
// и наличие per-query elapsedMs), а НЕ golden: elapsedMs (в каждом результате и в stats)
// недетерминирован — golden-эталон ломался бы на любом прогоне с ненулевым временем.

// RQ-7: Дизъюнкция в теле правила

[<Fact>]
let ``Golden: RQ-7 disjunction with or keyword (run text)`` () =
    let root = IO.Path.Combine(__SOURCE_DIRECTORY__, "..")
    assertGolden "run-disjunction-or-text" [| "run"; IO.Path.Combine(root, "examples", "disjunction.dl") |]

[<Fact>]
let ``Golden: RQ-7 disjunction with or keyword (run json)`` () =
    let root = IO.Path.Combine(__SOURCE_DIRECTORY__, "..")
    assertGolden "run-disjunction-or-json" [| "run"; IO.Path.Combine(root, "examples", "disjunction.dl"); "-f"; "json" |]

[<Fact>]
let ``Parse error: RQ-7 disjunction with negation`` () =
    let root = IO.Path.Combine(__SOURCE_DIRECTORY__, "..")
    assertGolden "run-disjunction-not-error" [| "run"; IO.Path.Combine(root, "examples", "disjunction-with-not.dl") |]

[<Fact>]
let ``Unit test: RQ-7 disjunction equivalence`` () =
    // Убедиться что одно дизъюнктивное правило даёт то же множество фактов,
    // что несколько отдельных правил.
    let disjunctiveRule = """
frFamily(X) :- typeOf(X, "F-FR") or typeOf(X, "F-SFR") or typeOf(X, "F-LDM").
typeOf("node1", "F-FR").
typeOf("node2", "F-SFR").
typeOf("node3", "F-LDM").
"""
    let multipleRules = """
frFamily(X) :- typeOf(X, "F-FR").
frFamily(X) :- typeOf(X, "F-SFR").
frFamily(X) :- typeOf(X, "F-LDM").
typeOf("node1", "F-FR").
typeOf("node2", "F-SFR").
typeOf("node3", "F-LDM").
"""
    let db1 =
        match Datalog.Cli.buildDatabaseIn None disjunctiveRule with
        | Error (_, e) -> failwith (sprintf "check error: %s" e)
        | Ok db -> db
    let db2 =
        match Datalog.Cli.buildDatabaseIn None multipleRules with
        | Error (_, e) -> failwith (sprintf "check error: %s" e)
        | Ok db -> db

    // Материализуем обе программы
    let facts1 =
        match Datalog.Evaluator.materialize db1 Datalog.Evaluator.Limits.Default with
        | Error e -> failwith (sprintf "eval error: %A" e)
        | Ok facts -> facts
    let facts2 =
        match Datalog.Evaluator.materialize db2 Datalog.Evaluator.Limits.Default with
        | Error e -> failwith (sprintf "eval error: %A" e)
        | Ok facts -> facts

    // Проверяем что множества фактов совпадают
    Assert.Equal<Set<Ast.Atom>>(facts1, facts2)

[<Fact>]
let ``Unit test: RQ-7 or and semicolon equivalence`` () =
    // Убедиться что 'or' и ';' эквивалентны
    let withOr = """
p(X) :- q(X) or r(X).
q("a").
r("b").
"""
    let withSemicolon = """
p(X) :- q(X) ; r(X).
q("a").
r("b").
"""
    let db1 =
        match Datalog.Cli.buildDatabaseIn None withOr with
        | Error (_, e) -> failwith (sprintf "check error: %s" e)
        | Ok db -> db
    let db2 =
        match Datalog.Cli.buildDatabaseIn None withSemicolon with
        | Error (_, e) -> failwith (sprintf "check error: %s" e)
        | Ok db -> db

    let facts1 =
        match Datalog.Evaluator.materialize db1 Datalog.Evaluator.Limits.Default with
        | Error e -> failwith (sprintf "eval error: %A" e)
        | Ok facts -> facts
    let facts2 =
        match Datalog.Evaluator.materialize db2 Datalog.Evaluator.Limits.Default with
        | Error e -> failwith (sprintf "eval error: %A" e)
        | Ok facts -> facts

    Assert.Equal<Set<Ast.Atom>>(facts1, facts2)

[<Fact>]
let ``RQ-7: пустая альтернатива дизъюнкции — parse error`` () =
    // Пустой дизъюнкт после ';' отвергается парсером (а не даёт тихое правило
    // с пустым телом): pLits не находит литерал → parse-ошибка.
    match parseProgram "p(X) :- q(X) ; ." with
    | Ok _ -> Assert.True(false, "ожидалась parse-ошибка на пустой альтернативе")
    | Error _ -> ()

[<Fact>]
let ``RQ-7: пустое тело правила после :- — parse error`` () =
    // Полностью пустое тело после ':-' — parse-ошибка.
    match parseProgram "p :- ." with
    | Ok _ -> Assert.True(false, "ожидалась parse-ошибка на пустом теле")
    | Error _ -> ()

// ============================================================
// RQ-8: --filter для ask: пост-фильтр ответов
// ============================================================

[<Fact>]
let ``RQ-8: filter == оставляет совпадающие ответы`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    let program = """
violation(grid_field).
violation(phone_field).
violation(email_field).
"""
    IO.File.WriteAllText(path, program)
    try
        assertGolden "ask-filter-equals"
            [| "ask"; path; "?- violation(C)."; "--filter"; "C == grid_field" |]
    finally
        IO.File.Delete(path)

[<Fact>]
let ``RQ-8: filter != исключает перечисленные ответы`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    let program = """
violation(grid_field).
violation(phone_field).
violation(email_field).
"""
    IO.File.WriteAllText(path, program)
    try
        assertGolden "ask-filter-not-equals"
            [| "ask"; path; "?- violation(C)."; "--filter"; "C != grid_field, phone_field" |]
    finally
        IO.File.Delete(path)

[<Fact>]
let ``RQ-8: filter по неизвестной переменной — usage error`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    let program = """
violation(grid_field).
violation(phone_field).
"""
    IO.File.WriteAllText(path, program)
    try
        assertGolden "ask-filter-unknown-var"
            [| "ask"; path; "?- violation(C)."; "--filter"; "X == grid_field" |]
    finally
        IO.File.Delete(path)

[<Fact>]
let ``RQ-8: --filter с --queries-file — usage error`` () =
    let dlPath = IO.Path.GetTempFileName() + ".dl"
    let queriesPath = IO.Path.GetTempFileName() + ".txt"
    let program = "violation(GridField)."
    let queries = "?- violation(C)."
    IO.File.WriteAllText(dlPath, program)
    IO.File.WriteAllText(queriesPath, queries)
    try
        assertGolden "ask-filter-with-queries-file"
            [| "ask"; dlPath; "--queries-file"; queriesPath; "--filter"; "C == GridField" |]
    finally
        IO.File.Delete(dlPath)
        IO.File.Delete(queriesPath)

[<Fact>]
let ``RQ-8: filter == с JSON форматом`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    let program = """
status(active).
status(inactive).
status(active).
"""
    IO.File.WriteAllText(path, program)
    try
        assertGolden "ask-filter-json"
            [| "ask"; path; "?- status(S)."; "--filter"; "S == active"; "-f"; "json" |]
    finally
        IO.File.Delete(path)

[<Fact>]
let ``RQ-8: filter по строковой константе (без кавычек и в кавычках)`` () =
    // Строковые константы (Str) с дефисом — как в MARE (F-FR, CK-001).
    // Фильтр должен матчить по значению, независимо от кавычек: и "K == F-FR",
    // и "K == \"F-FR\"" оставляют только строку с F-FR.
    let path = IO.Path.GetTempFileName() + ".dl"
    let program = "t(a, \"F-FR\").\nt(b, \"F-SFR\").\n"
    IO.File.WriteAllText(path, program)
    try
        for filterSpec in [ "K == F-FR"; "K == \"F-FR\"" ] do
            let code, out = Datalog.Cli.run [| "ask"; path; "?- t(X, K)."; "--filter"; filterSpec |]
            Assert.Equal(0, code)
            Assert.Contains("F-FR", out)
            Assert.DoesNotContain("F-SFR", out)
    finally
        IO.File.Delete(path)

// ============================================================
// RQ-9: Метки в queries-file (#label:)
// ============================================================

[<Fact>]
let ``RQ-9: queries-file с метками в text формате`` () =
    let root = IO.Path.Combine(__SOURCE_DIRECTORY__, "..")
    assertGolden "rq9-labels"
        [| "ask"; IO.Path.Combine(root, "tests", "label-test.dl");
           "--queries-file"; IO.Path.Combine(root, "tests", "queries-with-labels.txt") |]

[<Fact>]
let ``RQ-9: queries-file без меток (обратная совместимость)`` () =
    let root = IO.Path.Combine(__SOURCE_DIRECTORY__, "..")
    assertGolden "rq9-no-labels"
        [| "ask"; IO.Path.Combine(root, "tests", "label-test.dl");
           "--queries-file"; IO.Path.Combine(root, "tests", "queries-without-labels.txt") |]

[<Fact>]
let ``RQ-9: queries-file с JSON форматом и метками`` () =
    // Unit-тест: парсим JSON и проверяем структуру label
    let root = IO.Path.Combine(__SOURCE_DIRECTORY__, "..")
    let code, output =
        Datalog.Cli.run
            [| "ask"; IO.Path.Combine(root, "tests", "label-test.dl");
               "--queries-file"; IO.Path.Combine(root, "tests", "queries-with-labels.txt");
               "-f"; "json" |]
    Assert.Equal(0, code)
    let json = System.Text.Json.JsonDocument.Parse(output)
    let results = json.RootElement.GetProperty("results")
    Assert.Equal(2, results.GetArrayLength())

    // Первый результат должен иметь метку "first"
    let result0 = results.[0]
    Assert.Equal("first", result0.GetProperty("label").GetString())

    // Второй результат должен иметь метку "second"
    let result1 = results.[1]
    Assert.Equal("second", result1.GetProperty("label").GetString())

[<Fact>]
let ``RQ-9: queries-file без метак в JSON (обратная совместимость)`` () =
    // Unit-тест: в JSON для результатов без меток поле label должно отсутствовать
    let root = IO.Path.Combine(__SOURCE_DIRECTORY__, "..")
    let code, output =
        Datalog.Cli.run
            [| "ask"; IO.Path.Combine(root, "tests", "label-test.dl");
               "--queries-file"; IO.Path.Combine(root, "tests", "queries-without-labels.txt");
               "-f"; "json" |]
    Assert.Equal(0, code)
    let json = System.Text.Json.JsonDocument.Parse(output)
    let results = json.RootElement.GetProperty("results")
    Assert.Equal(2, results.GetArrayLength())

    // Оба результата не должны иметь поле label
    for i in 0..1 do
        let result = results.[i]
        try
            let _ = result.GetProperty("label")
            Assert.True(false, $"Result {i} should not have label field")
        with
        | :? System.Collections.Generic.KeyNotFoundException ->
            // Ожидается - поле отсутствует
            ()

[<Fact>]
let ``RQ-9: дубликат метки — usage error`` () =
    let root = IO.Path.Combine(__SOURCE_DIRECTORY__, "..")
    let dir = csvTempDir ()
    try
        let path = IO.Path.Combine(dir, "dup-labels.txt")
        let queries = "#label: same\np(X)\n#label: same\nq(Y)\n"
        IO.File.WriteAllText(path, queries)
        assertGolden "rq9-duplicate-label"
            [| "ask"; IO.Path.Combine(root, "tests", "label-test.dl"); "--queries-file"; path |]
    finally
        IO.Directory.Delete(dir, true)

// RQ-10: explain — координаты правил из РАЗНЫХ файлов (golden не годится: temp-пути
// маскируются в <tmpfile> одинаково, поэтому проверяем точные file/line по JSON).
[<Fact>]
let ``RQ-10: explain source из разных файлов (json)`` () =
    let fileA = IO.Path.GetTempFileName() + ".dl"
    let fileB = IO.Path.GetTempFileName() + ".dl"
    // reach — строка 2 файла A; twoHop — строка 1 файла B.
    IO.File.WriteAllText(fileA, "edge(a, b).\nreach(X, Y) :- edge(X, Y).\n")
    IO.File.WriteAllText(fileB, "twoHop(X, Y) :- reach(X, Y).\n")
    try
        // Несколько файлов + факт: факт задаём через --fact (позиционная форма
        // с несколькими файлами трактовала бы второй файл как факт).
        let code, out = Datalog.Cli.run [| "explain"; fileA; fileB; "--fact"; "twoHop(a, b)"; "-f"; "json" |]
        Assert.Equal(0, code)
        use doc = Text.Json.JsonDocument.Parse(out)
        let tree = doc.RootElement.GetProperty("tree")
        // Корень twoHop — правило из файла B, строка 1.
        let rootSrc = tree.GetProperty("source")
        Assert.Equal(fileB, rootSrc.GetProperty("file").GetString())
        Assert.Equal(1, rootSrc.GetProperty("line").GetInt32())
        // Ребёнок reach — правило из файла A, строка 2.
        let childSrc = tree.GetProperty("children").[0].GetProperty("source")
        Assert.Equal(fileA, childSrc.GetProperty("file").GetString())
        Assert.Equal(2, childSrc.GetProperty("line").GetInt32())
    finally
        IO.File.Delete(fileA)
        IO.File.Delete(fileB)

// #4a: десятичные числа — семантика (промоция, агрегаты, avg fail-closed, csv).
let private decAsk (prog: string) (query: string) : int * string =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, prog)
    try Datalog.Cli.run [| "ask"; path; query |]
    finally IO.File.Delete(path)

[<Fact>]
let ``#4a arith promotes Int+Dec to Dec`` () =
    let _, out = decAsk "a(2).\nb(1.5).\nr(R) :- a(X), b(Y), R = X + Y.\n" "r(R)"
    Assert.Contains("r(3.5)", out)

[<Fact>]
let ``#4a sum over decimals`` () =
    let _, out = decAsk "v(2.5).\nv(1.5).\ns(S) :- sum(v(X), X, S).\n" "s(S)"
    Assert.Contains("s(4.0)", out)

[<Fact>]
let ``#4a comparison Int equals Dec`` () =
    let _, out = decAsk "t.\nok :- t, 5 = 5.0.\n" "ok"
    Assert.Contains("ok", out)
    Assert.DoesNotContain("Нет", out)

[<Fact>]
let ``#4a comparison Dec less than Int`` () =
    let _, out = decAsk "t.\nok :- t, 2.5 < 3.\n" "ok"
    Assert.Contains("ok", out)

[<Fact>]
let ``#4a neq treats 5 and 5.0 as equal (no answer)`` () =
    let _, out = decAsk "t.\nbad :- t, 5 != 5.0.\n" "bad"
    Assert.Contains("Нет", out)

[<Fact>]
let ``#4a avg exact yields value`` () =
    let _, out = decAsk "v(10.0).\nv(20.0).\nm(A) :- avg(v(X), X, A).\n" "m(A)"
    Assert.Contains("m(15.0)", out)

[<Fact>]
let ``#4a avg inexact is fail-closed (no answer)`` () =
    let _, out = decAsk "v(10.5).\nv(20.5).\nv(30.0).\nm(A) :- avg(v(X), X, A).\n" "m(A)"
    Assert.Contains("Нет", out)

[<Fact>]
let ``#4a csvTerm recognizes decimal and integer`` () =
    Assert.Equal<Term>(Dec 19.99m, Datalog.Csv.csvTerm "19.99")
    Assert.Equal<Term>(Int 100L, Datalog.Csv.csvTerm "100")

// ------------------------------------------------------------
// #4b несколько агрегатов / group-by (несколько агрегатов в одном теле)
// ------------------------------------------------------------

/// Программа для #4b: несколько агрегатов (count + sum) по группам (группировка по D).
let private multiAggregateProgram =
    """emp(hr, alice, 100).
emp(hr, bob, 120).
emp(it, carol, 200).
emp(it, dave, 250).
stat(D, C, S) :- emp(D, _, _), count(emp(D, _, _), C), sum(emp(D, _, Sal), Sal, S).
"""

[<Fact>]
let ``#4b golden multi-aggregate ask text`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, multiAggregateProgram)
    try assertGolden "ask-multi-aggregate-text" [| "ask"; path; "?- stat(D, C, S)." |]
    finally IO.File.Delete(path)

[<Fact>]
let ``#4b golden multi-aggregate ask json`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, multiAggregateProgram)
    try assertGolden "ask-multi-aggregate-json" [| "ask"; path; "?- stat(D, C, S)."; "-f"; "json" |]
    finally IO.File.Delete(path)

[<Fact>]
let ``#4b golden run multi-aggregate`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, multiAggregateProgram)
    try assertGolden "run-multi-aggregate-text" [| "run"; path |]
    finally IO.File.Delete(path)

/// Программа для smoke-теста: несколько агрегатов (count + sum по десятичным).
let private multiAggDecimalProgram =
    """emp(hr, alice, 100.50).
emp(hr, bob, 120.25).
emp(it, carol, 200.00).
stat(D, C, S) :- emp(D, _, _), count(emp(D, _, _), C), sum(emp(D, _, Sal), Sal, S).
"""

[<Fact>]
let ``#4b smoke multi-aggregate with decimal (count + sum)`` () =
    let path = IO.Path.GetTempFileName() + ".dl"
    IO.File.WriteAllText(path, multiAggDecimalProgram)
    try assertGolden "ask-multi-aggregate-decimal" [| "ask"; path; "?- stat(D, C, S)." |]
    finally IO.File.Delete(path)



// ------------------------------------------------------------
// #3 Magic sets: инвариант answer(magic) == answer(plain)
// ------------------------------------------------------------

let private msLimits = { MaxFacts = 2_000_000; MaxIterations = 100_000; TimeoutMs = 120_000 }

let private msAnswers (r: Result<QueryAnswer list, EvalError>) : string list =
    match r with
    | Ok xs -> xs |> List.map string
    | Error e -> [ $"ERROR: {e}" ]

let private msDb (src: string) : Database =
    match Datalog.Cli.buildDatabase src with
    | Ok db -> db
    | Error (k, m) -> failwith $"buildDatabase {k}: {m}\n{src}"

let private msQuery (text: string) : Query =
    match Datalog.Cli.parseQueryText text with
    | Ok q -> q
    | Error m -> failwith m

/// Генератор ПОЗИТИВНЫХ рекурсивных программ: базовые b0..b2 (арность 2),
/// производные d0..d{M-1} (арность 1..3), правила только из Pos-атомов,
/// любые производные в телах (включая само- и взаимную рекурсию),
/// константы в телах и головах. Safe по построению (голова — из
/// переменных тела либо константы). Возвращает программу и пары
/// (производный предикат, арность) для генерации запросов.
let private msGenPositive (rng: FuzzRng) : string * (string * int) list =
    let consts = [| "ca"; "cb"; "cc"; "cd" |]
    let varNames = [| "A"; "B"; "C"; "D"; "E" |]
    let sb = Text.StringBuilder()
    let bases = [ "b0"; "b1"; "b2" ]
    for p in bases do
        for _ in 1 .. 3 + rng.NextInt 6 do
            sb.AppendLine($"{p}({rng.Pick consts}, {rng.Pick consts}).") |> ignore
    let ders = [ for i in 0 .. 1 + rng.NextInt 3 -> $"d{i}" ]
    let dArity = ders |> List.map (fun p -> p, 1 + rng.NextInt 3)
    let arityOf p =
        if List.contains p bases then 2 else dArity |> List.find (fun (q, _) -> q = p) |> snd
    let allPreds = Array.ofList (bases @ ders)
    for p in ders do
        for _ in 1 .. 1 + rng.NextInt 3 do
            let bound = ResizeArray<Name>()
            let body = ResizeArray<Lit>()
            for _ in 1 .. 1 + rng.NextInt 3 do
                let p' = rng.Pick allPreds
                let terms =
                    [ for _ in 1 .. arityOf p' do
                        let r = rng.NextInt 10
                        if r < 4 && bound.Count < varNames.Length then
                            let v = varNames.[bound.Count]
                            bound.Add v
                            Var v
                        elif r < 8 && bound.Count > 0 then Var bound.[rng.NextInt bound.Count]
                        else Const (rng.Pick consts) ]
                body.Add (Pos { Predicate = p'; Terms = terms })
            let headTerms =
                [ for _ in 1 .. arityOf p do
                    if bound.Count > 0 && rng.Chance(8, 10) then Var bound.[rng.NextInt bound.Count]
                    else Const (rng.Pick consts) ]
            let rule = { Head = { Predicate = p; Terms = headTerms }; Body = List.ofSeq body; Source = None }
            sb.AppendLine($"{rule}.") |> ignore
    sb.ToString(), dArity

[<Fact>]
let ``Property: magic sets answers == plain answers (positive programs)`` () =
    let seeds = [| 20261001L; 31337L; 777L; 424242L; 9001L; 123123L |]
    let cases = 150
    let consts = [| "ca"; "cb"; "cc"; "cd"; "ca"; "cb"; "cc"; "zz" |]   // zz — нет в данных
    let mutable total = 0
    let mutable rewritten = 0
    let mutable nonEmpty = 0
    for seedV in seeds do
        let rng = FuzzRng seedV
        for i = 1 to cases do
            let prog, ders = msGenPositive rng
            let db = msDb prog
            for _ in 1 .. 3 do
                let (p, ar) = ders.[rng.NextInt ders.Length]
                let terms =
                    [ for k in 1 .. ar ->
                        if rng.Chance(1, 2) then rng.Pick consts
                        else (if rng.Chance(1, 4) && k > 1 then "X1" else $"X{k}") ]
                let qtext = "?- " + p + "(" + String.Join(", ", terms) + ")."
                let q = msQuery qtext
                let plain = msAnswers (queryWith false db q msLimits)
                let magic = msAnswers (queryWith true db q msLimits)
                total <- total + 1
                if (MagicSets.rewrite db q).IsSome then rewritten <- rewritten + 1
                if not plain.IsEmpty then nonEmpty <- nonEmpty + 1
                Assert.True((plain = magic), $"seed={seedV} #{i}: {qtext}\nplain={plain}\nmagic={magic}\n{prog}")
    // Тест не вакуумный: magic реально применялся и ответы бывали непустыми.
    Assert.True(rewritten > total / 3, $"magic применён лишь в {rewritten} из {total}")
    Assert.True(nonEmpty > total / 8, $"непустых ответов лишь {nonEmpty} из {total}")
    printfn "magic invariant: %d запросов, magic применён в %d, непустых %d" total rewritten nonEmpty

[<Fact>]
let ``Property: magic sets answers == plain on mixed programs (fallback paths included)`` () =
    // propGenProgram содержит not/агрегаты/арифметику: там magic обязан
    // отказаться (None) либо дать тот же ответ.
    let seeds = [| 20260925L; 4242424242L; 2027L |]
    let cases = 120
    for seedV in seeds do
        let rng = FuzzRng seedV
        for i = 1 to cases do
            let prog = propGenProgram rng
            let db = msDb prog
            for p in [ "d0"; "d1"; "d2" ] do
                for qtext in [ $"?- {p}(ca)."; $"?- {p}(ca, X)."; $"?- {p}(X, 1)."; $"?- {p}(X, Y)." ] do
                    match Datalog.Cli.parseQueryText qtext with
                    | Error _ -> ()
                    | Ok q ->
                        let plain = msAnswers (queryWith false db q msLimits)
                        let magic = msAnswers (queryWith true db q msLimits)
                        Assert.True((plain = magic), $"seed={seedV} #{i}: {qtext}\nplain={plain}\nmagic={magic}\n{prog}")

/// Генератор программ со СТРАТИФИЦИРОВАННЫМ отрицанием: d-предикаты
/// разложены по слоям; Pos — на любые предикаты слоя не выше своего
/// (рекурсия), Neg — на предикаты строго нижних слоёв (изредка на любые:
/// тогда возможна нестратифицируемость — обе стороны обязаны дать одно и то же),
/// Neg ставится после позитивных целей и использует связанные переменные
/// (изредка — свободные: тогда fallback / ошибка safety).
let private msGenNeg (rng: FuzzRng) : string * (string * int) list =
    let consts = [| "ca"; "cb"; "cc"; "cd" |]
    let varNames = [| "A"; "B"; "C"; "D"; "E" |]
    let sb = Text.StringBuilder()
    let bases = [ "b0"; "b1"; "b2" ]
    for p in bases do
        for _ in 1 .. 3 + rng.NextInt 6 do
            sb.AppendLine($"{p}({rng.Pick consts}, {rng.Pick consts}).") |> ignore
    let nd = 2 + rng.NextInt 4
    let ders = [ for i in 0 .. nd - 1 -> $"d{i}" ]
    let dArity = ders |> List.map (fun p -> p, 1 + rng.NextInt 3)
    let layerOf (p: string) = (int p.[1..]) / 2   // слои по 2 предиката
    let arityOf p =
        if List.contains p bases then 2 else dArity |> List.find (fun (q, _) -> q = p) |> snd
    for p in ders do
        for _ in 1 .. 1 + rng.NextInt 3 do
            let bound = ResizeArray<Name>()
            let body = ResizeArray<Lit>()
            let posPool = Array.ofList (bases @ (ders |> List.filter (fun q -> layerOf q <= layerOf p)))
            for _ in 1 .. 1 + rng.NextInt 3 do
                let p' = rng.Pick posPool
                let terms =
                    [ for _ in 1 .. arityOf p' do
                        let r = rng.NextInt 10
                        if r < 4 && bound.Count < varNames.Length then
                            let v = varNames.[bound.Count]
                            bound.Add v
                            Var v
                        elif r < 8 && bound.Count > 0 then Var bound.[rng.NextInt bound.Count]
                        else Const (rng.Pick consts) ]
                body.Add (Pos { Predicate = p'; Terms = terms })
            for _ in 1 .. rng.NextInt 3 do
                let negPool =
                    if rng.Chance(1, 12) then Array.ofList (bases @ ders)
                    else Array.ofList (bases @ (ders |> List.filter (fun q -> layerOf q < layerOf p)))
                let p' = rng.Pick negPool
                let terms =
                    [ for _ in 1 .. arityOf p' do
                        if bound.Count > 0 && rng.Chance(7, 10) then Var bound.[rng.NextInt bound.Count]
                        elif rng.Chance(1, 15) then Var "F9"
                        else Const (rng.Pick consts) ]
                body.Add (Neg { Predicate = p'; Terms = terms })
            let headTerms =
                [ for _ in 1 .. arityOf p do
                    if bound.Count > 0 && rng.Chance(8, 10) then Var bound.[rng.NextInt bound.Count]
                    else Const (rng.Pick consts) ]
            let rule = { Head = { Predicate = p; Terms = headTerms }; Body = List.ofSeq body; Source = None }
            sb.AppendLine($"{rule}.") |> ignore
    sb.ToString(), dArity

[<Fact>]
let ``Property: magic sets answers == plain answers (stratified negation programs)`` () =
    let seeds = [| 20261002L; 55555L; 8080L; 1357911L; 2468L; 99991L |]
    let cases = 200
    let consts = [| "ca"; "cb"; "cc"; "cd"; "ca"; "cb"; "cc"; "zz" |]
    let mutable total = 0
    let mutable rewritten = 0
    let mutable rewrittenWithNeg = 0
    let mutable nonEmpty = 0
    for seedV in seeds do
        let rng = FuzzRng seedV
        for i = 1 to cases do
            let prog, ders = msGenNeg rng
            match Datalog.Cli.buildDatabase prog with
            | Error _ -> ()   // небезопасная программа (свободная переменная под not) — отвергается и plain
            | Ok db ->
                for _ in 1 .. 4 do
                    let (p, ar) = ders.[rng.NextInt ders.Length]
                    let terms =
                        [ for k in 1 .. ar ->
                            if rng.Chance(1, 2) then rng.Pick consts
                            else (if rng.Chance(1, 4) && k > 1 then "X1" else $"X{k}") ]
                    let qtext = "?- " + p + "(" + String.Join(", ", terms) + ")."
                    let q = msQuery qtext
                    let plain = msAnswers (queryWith false db q msLimits)
                    let magic = msAnswers (queryWith true db q msLimits)
                    total <- total + 1
                    match MagicSets.rewrite db q with
                    | Some rdb ->
                        rewritten <- rewritten + 1
                        if rdb.Rules |> List.exists (fun r -> r.Body |> List.exists (function Neg _ -> true | _ -> false)) then
                            rewrittenWithNeg <- rewrittenWithNeg + 1
                    | None -> ()
                    if not plain.IsEmpty && not (plain.Head.StartsWith "ERROR") then nonEmpty <- nonEmpty + 1
                    Assert.True((plain = magic), $"seed={seedV} #{i}: {qtext}
plain={plain}
magic={magic}
{prog}")
    Assert.True(rewrittenWithNeg > 50, $"magic с отрицанием применён лишь в {rewrittenWithNeg} из {total}")
    Assert.True(nonEmpty > total / 8, $"непустых ответов лишь {nonEmpty} из {total}")
    printfn "magic neg invariant: %d запросов, magic применён в %d (из них с Neg в переписанной: %d), непустых %d" total rewritten rewrittenWithNeg nonEmpty


/// Генератор СТРАТИФИЦИРОВАННЫХ программ с АГРЕГАТАМИ (count/sum/min/max/avg),
/// отрицанием и рекурсией. Слои: Pos — на предикаты слоя не выше своего
/// (рекурсия), агрегат и Neg — на предикаты строго нижних слоёв (изредка на любые:
/// возможна нестратифицируемость — обе стороны обязаны совпасть). Агрегат ставится
/// после позитивных целей: связанные переменные шаблона = ключи группировки,
/// остальные — локальные (иногда имя ещё не связанной переменной, которую
/// позже свяжет Pos — проверка «локальная в исходном правиле»), результат N —
/// новая переменная, затем он может использоваться в Pos/голове.
let private msGenAgg (rng: FuzzRng) : string * (string * int) list =
    let consts = [| "ca"; "cb"; "1"; "2" |]
    let varNames = [| "A"; "B"; "C"; "D"; "E" |]
    let sb = Text.StringBuilder()
    let bases = [ "b0"; "b1"; "b2" ]
    for p in bases do
        for _ in 1 .. 5 + rng.NextInt 8 do
            sb.AppendLine($"{p}({rng.Pick consts}, {rng.Pick consts}).") |> ignore
    let nd = 2 + rng.NextInt 4
    let ders = [ for i in 0 .. nd - 1 -> $"d{i}" ]
    let dArity = ders |> List.map (fun p -> p, 1 + rng.NextInt 3)
    let layerOf (p: string) = (int p.[1..]) / 2
    let arityOf p =
        if List.contains p bases then 2 else dArity |> List.find (fun (q, _) -> q = p) |> snd
    for p in ders do
        for _ in 1 .. 1 + rng.NextInt 3 do
            let bound = ResizeArray<Name>()
            let resVars = ResizeArray<Name>()
            let body = ResizeArray<Lit>()
            let posPool = Array.ofList (bases @ (ders |> List.filter (fun q -> layerOf q <= layerOf p)))
            let genPos (usePool: string[]) =
                let p' = rng.Pick usePool
                let terms =
                    [ for _ in 1 .. arityOf p' do
                        let r = rng.NextInt 10
                        if r < 4 && bound.Count < varNames.Length then
                            let v = varNames.[bound.Count]
                            bound.Add v
                            Var v
                        elif r < 7 && bound.Count > 0 then Var bound.[rng.NextInt bound.Count]
                        elif r < 8 && resVars.Count > 0 then Var resVars.[rng.NextInt resVars.Count]
                        else Const (rng.Pick consts) ]
                body.Add (Pos { Predicate = p'; Terms = terms })
            for _ in 1 .. 1 + rng.NextInt 2 do genPos posPool
            let lowPool =
                if rng.Chance(1, 14) then Array.ofList (bases @ ders)
                else Array.ofList (bases @ (ders |> List.filter (fun q -> layerOf q < layerOf p)))
            for k in 1 .. rng.NextInt 3 do
                let p' = rng.Pick lowPool
                let ar = arityOf p'
                let mutable nLocal = 0
                let terms =
                    [ for _ in 1 .. ar do
                        let r = rng.NextInt 10
                        if r < 4 && bound.Count > 0 then Var bound.[rng.NextInt bound.Count]
                        elif r < 5 then Const (rng.Pick consts)
                        elif r < 6 && bound.Count < varNames.Length then
                            // имя пока не связанной переменной: локальна для агрегата
                            nLocal <- nLocal + 1
                            Var varNames.[bound.Count]
                        else
                            nLocal <- nLocal + 1
                            Var $"L{nLocal}_{k}" ]
                let terms =
                    if terms |> List.exists (function Var v -> not (bound.Contains v) | _ -> false) then terms
                    else (terms |> List.take (ar - 1)) @ [ Var $"Lx_{k}" ]
                let atom = { Predicate = p'; Terms = terms }
                let locals =
                    terms |> List.choose (function Var v when not (bound.Contains v) -> Some v | _ -> None)
                let res =
                    if rng.Chance(1, 12) then Int (int64 (rng.NextInt 4))
                    else
                        let n = $"N{k}"
                        resVars.Add n
                        Var n
                let col = Var (List.item (rng.NextInt locals.Length) locals)
                let lit =
                    match rng.NextInt 5 with
                    | 0 -> Count (atom, res)
                    | 1 -> Sum (atom, col, res)
                    | 2 -> Min (atom, col, res)
                    | 3 -> Max (atom, col, res)
                    | _ -> Avg (atom, col, res)
                body.Add lit
                // иногда сразу Pos, использующий результат / ещё не связанную переменную
                if rng.Chance(1, 3) then genPos posPool
            for _ in 1 .. rng.NextInt 2 do
                let negPool =
                    if rng.Chance(1, 14) then Array.ofList (bases @ ders)
                    else Array.ofList (bases @ (ders |> List.filter (fun q -> layerOf q < layerOf p)))
                let p' = rng.Pick negPool
                let terms =
                    [ for _ in 1 .. arityOf p' do
                        if bound.Count > 0 && rng.Chance(7, 10) then Var bound.[rng.NextInt bound.Count]
                        elif resVars.Count > 0 && rng.Chance(1, 4) then Var resVars.[rng.NextInt resVars.Count]
                        else Const (rng.Pick consts) ]
                body.Add (Neg { Predicate = p'; Terms = terms })
            let headTerms =
                [ for _ in 1 .. arityOf p do
                    let r = rng.NextInt 10
                    if r < 4 && bound.Count > 0 then Var bound.[rng.NextInt bound.Count]
                    elif r < 7 && resVars.Count > 0 then Var resVars.[rng.NextInt resVars.Count]
                    elif r < 8 && bound.Count > 0 then Var bound.[rng.NextInt bound.Count]
                    else Const (rng.Pick consts) ]
            let rule = { Head = { Predicate = p; Terms = headTerms }; Body = List.ofSeq body; Source = None }
            sb.AppendLine($"{rule}.") |> ignore
    sb.ToString(), dArity

[<Fact>]
let ``Property: magic sets answers == plain answers (aggregate programs)`` () =
    let seeds = [| 20261003L; 6006L; 31415L; 271828L; 161803L; 424243L; 8888L; 1212L |]
    let cases = 250
    let consts = [| "ca"; "cb"; "1"; "2"; "ca"; "cb"; "1"; "2"; "zz" |]
    let mutable total = 0
    let mutable rewritten = 0
    let mutable rewrittenWithAgg = 0
    let mutable nonEmpty = 0
    let mutable aggNonEmpty = 0
    for seedV in seeds do
        let rng = FuzzRng seedV
        for i = 1 to cases do
            let prog, ders = msGenAgg rng
            match Datalog.Cli.buildDatabase prog with
            | Error _ -> ()
            | Ok db ->
                for _ in 1 .. 4 do
                    let aggDers =
                        ders |> List.filter (fun (d, _) ->
                            prog.Split('\n') |> Array.exists (fun l ->
                                l.StartsWith(d + "(") && (l.Contains "count(" || l.Contains "sum(" || l.Contains "min(" || l.Contains "max(" || l.Contains "avg(")))
                    let (p, ar) =
                        if not aggDers.IsEmpty && rng.Chance(3, 4) then aggDers.[rng.NextInt aggDers.Length]
                        else ders.[rng.NextInt ders.Length]
                    let terms =
                        [ for k in 1 .. ar ->
                            if rng.Chance(2, 5) then rng.Pick consts
                            else (if rng.Chance(1, 4) && k > 1 then "X1" else $"X{k}") ]
                    let qtext = "?- " + p + "(" + String.Join(", ", terms) + ")."
                    let q = msQuery qtext
                    let plain = msAnswers (queryWith false db q msLimits)
                    let magic = msAnswers (queryWith true db q msLimits)
                    total <- total + 1
                    let isAgg = function Count _ | Sum _ | Min _ | Max _ | Avg _ -> true | _ -> false
                    match MagicSets.rewrite db q with
                    | Some rdb ->
                        rewritten <- rewritten + 1
                        if rdb.Rules |> List.exists (fun r -> r.Body |> List.exists isAgg) then
                            rewrittenWithAgg <- rewrittenWithAgg + 1
                            if not plain.IsEmpty && not (plain.Head.StartsWith "ERROR") then aggNonEmpty <- aggNonEmpty + 1
                    | None -> ()
                    if not plain.IsEmpty && not (plain.Head.StartsWith "ERROR") then nonEmpty <- nonEmpty + 1
                    Assert.True((plain = magic), $"seed={seedV} #{i}: {qtext}
plain={plain}
magic={magic}
{prog}")
    Assert.True(rewrittenWithAgg > 100, $"magic с агрегатами применён лишь в {rewrittenWithAgg} из {total}")
    Assert.True(aggNonEmpty > 30, $"непустых ответов с агрегатами лишь {aggNonEmpty}")
    printfn "magic agg invariant: %d запросов, magic применён в %d (с агрегатом в переписанной: %d, из них непустых %d), непустых всего %d" total rewritten rewrittenWithAgg aggNonEmpty nonEmpty


/// Структурированный агрегатный инвариант: случайный граф + рекурсивный reach,
/// агрегаты по рекурсивному IDB (count/sum/min/max/avg), join по значению агрегата,
/// отрицание над агрегатным результатом. Запросы с константами в разных позициях.
[<Fact>]
let ``Property: magic sets == plain on aggregate-over-recursion template programs`` () =
    let rng = FuzzRng 20261004L
    let nodes = [| "n1"; "n2"; "n3"; "n4"; "n5"; "n6" |]
    let mutable total = 0
    let mutable withAgg = 0
    let mutable nonEmptyAgg = 0
    for i = 1 to 120 do
        let sb = Text.StringBuilder()
        for n in nodes do sb.AppendLine($"node({n}).") |> ignore
        for _ in 1 .. 3 + rng.NextInt 8 do
            sb.AppendLine($"edge({rng.Pick nodes}, {rng.Pick nodes}).") |> ignore
        for _ in 1 .. 3 + rng.NextInt 6 do
            sb.AppendLine($"w({rng.Pick nodes}, {1 + rng.NextInt 4}).") |> ignore
        sb.AppendLine("reach(X, Y) :- edge(X, Y).") |> ignore
        sb.AppendLine("reach(X, Y) :- reach(X, Z), edge(Z, Y).") |> ignore
        sb.AppendLine("wreach(X, V) :- reach(X, Y), w(Y, V).") |> ignore
        sb.AppendLine("cnt(X, N) :- node(X), count(reach(X, _), N).") |> ignore
        sb.AppendLine("sm(X, S) :- node(X), sum(wreach(X, V), V, S).") |> ignore
        sb.AppendLine("mx(X, S) :- node(X), max(wreach(X, V), V, S).") |> ignore
        sb.AppendLine("mn(X, S) :- node(X), min(wreach(X, V), V, S).") |> ignore
        sb.AppendLine("av(X, S) :- node(X), avg(wreach(X, V), V, S).") |> ignore
        sb.AppendLine("samecnt(X, Y) :- cnt(X, N), cnt(Y, N).") |> ignore
        sb.AppendLine("hasout(X) :- edge(X, _).") |> ignore
        sb.AppendLine("sinkcnt(X, N) :- node(X), not hasout(X), count(reach(X, _), N).") |> ignore
        sb.AppendLine("two(X) :- node(X), count(reach(X, _), 2).") |> ignore
        sb.AppendLine("mixed(X, N, S) :- cnt(X, N), sum(wreach(X, V), V, S).") |> ignore
        sb.AppendLine("viaagg(X, Y) :- reach(X, Y), cnt(Y, N), cnt(X, N).") |> ignore
        sb.AppendLine("rec(X, N) :- cnt(X, N).") |> ignore
        sb.AppendLine("rec(X, N) :- rec(Z, N), edge(Z, X).") |> ignore
        let db = msDb (sb.ToString())
        let preds = [| "cnt", 2; "sm", 2; "mx", 2; "mn", 2; "av", 2; "samecnt", 2; "sinkcnt", 2; "two", 1; "mixed", 3; "viaagg", 2; "rec", 2 |]
        let valsPool = Array.append nodes [| "1"; "2"; "3"; "4"; "5"; "6"; "7"; "8"; "9" |]
        for _ in 1 .. 8 do
            let (p, ar) = preds.[rng.NextInt preds.Length]
            let terms =
                [ for k in 1 .. ar ->
                    if rng.Chance((if k = 1 then 3 else 1), (if k = 1 then 4 else 4)) then (if k = 1 then rng.Pick nodes else rng.Pick valsPool) else $"X{k}" ]
            let qtext = "?- " + p + "(" + String.Join(", ", terms) + ")."
            let q = msQuery qtext
            let plain = msAnswers (queryWith false db q msLimits)
            let magic = msAnswers (queryWith true db q msLimits)
            total <- total + 1
            match MagicSets.rewrite db q with
            | Some rdb ->
                if rdb.Rules |> List.exists (fun r -> r.Body |> List.exists (function Count _ | Sum _ | Min _ | Max _ | Avg _ -> true | _ -> false)) then
                    withAgg <- withAgg + 1
                    if not plain.IsEmpty && not (plain.Head.StartsWith "ERROR") then nonEmptyAgg <- nonEmptyAgg + 1
            | None -> ()
            Assert.True((plain = magic), $"#{i}: {qtext}\nplain={plain}\nmagic={magic}\n{sb}")
    Assert.True(withAgg > total / 3, $"magic с агрегатом лишь в {withAgg} из {total}")
    Assert.True(nonEmptyAgg > total / 8, $"непустых {nonEmptyAgg}")
    printfn "magic agg template: %d запросов, magic с агрегатом %d, непустых %d" total withAgg nonEmptyAgg

[<Fact>]
let ``Magic sets: aggregate over recursive reach equals plain, groups complete`` () =
    let src =
        """node(a). node(b). node(c). node(d). node(x). node(y).
edge(a, b). edge(b, c). edge(c, b). edge(c, d). edge(x, y).
w(b, 5). w(c, 7). w(d, 9). w(y, 1).
reach(X, Y) :- edge(X, Y).
reach(X, Y) :- reach(X, Z), edge(Z, Y).
cnt(X, N) :- node(X), count(reach(X, _), N).
sm(X, S) :- node(X), max(reach(X, Y), Y, S), S > 0.
tot(X, N, M) :- cnt(X, N), node(X), count(reach(X, _), M).
"""
    let db = msDb src
    for qt in [ "?- cnt(a, N)."; "?- cnt(X, 3)."; "?- cnt(zz, N)."; "?- cnt(x, N)."; "?- cnt(d, N)."; "?- tot(a, N, M)." ] do
        let q = msQuery qt
        let plain = msAnswers (queryWith false db q msLimits)
        let magic = msAnswers (queryWith true db q msLimits)
        Assert.Equal<string list>(plain, magic)
    let q = msQuery "?- cnt(a, N)."
    match MagicSets.rewrite db q with
    | Some rdb ->
        Assert.True(rdb.Rules |> List.exists (fun r -> r.Body |> List.exists (function Count _ -> true | _ -> false)))
        // Агрегат читает адорнированный шаблон, а не исходный reach.
        Assert.False(rdb.Rules |> List.exists (fun r -> r.Body |> List.exists (function Count (a, _) -> a.Predicate = "reach" | _ -> false)))
    | None -> failwith "ожидали Some"
    Assert.Equal<string list>(msAnswers (queryWith false db q msLimits), msAnswers (queryWith true db q msLimits))
    Assert.Equal(1, (msAnswers (queryWith true db q msLimits)).Length)
    // Сравнение в теле поддержано (magic применён); результат верен.
    Assert.True((MagicSets.rewrite db (msQuery "?- sm(a, S).")).IsSome)
    Assert.Equal<string list>(
        msAnswers (queryWith false db (msQuery "?- sm(a, S).") msLimits),
        msAnswers (queryWith true db (msQuery "?- sm(a, S).") msLimits))
    // Запрос по значению агрегата (результат в голове bound) -> fallback.
    Assert.True((MagicSets.rewrite db (msQuery "?- cnt(X, 3).")).IsNone)
    // Агрегатный цикл (нестратифицируемо) -> None.
    // Исходная программа стратифицируема, переписанная — нет (magic r зависит от q, q от p, p от агрегата по r).
    let cyc = msDb "e(a, b). n(a). n(b). r(X, Y) :- e(X, Y). q(X) :- n(X). q(X) :- p(X, _). p(X, N) :- q(X), count(r(X, _), N).\n"
    Assert.True((MagicSets.rewrite cyc (msQuery "?- p(a, N).")).IsNone)
    Assert.Equal<string list>(
        msAnswers (queryWith false cyc (msQuery "?- p(a, N).") msLimits),
        msAnswers (queryWith true cyc (msQuery "?- p(a, N).") msLimits))
    // Локальная в исходном правиле переменная, связанная в голове guard'ом -> fallback.
    let loc = msDb "n(a). e(a,1). e(a,2). q(1). q(2). r(X, Y) :- n(X), count(e(X, Y), N), q(Y).\n"
    Assert.True((MagicSets.rewrite loc (msQuery "?- r(a, 1).")).IsNone)
    Assert.Equal<string list>(
        msAnswers (queryWith false loc (msQuery "?- r(a, 1).") msLimits),
        msAnswers (queryWith true loc (msQuery "?- r(a, 1).") msLimits))

[<Fact>]
let ``Magic sets: unreachable / not reach with constant source equals plain`` () =
    let src =
        """node(a). node(b). node(c). node(d). node(x). node(y).
edge(a, b). edge(b, c). edge(c, b). edge(x, y).
reach(X, Y) :- edge(X, Y).
reach(X, Y) :- reach(X, Z), edge(Z, Y).
unreachable(X, Y) :- node(X), node(Y), not reach(X, Y).
"""
    let db = msDb src
    for qt in [ "?- unreachable(a, Y)."; "?- unreachable(X, c)."; "?- unreachable(a, c)."; "?- unreachable(zz, Y)."; "?- unreachable(x, d)." ] do
        let q = msQuery qt
        Assert.True((MagicSets.rewrite db q).IsSome, qt)
        let plain = msAnswers (queryWith false db q msLimits)
        Assert.Equal<string list>(plain, msAnswers (queryWith true db q msLimits))
    Assert.NotEmpty(msAnswers (queryWith true db (msQuery "?- unreachable(a, Y).") msLimits))
    // Неподдержанное по-прежнему None: агрегат / сравнение вместе с not; несвязанная переменная под not.
    let cmp = msDb "n(1). n(2). r(2). u(X) :- n(X), not r(X), X > 1.
"
    Assert.True((MagicSets.rewrite cmp (msQuery "?- u(2).")).IsSome)
    Assert.Equal<string list>(
        msAnswers (queryWith false cmp (msQuery "?- u(2).") msLimits),
        msAnswers (queryWith true cmp (msQuery "?- u(2).") msLimits))
    // Переписанная программа нестратифицируема (magic r зависит от q, q от p, p от not r) -> None.
    let cyc = msDb "e(a). n(a). n(b). r(X) :- e(X). q(X) :- n(X). q(X) :- p(X). p(X) :- q(X), not r(X).
"
    Assert.True((MagicSets.rewrite cyc (msQuery "?- p(b).")).IsNone)
    Assert.Equal<string list>(
        msAnswers (queryWith false cyc (msQuery "?- p(b).") msLimits),
        msAnswers (queryWith true cyc (msQuery "?- p(b).") msLimits))

let private reachProg =
    """edge(a, b). edge(b, c). edge(c, d). edge(d, b). edge(x, y). edge(y, z).
reach(X, Y) :- edge(X, Y).
reach(X, Y) :- reach(X, Z), edge(Z, Y).
"""

[<Fact>]
let ``Magic sets: reach from constant source equals plain and shrinks the model`` () =
    let db = msDb reachProg
    let q = msQuery "?- reach(a, X)."
    Assert.True((MagicSets.rewrite db q).IsSome)
    let plain = queryWith false db q msLimits
    let magic = queryWith true db q msLimits
    Assert.Equal<string list>(msAnswers plain, msAnswers magic)
    Assert.Equal(3, (msAnswers magic).Length)
    match queryWithStatsWith false db q msLimits, queryWithStatsWith true db q msLimits with
    | Ok (_, sp), Ok (_, sm) ->
        // plain: вся reach (включая компоненту x,y,z); magic: только достижимое из a.
        Assert.True(sm.DerivedFacts < sp.DerivedFacts + 0, $"magic {sm.DerivedFacts} vs plain {sp.DerivedFacts}")
        printfn "reach small: plain выведено %d, magic выведено %d" sp.DerivedFacts sm.DerivedFacts
    | _ -> failwith "stats"

[<Fact>]
let ``Magic sets: same-generation (mixed adornments) equals plain`` () =
    let src =
        """up(a, e). up(a, f). up(b, f). up(e, h). up(f, h).
flat(h, h2). flat(e, f).
down(h2, k). down(f, m). down(e, n).
sg(X, Y) :- flat(X, Y).
sg(X, Y) :- up(X, Z1), sg(Z1, Z2), down(Z2, Y).
"""
    let db = msDb src
    for qt in [ "?- sg(a, Y)."; "?- sg(X, n)."; "?- sg(a, n)."; "?- sg(b, Y)." ] do
        let q = msQuery qt
        Assert.Equal<string list>(msAnswers (queryWith false db q msLimits), msAnswers (queryWith true db q msLimits))
    Assert.True((MagicSets.rewrite db (msQuery "?- sg(a, Y).")).IsSome)

[<Fact>]
let ``Magic sets: unsupported shapes fall back (rewrite returns None)`` () =
    let neg = msDb "e(a,b). n(a). n(b). r(X,Y) :- e(X,Y). u(X) :- n(X), not r(X, b).\n"
    Assert.True((MagicSets.rewrite neg (msQuery "?- u(a).")).IsSome)
    Assert.Equal<string list>(
        msAnswers (queryWith false neg (msQuery "?- u(a).") msLimits),
        msAnswers (queryWith true neg (msQuery "?- u(a).") msLimits))
    let aggNeg = msDb "e(a,1). e(b,2). r(b). u(C) :- not r(a), count(e(_, _), C).
"
    Assert.True((MagicSets.rewrite aggNeg (msQuery "?- u(C).")).IsNone)
    let allFree = msDb reachProg
    Assert.True((MagicSets.rewrite allFree (msQuery "?- reach(X, Y).")).IsNone)
    // EDB-цель: переписывать нечего.
    Assert.True((MagicSets.rewrite allFree (msQuery "?- edge(a, X).")).IsNone)
    // Конъюнкция целей — вне ядра.
    Assert.True((MagicSets.rewrite allFree (msQuery "?- reach(a, X), edge(X, Y).")).IsNone)
    // Сравнение в релевантном правиле (теперь поддержано).
    let cmp = msDb "e(a,1). e(b,2). big(X, N) :- e(X, N), N > 1.\n"
    Assert.True((MagicSets.rewrite cmp (msQuery "?- big(b, N).")).IsSome)
    Assert.Equal<string list>(
        msAnswers (queryWith false cmp (msQuery "?- big(b, N).") msLimits),
        msAnswers (queryWith true cmp (msQuery "?- big(b, N).") msLimits))
    // Явные факты у IDB-предиката.
    let mixed = msDb "r(a,b). e(b,c). r(X,Y) :- e(X,Y).\n"
    Assert.True((MagicSets.rewrite mixed (msQuery "?- r(a, X).")).IsNone)
    // Ответ при fallback всё равно верен.
    Assert.Equal<string list>(
        msAnswers (queryWith false mixed (msQuery "?- r(a, X).") msLimits),
        msAnswers (queryWith true mixed (msQuery "?- r(a, X).") msLimits))


let private reachProgCmp (recRule: string) =
    "edge(1, 2). edge(2, 3). edge(3, 4). edge(4, 2). edge(3, 3). edge(7, 8). edge(8, 9).\nreach(X, Y) :- edge(X, Y).\n" + recRule + "\n"

// ------------------------------------------------------------
// Magic sets: сравнения и арифметика
// ------------------------------------------------------------

let private isCmpLit (l: Lit) =
    match l with
    | Eq _ | Neq _ | Lt _ | Gt _ | Le _ | Ge _ | Arith _ -> true
    | _ -> false

/// Генератор рекурсивных программ с числовыми данными и литералами
/// Eq/Neq/Lt/Gt/Le/Ge/Arith (+ изредка Neg и count). Арифметика ограничена
/// сравнениями-барьерами, чтобы вычисление завершалось.
let private msGenCmp (rng: FuzzRng) : string * (string * int) list =
    let sb = Text.StringBuilder()
    let bases = [ "b0"; "b1"; "b2" ]
    for p in bases do
        for _ in 1 .. 3 + rng.NextInt 6 do
            sb.AppendLine($"{p}({rng.NextInt 6}, {rng.NextInt 6}).") |> ignore
    let ders = [ for i in 0 .. 1 + rng.NextInt 3 -> $"d{i}" ]
    let dArity = ders |> List.map (fun p -> p, 1 + rng.NextInt 3)
    let arityOf p =
        if List.contains p bases then 2 else dArity |> List.find (fun (q, _) -> q = p) |> snd
    let allPreds = Array.ofList (bases @ ders)
    let varNames = [| "A"; "B"; "C"; "D"; "E" |]
    for p in ders do
        for _ in 1 .. 1 + rng.NextInt 3 do
            let bound = ResizeArray<Name>()
            let body = ResizeArray<Lit>()
            let mutable fresh = 0
            let newVar () =
                let v = varNames.[min fresh (varNames.Length - 1)]
                fresh <- fresh + 1
                v
            let pickBound () = if bound.Count > 0 then Var bound.[rng.NextInt bound.Count] else Int (int64 (rng.NextInt 6))
            let pickVal () = if rng.Chance(1, 3) then Int (int64 (rng.NextInt 6)) else pickBound ()
            let addNew () =
                if fresh < varNames.Length then
                    let v = newVar ()
                    bound.Add v
                    Some (Var v)
                else None
            for _ in 1 .. 1 + rng.NextInt 2 do
                let p' = rng.Pick allPreds
                let terms =
                    [ for _ in 1 .. arityOf p' do
                        let r = rng.NextInt 10
                        if r < 4 && fresh < varNames.Length then
                            let v = newVar ()
                            bound.Add v
                            Var v
                        elif r < 8 && bound.Count > 0 then Var bound.[rng.NextInt bound.Count]
                        else Int (int64 (rng.NextInt 6)) ]
                body.Add (Pos { Predicate = p'; Terms = terms })
            for _ in 1 .. 1 + rng.NextInt 3 do
                match rng.NextInt 12 with
                | 0 | 1 -> body.Add (Neq (pickBound (), pickVal ()))
                | 2 -> body.Add (Lt (pickBound (), pickVal ()))
                | 3 -> body.Add (Gt (pickBound (), pickVal ()))
                | 4 -> body.Add (Le (pickBound (), pickVal ()))
                | 5 -> body.Add (Ge (pickBound (), pickVal ()))
                | 6 ->
                    // Eq: присваивание новой переменной (или тест, если лимит имён).
                    let rhs = (if rng.Chance(1, 5) then pickBound () else Int (int64 (rng.NextInt 6)))
                    (match addNew () with
                     | Some v -> body.Add (Eq (v, rhs))
                     | None -> body.Add (Eq (pickBound (), rhs)))
                | 7 | 8 | 9 ->
                    let op = [| Add; Sub; Mul; Mod |].[rng.NextInt 4]
                    let l, r = pickBound (), Int (int64 (1 + rng.NextInt 3))
                    let res =
                        if rng.Chance(1, 6) then pickBound ()
                        else (match addNew () with Some v -> v | None -> pickBound ())
                    body.Add (Arith (res, op, l, r))
                    body.Add (Lt (res, Int 9L))
                    body.Add (Gt (res, Int -9L))
                | 10 ->
                    if rng.Chance(1, 2) then
                        body.Add (Neg { Predicate = rng.Pick [| "b0"; "b1"; "b2" |]; Terms = [ pickBound (); pickBound () ] })
                    else
                        match addNew () with
                        | Some v -> body.Add (Count ({ Predicate = rng.Pick [| "b0"; "b1"; "b2" |]; Terms = [ pickBound (); Var "_Loc" ] }, v))
                        | None -> ()
                | _ -> body.Add (Neq (pickBound (), pickBound ()))
            // Изредка литерал оказывается до связывания (unsafe / fallback).
            if rng.Chance(1, 15) && body.Count > 1 then
                let l = body.[body.Count - 1]
                body.RemoveAt(body.Count - 1)
                body.Insert(0, l)
            let headTerms =
                [ for _ in 1 .. arityOf p do
                    if bound.Count > 0 && rng.Chance(9, 10) then Var bound.[rng.NextInt bound.Count]
                    else Int (int64 (rng.NextInt 6)) ]
            let rule = { Head = { Predicate = p; Terms = headTerms }; Body = List.ofSeq body; Source = None }
            sb.AppendLine($"{rule}.") |> ignore
    sb.ToString(), dArity

[<Fact>]
let ``Property: magic sets answers == plain answers (comparisons and arithmetic)`` () =
    let seeds = [| 20261101L; 31415L; 2718L; 161803L; 4242L; 99991L; 5150L; 8086L |]
    let cases = 600
    let mutable total = 0
    let mutable rewritten = 0
    let mutable withCmp = 0
    let mutable withArith = 0
    let mutable nonEmpty = 0
    let mutable nonEmptyCmp = 0
    let mutable built = 0
    for seedV in seeds do
        let rng = FuzzRng seedV
        for i = 1 to cases do
            let prog, ders = msGenCmp rng
            match Datalog.Cli.buildDatabase prog with
            | Error _ -> ()
            | Ok db ->
                built <- built + 1
                for _ in 1 .. 3 do
                    let (p, ar) = ders.[rng.NextInt ders.Length]
                    // Константы запроса: либо из реальной модели (ответы непустые), либо случайные.
                    let allFree = "?- " + p + "(" + String.Join(", ", [ for k in 1 .. ar -> $"X{k}" ]) + ")."
                    let modelRows =
                        match queryWith false db (msQuery allFree) msLimits with
                        | Ok xs -> xs |> List.map (fun a -> a.Atom.Terms |> List.map string |> Array.ofList)
                        | Error _ -> []
                    let row = if modelRows.IsEmpty || rng.Chance(1, 4) then None else Some (modelRows.[rng.NextInt modelRows.Length])
                    let terms =
                        [ for k in 1 .. ar ->
                            if rng.Chance(1, 2) then (match row with Some r -> r.[k - 1] | None -> string (rng.NextInt 7))
                            else (if rng.Chance(1, 4) && k > 1 then "X1" else $"X{k}") ]
                    let qtext = "?- " + p + "(" + String.Join(", ", terms) + ")."
                    let q = msQuery qtext
                    let plain = msAnswers (queryWith false db q msLimits)
                    let magic = msAnswers (queryWith true db q msLimits)
                    total <- total + 1
                    match MagicSets.rewrite db q with
                    | Some rdb ->
                        rewritten <- rewritten + 1
                        let adorned = rdb.Rules |> List.filter (fun r -> not (r.Head.Predicate.StartsWith "$"))
                        if adorned |> List.exists (fun r -> r.Body |> List.exists isCmpLit) then
                            withCmp <- withCmp + 1
                            if not plain.IsEmpty && not (plain.Head.StartsWith "ERROR") then nonEmptyCmp <- nonEmptyCmp + 1
                        if adorned |> List.exists (fun r -> r.Body |> List.exists (function Arith _ -> true | _ -> false)) then
                            withArith <- withArith + 1
                        Assert.False(rdb.Rules |> List.exists (fun r -> r.Head.Predicate.StartsWith "$" && r.Body |> List.exists isCmpLit))
                    | None -> ()
                    if not plain.IsEmpty then nonEmpty <- nonEmpty + 1
                    Assert.True((plain = magic), $"seed={seedV} #{i}: {qtext}\nplain={plain}\nmagic={magic}\n{prog}")
    printfn "magic cmp invariant: программ %d, запросов %d, magic %d, с cmp/Arith в переписанной %d (Arith %d, непустых %d), непустых всего %d" built total rewritten withCmp withArith nonEmptyCmp nonEmpty
    Assert.True(withCmp > 300, $"magic с cmp/Arith применён лишь в {withCmp} из {total}")
    Assert.True(withArith > 100, $"magic с Arith лишь в {withArith}")
    Assert.True(nonEmptyCmp > 100, $"непустых с cmp лишь {nonEmptyCmp}")

[<Fact>]
let ``Property: magic sets == plain on comparison-over-recursion template programs`` () =
    let rng = FuzzRng 20261105L
    let nodes = [| "1"; "2"; "3"; "4"; "5"; "6" |]
    let mutable total = 0
    let mutable withCmp = 0
    for i = 1 to 120 do
        let sb = Text.StringBuilder()
        for n in nodes do sb.AppendLine($"node({n}).") |> ignore
        for _ in 1 .. 3 + rng.NextInt 9 do
            sb.AppendLine($"edge({rng.Pick nodes}, {rng.Pick nodes}).") |> ignore
        sb.AppendLine("r1(X, Y) :- edge(X, Y).") |> ignore
        sb.AppendLine("r1(X, Y) :- edge(X, Z), r1(Z, Y), Z != Y.") |> ignore
        sb.AppendLine("r2(X, Y) :- edge(X, Y), X < Y.") |> ignore
        sb.AppendLine("r2(X, Y) :- r2(X, Z), edge(Z, Y), Z < Y.") |> ignore
        sb.AppendLine("r3(X, Y, 0) :- edge(X, Y).") |> ignore
        sb.AppendLine("r3(X, Y, N) :- r3(X, Z, M), edge(Z, Y), N = M + 1, N < 5.") |> ignore
        sb.AppendLine("r4(X, Y) :- edge(X, Y), Z = 2, r4b(Z).") |> ignore
        sb.AppendLine("r4b(Y) :- node(Y), Y >= 2.") |> ignore
        sb.AppendLine("r4b(Y) :- r4(Y, _).") |> ignore
        sb.AppendLine("r5(X, Y) :- edge(X, Y), Z = X + Y, Z > 4.") |> ignore
        sb.AppendLine("r5(X, Y) :- r5(X, Z), edge(Z, Y), W = Z * 2, W != Y.") |> ignore
        sb.AppendLine("r6(X, Y) :- node(X), node(Y), X != Y, not r1(X, Y).") |> ignore
        sb.AppendLine("r7(X, N) :- node(X), count(r1(X, _), N), N > 1.") |> ignore
        sb.AppendLine("r8(X, M) :- node(X), count(r2(X, _), N), M = N + 1.") |> ignore
        sb.AppendLine("r9(X, Y) :- r1(X, Y), r7(Y, N), r7(X, M), N <= M.") |> ignore
        let db = msDb (sb.ToString())
        let preds = [| "r1", 2; "r2", 2; "r3", 3; "r4", 2; "r5", 2; "r6", 2; "r7", 2; "r8", 2; "r9", 2 |]
        for _ in 1 .. 8 do
            let (p, ar) = preds.[rng.NextInt preds.Length]
            let terms =
                [ for k in 1 .. ar ->
                    if rng.Chance((if k = 1 then 3 else 1), 4) then rng.Pick nodes else $"X{k}" ]
            let qtext = "?- " + p + "(" + String.Join(", ", terms) + ")."
            let q = msQuery qtext
            let plain = msAnswers (queryWith false db q msLimits)
            let magic = msAnswers (queryWith true db q msLimits)
            total <- total + 1
            match MagicSets.rewrite db q with
            | Some rdb ->
                if rdb.Rules |> List.exists (fun r -> not (r.Head.Predicate.StartsWith "$") && r.Body |> List.exists isCmpLit) then
                    withCmp <- withCmp + 1
            | None -> ()
            Assert.True((plain = magic), $"#{i}: {qtext}\nplain={plain}\nmagic={magic}\n{sb}")
    printfn "magic cmp template: %d запросов, magic с cmp/Arith %d" total withCmp
    Assert.True(withCmp > total / 3, $"magic с cmp лишь в {withCmp} из {total}")

[<Fact>]
let ``Magic sets: reach with comparison / arithmetic is rewritten and equals plain`` () =
    let db1 = msDb (reachProgCmp "reach(X, Y) :- edge(X, Z), reach(Z, Y), Z != Y.")
    let db2 = msDb (reachProgCmp "reach(X, Y) :- edge(X, Z), reach(Z, Y), W = Z + 1, W > 1.")
    let db3 = msDb (reachProgCmp "reach(X, Y) :- edge(X, Z), reach(Z, Y), Z < 100, X <= Z.")
    let db4 = msDb (reachProgCmp "reach(X, Y) :- edge(X, Z), W = 2, reach(Z, Y), Z != W.")
    for db in [ db1; db2; db3; db4 ] do
        for qt in [ "?- reach(1, Y)."; "?- reach(2, Y)."; "?- reach(1, 4)."; "?- reach(X, 3)."; "?- reach(9, Y)." ] do
            let q = msQuery qt
            let rw = MagicSets.rewrite db q
            Assert.True(rw.IsSome, qt)
            Assert.True(rw.Value.Rules |> List.exists (fun r -> not (r.Head.Predicate.StartsWith "$") && r.Body |> List.exists isCmpLit), qt)
            Assert.False(rw.Value.Rules |> List.exists (fun r -> r.Head.Predicate.StartsWith "$" && r.Body |> List.exists isCmpLit), qt)
            Assert.Equal<string list>(msAnswers (queryWith false db q msLimits), msAnswers (queryWith true db q msLimits))
    Assert.NotEmpty(msAnswers (queryWith true db1 (msQuery "?- reach(1, Y).") msLimits))
    // Arith с уже связанным результатом (вычислитель перезаписывает) -> fallback.
    let bad = msDb "edge(1,2). reach(X, Y) :- edge(X, Y), Y = Y + 1.\n"
    Assert.True((MagicSets.rewrite bad (msQuery "?- reach(1, Y).")).IsNone)
    Assert.Equal<string list>(
        msAnswers (queryWith false bad (msQuery "?- reach(1, Y).") msLimits),
        msAnswers (queryWith true bad (msQuery "?- reach(1, Y).") msLimits))

[<Fact>]
let ``Magic sets: scale smoke - binary tree and long chain`` () =
    // Двоичное дерево 1023 узла: plain считает ~8k reach-фактов,
    // magic — только поддерево запрошенного узла.
    let sb = Text.StringBuilder()
    for i in 1 .. 511 do
        sb.AppendLine($"edge(n{i}, n{2 * i}). edge(n{i}, n{2 * i + 1}).") |> ignore
    sb.AppendLine("reach(X, Y) :- edge(X, Y).") |> ignore
    sb.AppendLine("reach(X, Y) :- reach(X, Z), edge(Z, Y).") |> ignore
    let db = msDb (sb.ToString())
    let q = msQuery "?- reach(n100, X)."
    let sw = Diagnostics.Stopwatch.StartNew()
    let rp = queryWithStatsWith false db q msLimits
    let tPlain = sw.ElapsedMilliseconds
    sw.Restart()
    let rm = queryWithStatsWith true db q msLimits
    let tMagic = sw.ElapsedMilliseconds
    match rp, rm with
    | Ok (ap, sp), Ok (am, sm) ->
        Assert.Equal<string list>(ap |> List.map string, am |> List.map string)
        Assert.Equal(14, am.Length)   // n100 (уровень 6, дерево до уровня 9): 2+4+8 потомков
        Assert.True(sm.DerivedFacts * 20 < sp.DerivedFacts, $"magic выведено {sm.DerivedFacts} vs plain {sp.DerivedFacts}")
        printfn "tree: plain выведено %d, %d мс (вызов %d мс); magic выведено %d, %d мс (вызов %d мс)" sp.DerivedFacts sp.ElapsedMs tPlain sm.DerivedFacts sm.ElapsedMs tMagic
    | a, b -> failwith (sprintf "tree query failed: plain=%A magic=%A" (a |> Result.map snd) (b |> Result.map snd))
    // Цепочка 3000 узлов: plain дал бы ~4.5 млн фактов; считаем только magic.
    let sc = Text.StringBuilder()
    for i in 0 .. 2998 do sc.AppendLine($"edge(m{i}, m{i + 1}).") |> ignore
    sc.AppendLine("reach(X, Y) :- edge(X, Y).") |> ignore
    sc.AppendLine("reach(X, Y) :- reach(X, Z), edge(Z, Y).") |> ignore
    let dbc = msDb (sc.ToString())
    let sw2 = Diagnostics.Stopwatch.StartNew()
    match queryWithStatsWith true dbc (msQuery "?- reach(m2990, X).") msLimits with
    | Ok (ans, st) ->
        Assert.Equal(9, ans.Length)
        Assert.True(st.DerivedFacts < 200, $"магическая модель велика: {st.DerivedFacts}")
        printfn "chain: magic %d выведено, %d мс" st.DerivedFacts sw2.ElapsedMilliseconds
    | _ -> failwith "chain query failed"

// ------------------------------------------------------------
// perf/load-opt: характеризация поведения ДО оптимизаций
// (потоковый CSV, индекс запроса, ленивый/потоковый factsHash).
// Эти тесты зафиксированы на старом коде и обязаны проходить после правок.
// ------------------------------------------------------------

/// Результат csvAtoms в виде строки для сверки: термы либо «ERR строка N: текст».
let private loCsv (pred: string) (ea: int option) (hdr: bool) (text: string) : string =
    match Datalog.Csv.csvAtoms pred ea hdr text with
    | Ok atoms -> atoms |> List.map (fun a -> a.Terms |> List.map (fun t -> sprintf "%A" t) |> String.concat ";") |> String.concat " | "
    | Error e -> "ERR " + string e

[<Fact>]
let ``LoadOpt csv: quotes, doubled quotes, newline in quotes, CRLF, BOM, empty lines`` () =
    let text = "﻿a,b\r\n\r\n\"x,y\",\"he said \"\"hi\"\"\"\r\n\"line1\nline2\",3\r\n\r\n"
    match Datalog.Csv.csvAtoms "p" None false text with
    | Ok atoms ->
        Assert.Equal<Term list list>(
            [ [ Const "a"; Const "b" ]
              [ Str "x,y"; Str "he said \"hi\"" ]
              [ Str "line1\nline2"; Int 3L ] ],
            atoms |> List.map (fun a -> a.Terms))
        Assert.True(atoms |> List.forall (fun a -> a.Predicate = "p"))
    | Error e -> failwith (string e)
    // LF без хвостового перевода, пустая ячейка, пустая ячейка в кавычках
    Assert.Equal<Term list list>(
        [ [ Const "a"; Str ""; Int 1L ]; [ Str ""; Str ""; Const "z" ] ],
        match Datalog.Csv.csvAtoms "p" None false "a,,1\n\"\",\"\",z" with Ok xs -> xs |> List.map (fun a -> a.Terms) | Error e -> failwith (string e))

[<Fact>]
let ``LoadOpt csv: cell typing int dec const str`` () =
    let cells = [ "42"; "-7"; "+5"; "007"; "1.5"; "-0.25"; "1."; ".5"; "1.2.3"; "abc"; "node_1"; "Abc"; "a b"; " 42 "; "HttpServer.POST /score"; "99999999999999999999"; "x-y"; "é"; "1e5" ]
    let text = (cells |> List.map (fun c -> "\"" + c.Replace("\"", "\"\"") + "\"") |> String.concat ",") + "\n"
    match Datalog.Csv.csvAtoms "p" None false text with
    | Ok [ a ] -> Assert.Equal<Term list>(cells |> List.map Datalog.Csv.csvTerm, a.Terms)
    | other -> failwith (sprintf "%A" other)

[<Fact>]
let ``LoadOpt csv: error messages and line numbers`` () =
    // ragged: номер строки НАЧАЛА; многострочная ячейка сдвигает счёт
    Assert.Equal("ERR строка 4: строка из 1 колонок, а ожидалось 2 (арность p/2)", loCsv "p" None false "a,b\n\"x\ny\",1\nc\n")
    Assert.Equal("ERR строка 2: строка из 3 колонок, а ожидалось 2 (арность p/2)", loCsv "p" None false "a,b\nc,d,e\n")
    // арность первой строки против ожидаемой
    Assert.Equal("ERR строка 1: строка данных из 2 колонок, а ожидалось 3 (арность p/3)", loCsv "p" (Some 3) false "a,b\nc,d\n")
    Assert.Equal("ERR строка 2: строка данных из 2 колонок, а ожидалось 3 (арность p/3)", loCsv "p" (Some 3) true "h1,h2,h3\na,b\n")
    // header против ожидаемой арности: приоритетнее
    Assert.Equal("ERR строка 1: header из 3 колонок, а ожидалось 2 (арность p/2)", loCsv "p" (Some 2) true "h1,h2,h3\na,b\n")
    // header задаёт арность (ожидаемой нет): первая строка не совпала -> ragged
    Assert.Equal("ERR строка 2: строка из 2 колонок, а ожидалось 3 (арность p/3)", loCsv "p" None true "h1,h2,h3\na,b\n")
    // header после BOM и пустых строк: номер строки header = 3
    Assert.Equal("ERR строка 3: header из 3 колонок, а ожидалось 2 (арность p/2)", loCsv "p" (Some 2) true "﻿\n\nh1,h2,h3\na,b\n")
    // пусто / только header / только пустые строки
    Assert.Equal("ERR строка 1: нет строк данных — файл пуст или содержит только заголовок", loCsv "p" None false "")
    Assert.Equal("ERR строка 1: нет строк данных — файл пуст или содержит только заголовок", loCsv "p" None true "src,dst\n")
    Assert.Equal("ERR строка 1: нет строк данных — файл пуст или содержит только заголовок", loCsv "p" (Some 2) false "\n\r\n\n")
    // незакрытые кавычки: строка = номер строки в конце файла
    Assert.Equal("ERR строка 3: незакрытые кавычки — нет закрывающей '\"'", loCsv "p" None false "a,b\n\"unclosed,2\n")
    // приоритет: ошибка разбора важнее ragged/header/arity из начала файла
    Assert.Equal("ERR строка 4: незакрытые кавычки — нет закрывающей '\"'", loCsv "p" None false "a,b\nc\n\"oops\n")
    Assert.Equal("ERR строка 3: незакрытые кавычки — нет закрывающей '\"'", loCsv "p" (Some 5) true "h\n\"oops\n")
    // из нескольких ragged-строк сообщается первая
    Assert.Equal("ERR строка 2: строка из 1 колонок, а ожидалось 2 (арность p/2)", loCsv "p" None false "a,b\nc\nd,e,f\n")

[<Fact>]
let ``LoadOpt csv: quote quirks of the automaton are preserved`` () =
    // кавычка в середине неквотированной ячейки — обычный символ;
    // текст после закрывающей кавычки приклеивается к ячейке; \r вне кавычек пропускается
    let cellsOf (s: string) =
        match Datalog.Csv.parseCsv s with
        | Ok rows -> rows |> List.map (fun (ln, cs) -> ln, cs)
        | Error e -> failwith (string e)
    Assert.Equal<(int * string list) list>([ 1, [ "ab\"cd"; "e" ] ], cellsOf "ab\"cd,e")
    Assert.Equal<(int * string list) list>([ 1, [ "abcd"; "e" ] ], cellsOf "\"ab\"cd,e")
    Assert.Equal<(int * string list) list>([ 1, [ "ab" ] ], cellsOf "a\rb\r\n")
    Assert.Equal<(int * string list) list>([ 1, [ "a\r\nb" ]; 3, [ "c" ] ], cellsOf "\"a\r\nb\"\nc\n")
    Assert.Equal<(int * string list) list>([ 2, [ ""; "" ] ], cellsOf "\n,\n")
    Assert.Equal<(int * string list) list>([ 1, [ "" ] ], cellsOf "\"\"\n")
    // номера строк начала
    Assert.Equal<(int * string list) list>([ 1, [ "a" ]; 2, [ "b" ]; 5, [ "c" ] ], cellsOf "a\nb\n\n\nc")

[<Fact>]
let ``LoadOpt csv: large mixed file, every cell equals csvTerm of its text`` () =
    // 10 000 строк: колонка 0 уникальна, 1 — 7 значений, 2 — 3 значения,
    // 3 — малокардинальна первые 5000 строк, потом уникальна (адаптивное отключение).
    let sb = Text.StringBuilder()
    sb.Append("h0,h1,h2,h3\n") |> ignore
    let pool = [| "42"; "abc"; "Abc"; "1.5"; "a b"; "-3"; "x_1" |]
    let rows = 10_000
    let cellText r c =
        match c with
        | 0 -> $"id{r}"
        | 1 -> pool.[r % 7]
        | 2 -> pool.[(r * 3) % 3]
        | _ -> if r < 5000 then pool.[r % 2] else string r
    for r in 0 .. rows - 1 do
        sb.Append(String.Join(",", [ for c in 0 .. 3 -> cellText r c ])).Append(if r % 2 = 0 then "\n" else "\r\n") |> ignore
    match Datalog.Csv.csvAtoms "p" (Some 4) true (sb.ToString()) with
    | Ok atoms ->
        Assert.Equal(rows, atoms.Length)
        atoms |> List.iteri (fun r a ->
            Assert.Equal<Term list>([ for c in 0 .. 3 -> Datalog.Csv.csvTerm (cellText r c) ], a.Terms))
    | Error e -> failwith (string e)

/// Копия старого factsHash (ToString + sort + String.concat "\n" + SHA256) —
/// эталон для проверки потокового варианта.
let private loOldFactsHash (facts: Set<Atom>) : string =
    let canon =
        facts
        |> Seq.map (fun a -> a.ToString())
        |> Seq.sortWith (fun x y -> String.CompareOrdinal(x, y))
        |> String.concat "\n"
    use sha = System.Security.Cryptography.SHA256.Create()
    sha.ComputeHash(Text.Encoding.UTF8.GetBytes canon)
    |> Array.take 8
    |> Array.map (fun b -> b.ToString("x2"))
    |> String.concat ""

let private loModels () : (string * Database) list =
    let gen = Text.StringBuilder()
    for i in 0 .. 299 do gen.AppendLine($"e(n{i}, n{(i * 7 + 1) % 300}, {i}).") |> ignore
    gen.AppendLine("r(X, Y) :- e(X, Y, _).") |> ignore
    gen.AppendLine("r(X, Z) :- r(X, Y), e(Y, Z, _).") |> ignore
    [ "empty", msDb "% пусто\n"
      "single", msDb "a(1)."
      "strings", msDb "s(\"he said \\\"hi\\\"\", \"тест é\", 1.5).\ns(\"a,b\", \"x\", -2).\nt(X) :- s(X, _, _)."
      "tc", msDb "edge(a,b). edge(b,c). edge(c,a). edge(c,d).\npath(X,Y) :- edge(X,Y).\npath(X,Z) :- path(X,Y), edge(Y,Z)."
      "gen300", msDb (gen.ToString()) ]

[<Fact>]
let ``LoadOpt hash: streaming factsHash equals the old concat-based hash`` () =
    for (name, db) in loModels () do
        match materializeWithStats db msLimits with
        | Ok (facts, stats) ->
            let expected = loOldFactsHash facts
            Assert.Equal(expected, factsHash facts)
            Assert.Equal(expected, stats.FactsHash)
        | Error e -> failwith $"{name}: {e}"
    // пустое множество — хеш пустой строки
    Assert.Equal(loOldFactsHash Set.empty, factsHash Set.empty)

[<Fact>]
let ``LoadOpt hash: pinned golden values`` () =
    let got =
        loModels ()
        |> List.map (fun (name, db) ->
            match materializeWithStats db msLimits with
            | Ok (_, stats) -> name + "=" + stats.FactsHash
            | Error e -> failwith $"{name}: {e}")
        |> String.concat ";"
    Assert.Equal("empty=e3b0c44298fc1c14;single=0fd084bcf779252f;strings=d224fafe839d5ef0;tc=f98ba64073cf33d9;gen300=e1c4597d88809736", got)

let private loAnswerModel () =
    msDb ("e(a,b,1). e(b,c,2). e(c,d,3). e(a,c,10). e(d,a,4).\nn(a). n(b). n(c). n(d). n(z).\n"
          + "r(X,Y) :- e(X,Y,_).\nr(X,Z) :- r(X,Y), e(Y,Z,_).\n"
          + "has(X) :- r(X, _).
iso(X) :- n(X), not has(X).
")

let private loQueries =
    [ "?- r(a, X)."
      "?- r(X, Y), n(Y), X != Y."
      "?- e(X, Y, W), W > 2."
      "?- n(X), not e(X, _, _)."
      "?- count(r(X, Y), N)."
      "?- iso(X)."
      "?- n(X), not iso(X)."
      "?- r(q, X)."
      "?- e(X, Y, W), r(Y, X)." ]

[<Fact>]
let ``LoadOpt answers: answerOnFacts pinned output on a model`` () =
    match materialize (loAnswerModel ()) msLimits with
    | Ok facts ->
        let got = loQueries |> List.map (fun q -> q + " => " + (answerOnFacts facts (msQuery q) |> List.map string |> String.concat " ; "))
        let expected =
            [ "?- r(a, X). => r(a, a)  [X = a] ; r(a, b)  [X = b] ; r(a, c)  [X = c] ; r(a, d)  [X = d]"
              "?- r(X, Y), n(Y), X != Y. => r(a, b)  [X = a, Y = b] ; r(a, c)  [X = a, Y = c] ; r(a, d)  [X = a, Y = d] ; r(b, a)  [X = b, Y = a] ; r(b, c)  [X = b, Y = c] ; r(b, d)  [X = b, Y = d] ; r(c, a)  [X = c, Y = a] ; r(c, b)  [X = c, Y = b] ; r(c, d)  [X = c, Y = d] ; r(d, a)  [X = d, Y = a] ; r(d, b)  [X = d, Y = b] ; r(d, c)  [X = d, Y = c]"
              "?- e(X, Y, W), W > 2. => e(a, c, 10)  [X = a, Y = c, W = 10] ; e(c, d, 3)  [X = c, Y = d, W = 3] ; e(d, a, 4)  [X = d, Y = a, W = 4]"
              "?- n(X), not e(X, _, _). => "
              "?- count(r(X, Y), N). => true  [N = 16]"
              "?- iso(X). => iso(z)  [X = z]"
              "?- n(X), not iso(X). => n(a)  [X = a] ; n(b)  [X = b] ; n(c)  [X = c] ; n(d)  [X = d]"
              "?- r(q, X). => "
              "?- e(X, Y, W), r(Y, X). => e(a, b, 1)  [X = a, Y = b, W = 1] ; e(a, c, 10)  [X = a, Y = c, W = 10] ; e(b, c, 2)  [X = b, Y = c, W = 2] ; e(c, d, 3)  [X = c, Y = d, W = 3] ; e(d, a, 4)  [X = d, Y = a, W = 4]" ]
        Assert.Equal<string list>(expected, got)
    | Error e -> failwith (string e)

// ------------------------------------------------------------
// perf/load-opt: тесты новых механизмов
// ------------------------------------------------------------

/// Эталон: ПРЕЖНИЙ посимвольный parseCsv (StringBuilder, список кортежей) —
/// для дифференциального теста потокового сканера.
let private loRefParseCsv (input: string) : Result<(int * string list) list, Datalog.Csv.CsvError> =
    let text = if input.Length > 0 && input.[0] = '﻿' then input.Substring(1) else input
    let rows = ResizeArray<int * string list>()
    let cells = ResizeArray<string>()
    let cell = Text.StringBuilder()
    let mutable line = 1
    let mutable rowStartLine = 1
    let mutable i = 0
    let mutable inQuotes = false
    let mutable rowStarted = false
    let mutable err: Datalog.Csv.CsvError option = None
    let finishCell () = cells.Add (cell.ToString()); cell.Clear() |> ignore
    let beginRow () = if not rowStarted then rowStarted <- true; rowStartLine <- line
    let finishRow () =
        finishCell ()
        rows.Add (rowStartLine, List.ofSeq cells)
        cells.Clear ()
        rowStarted <- false
    while i < text.Length && err.IsNone do
        let c = text.[i]
        if inQuotes then
            if c = '"' then
                if i + 1 < text.Length && text.[i + 1] = '"' then
                    cell.Append '"' |> ignore; i <- i + 2
                else inQuotes <- false; i <- i + 1
            elif c = '\n' then cell.Append '\n' |> ignore; line <- line + 1; i <- i + 1
            else cell.Append c |> ignore; i <- i + 1
        else
            match c with
            | '"' when cell.Length = 0 -> inQuotes <- true; beginRow (); i <- i + 1
            | ',' -> finishCell (); beginRow (); i <- i + 1
            | '\r' -> i <- i + 1
            | '\n' ->
                if rowStarted then finishRow ()
                line <- line + 1; i <- i + 1
            | _ -> cell.Append c |> ignore; beginRow (); i <- i + 1
    if err.IsNone && inQuotes then
        err <- Some { Line = line; Message = "незакрытые кавычки — нет закрывающей '\"'" }
    if err.IsNone && rowStarted then finishRow ()
    match err with
    | Some e -> Error e
    | None -> Ok (List.ofSeq rows)

/// Эталон: ПРЕЖНИЙ csvAtoms (поверх эталонного разбора, без интернирования).
let private loRefCsvAtoms (predicate: string) (expectedArity: int option) (hasHeader: bool) (input: string) : Result<Atom list, Datalog.Csv.CsvError> =
    match loRefParseCsv input with
    | Error e -> Error e
    | Ok allRows ->
        let headerRow, dataRows =
            if hasHeader then
                match allRows with
                | (hln, hcells) :: rest -> Some (hln, hcells), rest
                | [] -> None, []
            else None, allRows
        match dataRows with
        | [] -> Error { Line = 1; Message = "нет строк данных — файл пуст или содержит только заголовок" }
        | (_, first) :: _ ->
            let firstRowArity = List.length first
            let headerArity = match headerRow with Some (_, hcells) -> Some (List.length hcells) | None -> None
            let arity =
                match expectedArity with
                | Some a -> a
                | None -> match headerArity with Some a -> a | None -> firstRowArity
            if headerArity.IsSome && headerArity.Value <> arity then
                let hln = (headerRow |> Option.map fst).Value
                Error { Line = hln
                        Message = $"header из {headerArity.Value} колонок, а ожидалось {arity} (арность {predicate}/{arity})" }
            elif expectedArity.IsSome && firstRowArity <> expectedArity.Value then
                Error { Line = (match dataRows with (ln, _) :: _ -> ln | [] -> 1)
                        Message = $"строка данных из {firstRowArity} колонок, а ожидалось {expectedArity.Value} (арность {predicate}/{expectedArity.Value})" }
            else
                let bad = ResizeArray<Datalog.Csv.CsvError>()
                let atoms =
                    dataRows |> List.map (fun (ln, cells) ->
                        if List.length cells <> arity then
                            bad.Add { Line = ln
                                      Message = $"строка из {List.length cells} колонок, а ожидалось {arity} (арность {predicate}/{arity})" }
                            { Predicate = predicate; Terms = [] }
                        else { Predicate = predicate; Terms = cells |> List.map Datalog.Csv.csvTerm })
                if bad.Count > 0 then Error bad.[0]
                else Ok atoms

[<Fact>]
let ``LoadOpt csv: streaming scanner equals the old parser on random inputs`` () =
    let rng = Random(20261005)
    let alphabet = [| "a"; "b"; "Z"; "1"; "-"; "."; ","; ","; "\""; "\""; "\n"; "\n"; "\r\n"; "\r"; " "; "é"; "﻿" |]
    let mutable errors = 0
    let mutable oks = 0
    for _ in 1 .. 5_000 do
        let len = rng.Next(0, 40)
        let text = String.Join("", Array.init len (fun _ -> alphabet.[rng.Next alphabet.Length]))
        // parseCsv: те же строки и номера строк
        Assert.True((loRefParseCsv text = Datalog.Csv.parseCsv text), sprintf "parseCsv text=%A" text)
        // csvAtoms: те же атомы / та же ошибка при всех режимах
        for hdr in [ false; true ] do
            for ea in [ None; Some 1; Some 2; Some 3 ] do
                let expected = loRefCsvAtoms "p" ea hdr text
                let actual = Datalog.Csv.csvAtoms "p" ea hdr text
                match expected with Error _ -> errors <- errors + 1 | Ok _ -> oks <- oks + 1
                Assert.True((expected = actual), sprintf "text=%A hdr=%b ea=%A\nожидалось %A\nполучено  %A" text hdr ea expected actual)
    Assert.True(errors > 1000 && oks > 1000, $"ошибок {errors}, успехов {oks}: фаззер должен покрывать оба исхода")

[<Fact>]
let ``LoadOpt csv: interning shares equal cells within a column, typing unchanged`` () =
    let text = "id,name,n\nr1,alpha,7\nr2,alpha,7\nr3,Beta x,8\nr4,Beta x,7\n"
    match Datalog.Csv.csvAtoms "p" None true text with
    | Ok [ a1; a2; a3; a4 ] ->
        let t (a: Atom) i = a.Terms.[i]
        // равные значения колонки — один и тот же объект Term
        Assert.True(obj.ReferenceEquals(t a1 1, t a2 1))
        Assert.True(obj.ReferenceEquals(t a3 1, t a4 1))
        Assert.True(obj.ReferenceEquals(t a1 2, t a2 2))
        Assert.True(obj.ReferenceEquals(t a1 2, t a4 2))
        // и по-прежнему структурно равные с типизацией csvTerm
        Assert.Equal<Term>(Const "alpha", t a1 1)
        Assert.Equal<Term>(Str "Beta x", t a3 1)
        Assert.Equal<Term>(Int 7L, t a1 2)
        Assert.Equal<Term>(Const "r4", t a4 0)
        // разные значения — разные термы
        Assert.False(obj.ReferenceEquals(t a1 1, t a3 1))
    | other -> failwith (sprintf "%A" other)
    // одинаковое значение в РАЗНЫХ колонках — равные термы, интернирование по колонкам не смешивает типы
    match Datalog.Csv.csvAtoms "p" None false "x,x\nx,x\n" with
    | Ok [ a; b ] -> Assert.Equal<Term list>([ Const "x"; Const "x" ], a.Terms); Assert.Equal<Term list>(a.Terms, b.Terms)
    | other -> failwith (sprintf "%A" other)

[<Fact>]
let ``LoadOpt csv: adaptive interning drops near-unique columns, keeps low-cardinality ones`` () =
    // 3 окна по 4096 строк. Колонка 0 уникальна; 1 — 5 значений (интернируется всегда);
    // 2 — низкокардинальна первые 8192 строк, потом уникальна; 3 — уникальна в первом окне
    // (отключается после него), дальше одно и то же значение «same» (дубликаты НЕ разделяются).
    let rows = 12_288
    let cell r c =
        match c with
        | 0 -> $"u{r}"
        | 1 -> $"v{r % 5}"
        | 2 -> if r < 8192 then string (r % 3) else string (1000 + r)
        | _ -> if r < 4096 then $"w{r}" else "same"
    let sb = Text.StringBuilder()
    for r in 0 .. rows - 1 do
        sb.Append(String.Join(",", [ for c in 0 .. 3 -> cell r c ])).Append("\n") |> ignore
    match Datalog.Csv.csvAtoms "p" (Some 4) false (sb.ToString()) with
    | Ok atoms ->
        let arr = List.toArray atoms
        Assert.Equal(rows, arr.Length)
        let same r1 r2 c = obj.ReferenceEquals(arr.[r1].Terms.[c], arr.[r2].Terms.[c])
        // колонка 1 интернирована на всём протяжении (строки r и r+5 делят один Term, в т.ч. в последнем окне)
        Assert.True(same 0 5 1)
        Assert.True(same 0 12285 1)
        // колонка 2 в первых окнах интернирована
        Assert.True(same 0 3 2)
        // колонка 3 отключена после первого окна: равные значения, но разные объекты
        Assert.Equal<Term>(arr.[5000].Terms.[3], arr.[6000].Terms.[3])
        Assert.False(same 5000 6000 3)
        // значения всегда равны csvTerm независимо от режима колонки
        for r in [ 0; 1; 4095; 4096; 8191; 8192; 12287 ] do
            Assert.Equal<Term list>([ for c in 0 .. 3 -> Datalog.Csv.csvTerm (cell r c) ], arr.[r].Terms)
    | Error e -> failwith (string e)

[<Fact>]
let ``LoadOpt stats: factsHash is lazy and computed once on demand`` () =
    let db = msDb "edge(a,b). edge(b,c).\npath(X,Y) :- edge(X,Y).\npath(X,Z) :- path(X,Y), edge(Y,Z)."
    match materializeWithStats db msLimits with
    | Ok (facts, stats) ->
        Assert.False(stats.FactsHashLazy.IsValueCreated, "хеш не должен считаться при materialize")
        let h = stats.FactsHash
        Assert.True(stats.FactsHashLazy.IsValueCreated)
        Assert.Equal(loOldFactsHash facts, h)
        Assert.True(obj.ReferenceEquals(h, stats.FactsHash), "повторное обращение — то же значение")
        Assert.Contains("хеш: " + h, string stats)
    | Error e -> failwith (string e)

[<Fact>]
let ``LoadOpt materialize: final model is db facts plus derived, hash of big model unchanged`` () =
    // Множество = исходные + выведенные; Count/DerivedFacts согласованы, наивный вычислитель даёт ту же модель.
    for (name, db) in loModels () do
        match materializeWithStats db msLimits, materializeNaiveForTests db msLimits with
        | Ok (facts, stats), Ok naive ->
            Assert.True((facts = naive), $"{name}: модель отличается от наивной")
            Assert.Equal(facts.Count, stats.TotalFacts)
            Assert.Equal(facts.Count - db.Facts.Count, stats.DerivedFacts)
            Assert.True(Set.isSubset db.Facts facts)
        | a, b -> failwith $"{name}: {a |> Result.map snd} / {b}"

[<Fact>]
let ``LoadOpt answers: PreparedFacts shares one index across queries, answers equal answerOnFacts`` () =
    match materialize (loAnswerModel ()) msLimits with
    | Ok facts ->
        let prepared = PreparedFacts facts
        // один и тот же подготовленный объект — много запросов, дважды подряд (индекс не «портится» ленивыми колонками)
        for _ in 1 .. 2 do
            for qt in loQueries do
                let q = msQuery qt
                Assert.Equal<string list>(answerOnFacts facts q |> List.map string, answerOnPrepared prepared q |> List.map string)
    | Error e -> failwith (string e)

[<Fact>]
let ``LoadOpt answers: batch of queries over CLI equals single-query answers`` () =
    // ask --queries-file (один индекс на пакет) даёт те же ответы, что отдельные ask на каждый запрос.
    let dir = IO.Path.Combine(IO.Path.GetTempPath(), "loadopt_" + Guid.NewGuid().ToString("N"))
    IO.Directory.CreateDirectory dir |> ignore
    try
        let dl = IO.Path.Combine(dir, "m.dl")
        let qf = IO.Path.Combine(dir, "m.q")
        IO.File.WriteAllText(dl, "e(a,b,1). e(b,c,2). e(c,d,3).\nr(X,Y) :- e(X,Y,_).\nr(X,Z) :- r(X,Y), e(Y,Z,_).\n")
        let qs = [ "?- r(a, X)."; "?- r(X, d)."; "?- count(r(X, Y), N)." ]
        IO.File.WriteAllText(qf, String.Join("\n", qs))
        let run (args: string list) =
            let code, out = Datalog.Cli.run (List.toArray args)
            Assert.Equal(0, code)
            out
        let batch = run [ "ask"; dl; "--queries-file"; qf; "-f"; "json" ]
        let doc = JsonDocument.Parse batch
        let results = doc.RootElement.GetProperty("results").EnumerateArray() |> Seq.toList
        Assert.Equal(qs.Length, results.Length)
        for (q, r) in List.zip qs results do
            let single = JsonDocument.Parse(run [ "ask"; dl; q; "-f"; "json" ])
            let atoms (e: JsonElement) = e.GetProperty("answers").EnumerateArray() |> Seq.map (fun x -> x.GetProperty("atom").GetString() + (x.GetProperty("bindings").EnumerateObject() |> Seq.map (fun p -> p.Name + "=" + p.Value.ToString()) |> String.concat ",")) |> Seq.toList
            Assert.NotEmpty(atoms r)
            Assert.Equal<string list>(atoms single.RootElement, atoms r)
    finally
        IO.Directory.Delete(dir, true)

// ------------------------------------------------------------
// batch: несколько программ в одном процессе (общий кэш @csv)
// ------------------------------------------------------------

let private batchTempDir () =
    let dir = IO.Path.Combine(IO.Path.GetTempPath(), "batch_" + Guid.NewGuid().ToString("N"))
    IO.Directory.CreateDirectory dir |> ignore
    dir

/// Выполнить batch с видимым кэшем: (код, весь вывод, кэш).
let private runBatchWith (args: string list) =
    match Datalog.Cli.parseArgs (Array.ofList ("batch" :: args)) with
    | Error e -> failwith e
    | Ok opts ->
        let cache = Datalog.Cli.ImportCache()
        let sb = Text.StringBuilder()
        let code = Datalog.Cli.runBatch cache opts (fun s -> sb.Append s |> ignore) ignore
        code, sb.ToString(), cache

/// Секция batch (text) одной программы: «######## путь\n» + вывод отдельного ask
/// (как его печатает Program — с завершающим переводом строки).
let private section (prog: string) (args: string list) =
    let code, out = Datalog.Cli.run (Array.ofList ("ask" :: prog :: args))
    code, "######## " + prog + Environment.NewLine + out + Environment.NewLine

let private batchSetup () =
    let dir = batchTempDir ()
    let w (name: string) (text: string) = IO.File.WriteAllText(IO.Path.Combine(dir, name), text)
    let p (name: string) = IO.Path.Combine(dir, name)
    dir, w, p

[<Fact>]
let ``Batch: isolation - same derived predicate names in different programs do not collide`` () =
    let dir, w, p = batchSetup ()
    try
        w "e.csv" "a,b\n1,2\n2,3\n3,4\n"
        // Одинаковые имена производных предикатов (node, reach), разные правила.
        w "a.dl" "@csv e from \"e.csv\" header.\nnode(X) :- e(X, _).\nreach(X, Y) :- e(X, Y).\nreach(X, Z) :- reach(X, Y), e(Y, Z).\n"
        w "b.dl" "@csv e from \"e.csv\" header.\nnode(Y) :- e(_, Y).\nreach(X, Y) :- e(Y, X).\nown(5).\n"
        w "q1.q" "?- node(X).\n?- reach(X, Y).\n"
        let args = [ "--queries-file"; p "q1.q" ]
        let code, out, cache = runBatchWith [ p "a.dl"; "--queries-file"; p "q1.q"; p "b.dl"; "--queries-file"; p "q1.q" ]
        let ca, sa = section (p "a.dl") args
        let cb, sb = section (p "b.dl") args
        Assert.Equal(0, code)
        Assert.Equal(0, ca + cb)
        Assert.StartsWith(sa + sb, out)
        // Разные ответы доказывают, что модели не смешались.
        Assert.NotEqual<string>(sa.Replace(p "a.dl", ""), sb.Replace(p "b.dl", ""))
        Assert.Equal(1, cache.FilesRead)
        Assert.Equal(1, cache.Hits)
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Batch: shared CSV is parsed once, cached sets reused, own facts do not leak`` () =
    let dir, w, p = batchSetup ()
    try
        w "e.csv" "a,b\n1,2\n2,3\n"
        w "f.csv" "x\n7\n8\n"
        w "q.q" "?- c(N).\n"
        w "p1.dl" "@csv e from \"e.csv\" header.\nc(N) :- count(e(_, _), N).\n"
        w "p2.dl" "@csv e from \"e.csv\" header.\ne(9, 9).\nc(N) :- count(e(_, _), N).\n"   // свой факт поверх кэшированного набора
        w "p3.dl" "@csv e from \"e.csv\" header.\n@csv f from \"f.csv\" header.\nc(N) :- count(f(_), N).\nd(X) :- e(X, _).\n"
        w "p4.dl" "@csv f from \"f.csv\" header.\nc(N) :- count(f(_), N).\n"
        w "p5.dl" "@csv e from \"e.csv\" header.\nc(N) :- count(e(_, _), N).\n"   // повтор p1 — набор из кэша
        let progs = [ "p1.dl"; "p2.dl"; "p3.dl"; "p4.dl"; "p5.dl" ]
        let jobArgs = progs |> List.collect (fun n -> [ p n; "--queries-file"; p "q.q" ])
        let code, out, cache = runBatchWith jobArgs
        Assert.Equal(0, code)
        let expected = progs |> List.map (fun n -> snd (section (p n) [ "--queries-file"; p "q.q" ])) |> String.concat ""
        Assert.StartsWith(expected, out)
        Assert.Equal(2, cache.FilesRead)                 // e.csv и f.csv — по одному разу
        Assert.Equal(4, cache.Hits)                      // 6 обращений @csv - 2 чтения
        Assert.Contains("c(2)", out)                     // p1: без чужих фактов
        Assert.Contains("c(3)", out)                     // p2: e(9,9) только у p2
        Assert.Equal(0, cache.SetBuilds)                 // Set<Atom> с CSV-фактами в batch не собирается (слои EDB + интернирование)
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Batch: file changed between programs is re-read (same as separate runs)`` () =
    let dir, w, p = batchSetup ()
    try
        w "e.csv" "a,b\n1,2\n"
        w "q.q" "?- c(N).\n"
        let prog = "@csv e from \"e.csv\" header.\nc(N) :- count(e(_, _), N).\n"
        w "a.dl" prog
        w "b.dl" prog
        w "c.dl" prog
        match Datalog.Cli.parseArgs [| "batch"; p "a.dl"; "--queries-file"; p "q.q"; p "b.dl"; "--queries-file"; p "q.q"; p "c.dl"; "--queries-file"; p "q.q" |] with
        | Error e -> failwith e
        | Ok opts ->
            let cache = Datalog.Cli.ImportCache()
            let sb = Text.StringBuilder()
            // Файл меняется ПОСЛЕ первой программы, перед второй (заголовок b.dl уже напечатан).
            let emit (s: string) =
                sb.Append s |> ignore
                if s.StartsWith("######## " + p "b.dl") then
                    IO.File.WriteAllText(p "e.csv", "a,b\n1,2\n3,4\n5,6\n")
            let code = Datalog.Cli.runBatch cache opts emit ignore
            Assert.Equal(0, code)
            let out = sb.ToString()
            Assert.Equal(2, cache.FilesRead)
            Assert.Equal(1, cache.Reloads)
            Assert.Equal(1, cache.Hits)      // c.dl видит уже новую версию
            // a.dl — старая версия (1 строка), b.dl и c.dl — новая (3 строки).
            let ia, ib, ic = out.IndexOf("c(1)"), out.IndexOf("c(3)"), out.LastIndexOf("c(3)")
            Assert.True(ia >= 0 && ib > ia && ic > ib)
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Batch: one program failing does not stop others; exit code is the worst`` () =
    let dir, w, p = batchSetup ()
    try
        w "e.csv" "a\n1\n2\n"
        w "bad.csv" "a,b\n1\n"                      // рваная строка
        w "q.q" "?- c(N).\n"
        let ok = "@csv e from \"e.csv\" header.\nc(N) :- count(e(_), N).\n"
        w "ok1.dl" ok
        w "ok2.dl" ok
        w "badcsv1.dl" "@csv b from \"bad.csv\" header.\nc(N) :- count(b(_, _), N).\n"
        w "badcsv2.dl" "@csv b from \"bad.csv\" header.\nc(N) :- count(b(_, _), N).\n"
        w "badparse.dl" "c(N :- .\n"
        w "gate.dl" "@csv e from \"e.csv\" header.\nconstraint e(X) <= 1.\nc(N) :- count(e(_), N).\n"
        let qa = [ "--queries-file"; p "q.q" ]
        let jobs = [ "ok1.dl", []; "badcsv1.dl", []; "missing.dl", []; "badparse.dl", []; "badcsv2.dl", []; "gate.dl", [ "--gate" ]; "ok2.dl", [] ]
        let args = jobs |> List.collect (fun (n, extra) -> [ p n ] @ qa @ extra)
        let code, out, cache = runBatchWith args
        Assert.Equal(2, code)
        // Каждая секция совпадает с отдельным ask (включая тексты ошибок).
        let codes =
            jobs |> List.map (fun (n, extra) ->
                let c, s = section (p n) (qa @ extra)
                Assert.Contains(s, out)
                c)
        Assert.Equal<int list>([ 0; 2; 1; 2; 2; 2; 0 ], codes)
        // Ошибка CSV закэширована: bad.csv прочитан один раз, e.csv — один раз.
        Assert.Equal(2, cache.FilesRead)
        // Итог: строки exit= по порядку.
        Assert.Contains("######## итого", out)
        Assert.Contains(p "missing.dl" + ": exit=1", out)
        // Только 1 -> код 1; без ошибок -> 0.
        let c1, _, _ = runBatchWith [ p "ok1.dl"; "--queries-file"; p "q.q"; p "missing.dl"; "--queries-file"; p "q.q" ]
        Assert.Equal(1, c1)
        let c0, _, _ = runBatchWith [ p "ok1.dl"; "--queries-file"; p "q.q"; p "ok2.dl"; "--queries-file"; p "q.q" ]
        Assert.Equal(0, c0)
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Batch: limits are per program`` () =
    let dir, w, p = batchSetup ()
    try
        w "q.q" "?- n(X).\n"
        w "big.dl" "n(0).\nn(Y) :- n(X), X < 50, Y = X + 1.\n"
        w "small.dl" "n(1). n(2).\n"
        // Лимит 10 фактов: big превышает, small — нет; третье задание — свой лимит 1000.
        let code, out, _ = runBatchWith [ "--max-facts"; "10"; p "big.dl"; "--queries-file"; p "q.q"; p "small.dl"; "--queries-file"; p "q.q"; p "big.dl"; "--queries-file"; p "q.q"; "--max-facts"; "1000" ]
        Assert.Equal(2, code)
        let cb, sb = section (p "big.dl") [ "--queries-file"; p "q.q"; "--max-facts"; "10" ]
        let cs, ss = section (p "small.dl") [ "--queries-file"; p "q.q"; "--max-facts"; "10" ]
        let cb2, sb2 = section (p "big.dl") [ "--queries-file"; p "q.q"; "--max-facts"; "1000" ]
        Assert.Equal(2, cb)
        Assert.Equal(0, cs)
        Assert.Equal(0, cb2)
        Assert.StartsWith(sb + ss + sb2, out)
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Batch: Cli.run output equals concatenation of separate asks, json envelope wraps each ask result`` () =
    let dir, w, p = batchSetup ()
    try
        w "e.csv" "a,b\n1,2\n2,3\n"
        w "q.q" "#label: l1\n?- r(X, Y).\n"
        w "a.dl" "@csv e from \"e.csv\" header.\nr(X, Y) :- e(X, Y).\n"
        w "b.dl" "@csv e from \"e.csv\" header.\nr(Y, X) :- e(X, Y).\n"
        let qa = [ "--queries-file"; p "q.q"; "--stats" ]
        let norm (s: string) = Text.RegularExpressions.Regex.Replace(s, @"время: \d+ мс", "время: N мс")
        // text через Cli.run (то, что печатает Program): секции + итого.
        let code, out = Datalog.Cli.run (Array.ofList ([ "batch"; p "a.dl" ] @ qa @ [ p "b.dl" ] @ qa))
        Assert.Equal(0, code)
        let _, sa = section (p "a.dl") qa
        let _, sb = section (p "b.dl") qa
        Assert.StartsWith(norm (sa + sb), norm (out + Environment.NewLine))
        // json
        let jcode, jout = Datalog.Cli.run [| "batch"; "-f"; "json"; p "a.dl"; "--queries-file"; p "q.q"; p "b.dl"; "--queries-file"; p "q.q" |]
        Assert.Equal(0, jcode)
        let doc = JsonDocument.Parse jout
        let jobs = doc.RootElement.GetProperty("jobs").EnumerateArray() |> Seq.toList
        Assert.Equal(2, jobs.Length)
        Assert.Equal(0, doc.RootElement.GetProperty("exit").GetInt32())
        let compact (s: string) = s.Replace(" ", "").Replace("\n", "").Replace("\r", "")
        for (j, prog) in List.zip jobs [ "a.dl"; "b.dl" ] do
            Assert.Equal(p prog, j.GetProperty("program").GetString())
            let _, single = Datalog.Cli.run [| "ask"; p prog; "--queries-file"; p "q.q"; "-f"; "json" |]
            Assert.Equal(compact (JsonDocument.Parse(single).RootElement.GetRawText()), compact (j.GetProperty("result").GetRawText()))
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Batch: manifest with comments, quotes and per-line flags`` () =
    let root = batchTempDir ()
    let dir = IO.Path.Combine(root, "dir with space")
    IO.Directory.CreateDirectory dir |> ignore
    try
        let w (name: string) (text: string) = IO.File.WriteAllText(IO.Path.Combine(dir, name), text)
        let p (name: string) = IO.Path.Combine(dir, name)
        w "e.csv" "a\n1\n"
        w "q.q" "?- c(N).\n"
        w "a.dl" "@csv e from \"e.csv\" header.\nc(N) :- count(e(_), N).\n"
        w "m.txt" ("% комментарий\n\n# ещё\n\"" + p "a.dl" + "\" --queries-file \"" + p "q.q" + "\" --gate\n\"" + p "a.dl" + "\" --queries-file \"" + p "q.q" + "\" --max-facts 1\n")
        let code, out, cache = runBatchWith [ "--manifest"; p "m.txt" ]
        // Второе задание: лимит в 1 факт не хватает -> 2.
        Assert.Equal(2, code)
        let c1, s1 = section (p "a.dl") [ "--queries-file"; p "q.q"; "--gate" ]
        let c2, s2 = section (p "a.dl") [ "--queries-file"; p "q.q"; "--max-facts"; "1" ]
        Assert.Equal(0, c1)
        Assert.Equal(2, c2)
        Assert.StartsWith(s1 + s2, out)
        Assert.Equal(1, cache.FilesRead)
    finally IO.Directory.Delete(root, true)

[<Fact>]
let ``Batch: argument errors and defaults`` () =
    let isErr (args: string list) = match Datalog.Cli.parseArgs (Array.ofList ("batch" :: args)) with Error _ -> true | Ok _ -> false
    Assert.True(isErr [])                                              // нет программ
    Assert.True(isErr [ "--gate"; "a.dl"; "--queries-file"; "q.q" ])   // гейт до программы
    Assert.True(isErr [ "a.dl" ])                                      // нет запроса у задания
    Assert.True(isErr [ "-"; "--queries-file"; "q.q" ])                // stdin
    Assert.True(isErr [ "a.dl"; "--queries-file"; "q.q"; "--bogus" ])
    Assert.True(isErr [ "a.dl"; "--queries-file"; "q.q"; "-f"; "xml" ])
    Assert.True(isErr [ "--manifest"; "no-such-manifest.txt" ])
    // Умолчания лимитов до программы доходят до заданий; -f — на весь пакет.
    match Datalog.Cli.parseArgs [| "batch"; "--max-facts"; "7"; "a.dl"; "--queries-file"; "q.q"; "--max-facts"; "9"; "b.dl"; "--query"; "?- p(X)."; "-f"; "json" |] with
    | Ok o ->
        Assert.Equal(2, o.Jobs.Length)
        Assert.Equal(9, o.Jobs.[0].Limits.MaxFacts)
        Assert.Equal(7, o.Jobs.[1].Limits.MaxFacts)
        Assert.True(o.Jobs |> List.forall (fun j -> j.Format = Datalog.Renderer.Json))
    | Error e -> failwith e

[<Fact>]
let ``Batch: database built via cache equals database without cache`` () =
    let dir, w, p = batchSetup ()
    try
        w "e.csv" "a,b\n1,2\n2,3\n"
        w "f.csv" "x\n7\n"
        let src = "@csv e from \"e.csv\" header.\n@csv f from \"f.csv\" header.\nown(1).\nr(X) :- e(X, _).\n"
        let cache = Datalog.Cli.ImportCache()
        let plain = Datalog.Cli.buildDatabaseIn (Some dir) src
        let c1 = Datalog.Cli.buildDatabaseMultiWith (Some cache) [ ("", Some dir, src) ]
        let c2 = Datalog.Cli.buildDatabaseMultiWith (Some cache) [ ("", Some dir, src) ]
        match plain, c1, c2 with
        | Ok a, Ok b, Ok c ->
            Assert.Equal<Set<Atom>>(a.Facts, b.Facts)
            Assert.Equal<Set<Atom>>(a.Facts, c.Facts)
            Assert.Equal(4, a.Facts.Count)
            Assert.Equal(1, cache.SetHits)
        | _ -> failwith "ожидалась успешная загрузка"
    finally IO.Directory.Delete(dir, true)

// ------------------------------------------------------------
// Общий слой EDB (batch): материализация поверх неизменяемых слоёв CSV
// ------------------------------------------------------------

let private edbE : Atom list =
    [ for i in 0 .. 119 -> { Predicate = "e"; Terms = [ Int (int64 i); Int (int64 ((i * 7 + 1) % 120)) ] } ]
let private edbW : Atom list =
    [ for i in 0 .. 39 -> { Predicate = "w"; Terms = [ Int (int64 i); Str $"узел {i}" ] } ]

/// Слои EDB e/2 (120 фактов — выше порога колоночного индекса 32) и w/2 (строки).
let private edbLayers () = [ EdbLayer("e", edbE); EdbLayer("w", edbW) ]

/// Программа поверх EDB: собственные факты (дубликат базового e(0,1) и новый),
/// вывод в БАЗОВЫЙ предикат e, рекурсия, отрицание, агрегаты count/sum/max.
let private edbProgA = """
e(0, 1).
e(500, 501).
e(Y, X) :- e(X, Y), X > 100.
reach(X, Y) :- e(X, Y).
reach(X, Z) :- reach(X, Y), e(Y, Z).
leaf(X) :- e(X, Y), not e(Y, X).
deg(X, N) :- w(X, _), count(e(X, _), N).
tot(S) :- w(K, _), K = 3, sum(e(K, Y), Y, S).
mx(M) :- w(K, _), K = 3, max(e(K, Y), Y, M).
"""
/// Другая программа над теми же слоями: не определяет reach/deg, но читает их
/// под not и в агрегате — выведенное программой A видно быть не должно.
let private edbProgB = """
ok(X) :- w(X, _), not reach(X, X).
cnt(N) :- count(reach(_, _), N).
degs(N) :- count(deg(_, _), N).
ne(N) :- count(e(_, _), N).
"""
let private edbQueries =
    [ "?- reach(X, 5)."; "?- deg(X, N)."; "?- ok(X)."; "?- e(5, Y)."; "?- cnt(N)."; "?- ne(N)."; "?- leaf(X)."; "?- tot(S)."; "?- mx(M)." ]

/// Материализация программы двумя путями: обычным (все факты в db) и поверх слоёв.
let private edbBoth (edb: BaseEdb) (program: string) (limits: Limits) =
    let own = dbOf program
    let baseFacts = Set.ofList (edbE @ edbW)
    let full = { own with Facts = Set.union baseFacts own.Facts }
    materializeWithStats full limits, materializeShared edb own.Facts full limits

let private sameModel (plain: Result<Set<Atom> * Stats, EvalError>) (shared: Result<Set<Atom> * Stats * PreparedFacts, EvalError>) =
    match plain, shared with
    | Ok (f1, s1), Ok (f2, s2, prep) ->
        Assert.Equal<Set<Atom>>(f1, f2)
        Assert.Equal(s1.TotalFacts, s2.TotalFacts)
        Assert.Equal(s1.DerivedFacts, s2.DerivedFacts)
        Assert.Equal(s1.Iterations, s2.Iterations)
        Assert.Equal(s1.Strata, s2.Strata)
        Assert.Equal(s1.FactsHash, s2.FactsHash)
        Assert.Equal(factsHash f1, s2.FactsHash)
        // Ответы по индексу материализации = ответы по заново построенному.
        for qt in edbQueries do
            match parseStatement qt with
            | Ok (QueryStmt q) ->
                Assert.Equal<string list>(
                    answerOnFacts f1 q |> List.map string,
                    answerOnPrepared prep q |> List.map string)
            | _ -> failwith "bad query"
        f2
    | Error e1, Error e2 -> Assert.Equal(string e1, string e2); Set.empty
    | _ -> failwith "один путь вычислил модель, другой — ошибку"

[<Fact>]
let ``EDB layers: shared materialization equals plain (recursion, negation, aggregates, own facts, hash)`` () =
    let edb = BaseEdb(edbLayers ())
    Assert.Equal(160, edb.Count)
    let plain, shared = edbBoth edb edbProgA Limits.Default
    let m = sameModel plain shared
    Assert.Contains({ Predicate = "e"; Terms = [ Int 501L; Int 500L ] }, m)   // вывод в базовый предикат
    Assert.True(m.Count > 160)

[<Fact>]
let ``EDB layers: derived facts of one program are invisible to the next (not, aggregates, model)`` () =
    let edb = BaseEdb(edbLayers ())
    let a1p, a1s = edbBoth edb edbProgA Limits.Default
    let ma1 = sameModel a1p a1s
    // B над теми же слоями: reach/deg/e(500,501) из A не просачиваются.
    let bp, bs = edbBoth edb edbProgB Limits.Default
    let mb = sameModel bp bs
    Assert.False(mb |> Set.exists (fun a -> a.Predicate = "reach" || a.Predicate = "deg" || a.Predicate = "leaf"))
    Assert.DoesNotContain({ Predicate = "e"; Terms = [ Int 500L; Int 501L ] }, mb)
    Assert.Contains({ Predicate = "cnt"; Terms = [ Int 0L ] }, mb)
    Assert.Contains({ Predicate = "ne"; Terms = [ Int 120L ] }, mb)
    Assert.Equal(40, mb |> Set.filter (fun a -> a.Predicate = "ok") |> Set.count)
    // Повтор A после B даёт тот же результат; сами слои не изменились.
    let a2p, a2s = edbBoth edb edbProgA Limits.Default
    let ma2 = sameModel a2p a2s
    Assert.Equal<Set<Atom>>(ma1, ma2)
    Assert.Equal(160, edb.Count)

[<Fact>]
let ``EDB layers: MaxFacts counts base + own + derived facts like the plain path`` () =
    let edb = BaseEdb(edbLayers ())
    let total =
        match fst (edbBoth edb edbProgA Limits.Default) with
        | Ok (_, s) -> s.TotalFacts
        | Error e -> failwith (string e)
    for maxFacts in [ 10; 159; 160; 161; 200; total - 1; total; total + 1; 1_000_000 ] do
        let limits = { Limits.Default with MaxFacts = maxFacts }
        let plain, shared = edbBoth edb edbProgA limits
        sameModel plain shared |> ignore
        match shared with
        | Ok _ -> Assert.True(maxFacts >= total)
        | Error (LimitExceeded _) -> Assert.True(maxFacts < total)
        | Error e -> failwith (string e)

[<Fact>]
let ``EDB layers: hash stays equal when a program adds facts to a CSV predicate or a nullary fact`` () =
    let edb = BaseEdb(edbLayers ())
    // w получает собственные факты (слой w идёт в общую сортировку), e — блоком.
    let prog = "w(100, \"новый\").\nw(0, \"узел 0\").\nflag.\nz(X) :- e(X, _), X < 3.\n"
    let plain, shared = edbBoth edb prog Limits.Default
    sameModel plain shared |> ignore

let private normStats (s: string) =
    Text.RegularExpressions.Regex.Replace(s, @"время: \d+ мс", "время: T мс")

[<Fact>]
let ``Batch: shared EDB layers - results and hashes equal separate asks for different import sets`` () =
    let dir, w, p = batchSetup ()
    try
        let rows = [ for i in 0 .. 99 -> $"{i},{(i * 7 + 1) % 100}" ] |> String.concat "\n"
        w "e.csv" ("a,b\n" + rows + "\n")
        w "f.csv" ("x\n" + ([ for i in 0 .. 49 -> string i ] |> String.concat "\n") + "\n")
        w "q.q" "?- reach(X, 5).\n?- c(N).\n?- m(S).\n?- lone(X).\n"
        let common = "reach(X, Y) :- e(X, Y).\nreach(X, Z) :- reach(X, Y), e(Y, Z).\nc(N) :- count(reach(_, _), N).\n"
        w "p1.dl" ("@csv e from \"e.csv\" header.\n" + common + "lone(X) :- e(X, Y), not e(Y, X).\nm(S) :- sum(e(_, Y), Y, S).\n")
        w "p2.dl" ("@csv e from \"e.csv\" header.\n@csv f from \"f.csv\" header.\n" + common + "e(1000, 1).\nlone(X) :- f(X), e(X, Y), not reach(Y, X).\nm(S) :- sum(f(Y), Y, S).\n")
        w "p3.dl" "@csv f from \"f.csv\" header.\nc(N) :- count(f(_), N).\nm(S) :- max(f(Y), Y, S).\nlone(X) :- f(X), X > 47.\nreach(0, 0).\n"
        w "p4.dl" ("@csv e from \"e.csv\" header.\n" + common + "lone(X) :- e(X, Y), not e(Y, X).\nm(S) :- sum(e(_, Y), Y, S).\n")   // повтор p1
        let progs = [ "p1.dl"; "p2.dl"; "p3.dl"; "p4.dl" ]
        let qa = [ "--queries-file"; p "q.q"; "--stats" ]
        let code, out, cache = runBatchWith ([ "--stats" ] @ (progs |> List.collect (fun n -> [ p n; "--queries-file"; p "q.q" ])))
        Assert.Equal(0, code)
        let expected = progs |> List.map (fun n -> snd (section (p n) qa)) |> String.concat ""
        Assert.StartsWith(normStats expected, normStats out)
        Assert.Equal(2, cache.EdbBuilds)                 // слои e и f строятся по одному разу
        Assert.True(cache.EdbHits >= 2)                  // p3 (f) и p4 (e) берут готовые слои
    finally IO.Directory.Delete(dir, true)

[<Fact>]
let ``Batch: EDB layer of a changed CSV is rebuilt (stale layer is not reused)`` () =
    let dir, w, p = batchSetup ()
    try
        w "e.csv" "a,b\n1,2\n2,3\n"
        w "q.q" "?- n(N).\n"
        w "p.dl" "@csv e from \"e.csv\" header.\nn(N) :- count(e(_, _), N).\n"
        let cache = Datalog.Cli.ImportCache()
        let runOne () =
            match Datalog.Cli.parseArgs [| "batch"; p "p.dl"; "--queries-file"; p "q.q" |] with
            | Ok opts ->
                let sb = Text.StringBuilder()
                Datalog.Cli.runBatch cache opts (fun s -> sb.Append s |> ignore) ignore |> ignore
                sb.ToString()
            | Error e -> failwith e
        let out1 = runOne ()
        let out1b = runOne ()
        w "e.csv" "a,b\n1,2\n2,3\n3,4\n4,5\n"   // другой размер файла -> перечитывание
        let out2 = runOne ()
        Assert.Contains("n(2)", out1)
        Assert.Contains("n(2)", out1b)
        Assert.Contains("n(4)", out2)
        Assert.Equal(2, cache.EdbBuilds)
        Assert.Equal(1, cache.EdbHits)
    finally IO.Directory.Delete(dir, true)
