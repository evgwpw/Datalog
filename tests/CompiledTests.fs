module Datalog.CompiledTests

// ============================================================
// CompiledTests.fs
// ============================================================
// Инвариант скомпилированного плана (Plan.fs/Exec.fs): модель, статистика, хеш,
// ответы запросов, нарушения констрейнтов и вывод CLI при `--engine compiled`
// побитово равны интерпретатору (Interp.fs, эталон), а модель — ещё и наивной.
// Движок переключается ПО ПОТОКУ (EngineSwitches.With), тесты друг другу не мешают.
// ============================================================

open System
open Xunit
open Datalog.Ast
open Datalog.Evaluator

let private limits = { MaxFacts = 300000; MaxIterations = 10000; TimeoutMs = 120000 }

let private buildDb (prog: string) : Database =
    match Datalog.Cli.buildDatabase prog with
    | Ok db -> db
    | Error (k, m) -> failwith $"{k}: {m}"

let private withEngine (e: Engine) (f: unit -> 'a) : 'a = EngineSwitches.With(Some e, f)

/// Модель + статистика одним движком.
let private modelOf (e: Engine) (db: Database) =
    withEngine e (fun () -> materializeWithStats db limits)

/// Сравнить два результата materialize (модель, страты, итерации, факты, хеш).
let private assertSameModel (name: string) (db: Database) =
    match modelOf Engine.Interpreted db, modelOf Engine.Compiled db with
    | Ok (mi, si), Ok (mc, sc) ->
        Assert.True((mi = mc), $"{name}: модели interp и compiled различаются")
        Assert.Equal(si.Strata, sc.Strata)
        Assert.Equal(si.Iterations, sc.Iterations)
        Assert.Equal(si.TotalFacts, sc.TotalFacts)
        Assert.Equal(si.DerivedFacts, sc.DerivedFacts)
        Assert.Equal(si.FactsHash, sc.FactsHash)
        match materializeNaiveForTests db limits with
        | Ok naive -> Assert.True((mi = naive), $"{name}: interp != naive")
        | Error e -> failwith $"{name}: naive упал: {e}"
        Some mi
    | Error ei, Error ec ->
        Assert.Equal(string ei, string ec)
        None
    | Ok _, Error e -> failwith $"{name}: compiled упал, interp нет: {e}"
    | Error e, Ok _ -> failwith $"{name}: interp упал, compiled нет: {e}"

/// Ответы запроса (строки с привязками) одним движком — по готовой модели.
let private answersOf (e: Engine) (facts: Set<Atom>) (q: Query) : string list =
    withEngine e (fun () -> answerOnFacts facts q |> List.map string)

let private assertSameAnswers (name: string) (facts: Set<Atom>) (q: Query) =
    let a = answersOf Engine.Interpreted facts q
    let b = answersOf Engine.Compiled facts q
    Assert.True((a = b), $"{name}: ответы на {q.Goals} различаются:\n{a}\n{b}")

let private parseQuery (text: string) : Query =
    match Datalog.Cli.parseQueryText text with
    | Ok q -> q
    | Error e -> failwith e

/// Запросы по модели: все предикаты (все переменные; первый аргумент — константа первого факта).
let private autoQueries (facts: Set<Atom>) : Query list =
    facts
    |> Seq.groupBy (fun a -> a.Predicate, a.Terms.Length)
    |> Seq.collect (fun ((p, n), fs) ->
        let vars = [ for i in 1 .. n -> Var $"V{i}" ]
        let all = { Goals = [ Pos { Predicate = p; Terms = vars } ] }
        let first = Seq.head fs
        if n = 0 then [ all ]
        else
            let lastConst = List.rev first.Terms |> List.head
            [ all
              { Goals = [ Pos { Predicate = p; Terms = first.Terms.Head :: vars.Tail } ] }
              { Goals = [ Pos { Predicate = p; Terms = (vars |> List.take (n - 1)) @ [ lastConst ] } ] } ])
    |> List.ofSeq

let private assertProgram (name: string) (prog: string) =
    let db = buildDb prog
    match assertSameModel name db with
    | Some facts ->
        for q in autoQueries facts do assertSameAnswers name facts q
        // Констрейнты: те же нарушения (тексты и свидетели).
        let v1 = withEngine Engine.Interpreted (fun () -> checkConstraints db facts |> List.map string)
        let v2 = withEngine Engine.Compiled (fun () -> checkConstraints db facts |> List.map string)
        Assert.Equal<string list>(v1, v2)
    | None -> ()

// ------------------------------------------------------------
// examples/*.dl
// ------------------------------------------------------------

[<Fact>]
let ``Compiled equals interpreted equals naive on all examples (models, stats, answers, constraints)`` () =
    let root = IO.Path.Combine(__SOURCE_DIRECTORY__, "..")
    for file in IO.Directory.GetFiles(IO.Path.Combine(root, "examples"), "*.dl") do
        let fileName = IO.Path.GetFileName file
        if fileName <> "unsafe.dl" && fileName <> "disjunction-with-not.dl" then
            let source = IO.File.ReadAllText file
            let db =
                match Datalog.Cli.buildDatabaseIn (Some (IO.Path.GetDirectoryName file)) source with
                | Ok db -> db
                | Error (k, m) -> failwith $"{fileName}: {k}: {m}"
            match assertSameModel fileName db with
            | Some facts ->
                for q in autoQueries facts do assertSameAnswers fileName facts q
                // Запросы самой программы (?- ...).
                let stmts =
                    match Datalog.Parser.parseProgram source with
                    | Ok ss -> ss
                    | Error _ -> []
                for st in stmts do
                    match st with
                    | QueryStmt q -> assertSameAnswers fileName facts q
                    | _ -> ()
                let v1 = withEngine Engine.Interpreted (fun () -> checkConstraints db facts |> List.map string)
                let v2 = withEngine Engine.Compiled (fun () -> checkConstraints db facts |> List.map string)
                Assert.Equal<string list>(v1, v2)
            | None -> ()

// ------------------------------------------------------------
// Синтетика: рекурсия, отрицание, агрегаты, сравнения, арифметика, Eq
// ------------------------------------------------------------

[<Fact>]
let ``Compiled: recursion, big index buckets (>= 32 facts), repeated variables and constants`` () =
    // 80 рёбер на 40 узлах: предикаты > 32 фактов -> колоночные бакеты (LookupCol).
    let edges = [ for i in 0 .. 39 do
                    yield $"edge(n{i}, n{(i + 1) % 40})."
                    yield $"edge(n{i}, n{(i * 7 + 3) % 40})." ] |> String.concat "\n"
    assertProgram "tc" (edges + """
reach(X, Y) :- edge(X, Y).
reach(X, Z) :- reach(X, Y), edge(Y, Z).
loop(X) :- reach(X, X).
self(X) :- edge(X, X).
fromN0(Y) :- reach(n0, Y).
twoHop(X, Z) :- edge(X, Y), edge(Y, Z), X != Z.
""")

[<Fact>]
let ``Compiled: stratified negation and comparisons`` () =
    assertProgram "neg" """
node(a). node(b). node(c). node(d). node(e).
edge(a, b). edge(b, c). edge(d, e).
reach(X, Y) :- edge(X, Y).
reach(X, Z) :- reach(X, Y), edge(Y, Z).
unreach(X, Y) :- node(X), node(Y), not reach(X, Y), X != Y.
hasOut(X) :- edge(X, _).
sink(X) :- node(X), not hasOut(X).
w(a, 3). w(b, 5). w(c, 5). w(d, 1.5). w(e, 10).
heavy(X) :- w(X, N), N >= 5.
light(X) :- w(X, N), N < 5.
between(X) :- w(X, N), N > 2, N <= 5.
same(X, Y) :- w(X, N), w(Y, M), N = M, X != Y.
"""

[<Fact>]
let ``Compiled: arithmetic with int and decimal promotion, mod, Eq binding both directions`` () =
    assertProgram "arith" """
v(1). v(2). v(7). v(-3).
d(2.5). d(10).
inc(X, Y) :- v(X), Y = X + 1.
dbl(X, Y) :- v(X), Y = X * 2.
rest(X, Y) :- v(X), Y = X mod 3.
rest0(X) :- v(X), Z = X mod 0.
mix(X, Y) :- v(X), d(D), Y = X * D.
sub(X, Y) :- d(X), Y = X - 1.
eq3(X) :- v(X), X = 7.
eq4(X) :- v(X), 7 = X.
chk(X) :- v(X), Y = X + 1, Y = 3.
chk2(X) :- v(X), Y = X + 1, Z = X + 0, Y = Z.
big(X) :- v(X), Z = X * 9223372036854775807.
"""

[<Fact>]
let ``Compiled: aggregates count sum min max avg with grouping, empty groups, Dec, non-numeric`` () =
    assertProgram "agg" """
item(pen, 5). item(ink, 3). item(pad, 7). item(cap, 2.5).
bought(alice, pen). bought(alice, ink). bought(bob, pad). bought(bob, pen). bought(bob, ink).
person(alice). person(bob). person(carol).
price(P, N) :- item(P, N).
n(N) :- count(item(_, _), N).
perPerson(P, N) :- person(P), count(bought(P, _), N).
spentNames(P, S) :- person(P), sum(bought(P, I), I, S).
qty(alice, 2). qty(alice, 3). qty(bob, 4). qty(bob, 2.5).
sumq(P, S) :- person(P), sum(qty(P, Q), Q, S).
minq(P, S) :- person(P), min(qty(P, Q), Q, S).
maxq(P, S) :- person(P), max(qty(P, Q), Q, S).
avgq(P, S) :- person(P), avg(qty(P, Q), Q, S).
tot(S) :- sum(price(_, C), C, S).
mn(M) :- min(price(_, C), C, M).
mx(M) :- max(price(_, C), C, M).
av(A) :- avg(price(_, C), C, A).
nameSum(S) :- sum(item(N, _), N, S).
names(S) :- sum(person(X), X, S).
cnt0(N) :- count(bought(carol, _), N).
cmp(P) :- person(P), count(bought(P, _), 2).
sameCol(N) :- count(bought(X, X), N).
"""

[<Fact>]
let ``Compiled: integer aggregates and group by over a large relation`` () =
    let facts = [ for i in 0 .. 119 -> $"m(g{i % 6}, {i * 3 % 17}, s{i})." ] |> String.concat "\n"
    assertProgram "agg-big" (facts + """
grp(G) :- m(G, _, _).
cnt(G, N) :- grp(G), count(m(G, _, _), N).
sm(G, S) :- grp(G), sum(m(G, V, _), V, S).
mi(G, S) :- grp(G), min(m(G, V, _), V, S).
ma(G, S) :- grp(G), max(m(G, V, _), V, S).
av(G, S) :- grp(G), avg(m(G, V, _), V, S).
total(S) :- sum(m(_, V, _), V, S).
big(G) :- grp(G), count(m(G, _, _), N), N >= 20.
""")

[<Fact>]
let ``Compiled: integrity constraints and strings`` () =
    assertProgram "cons" """
person(alice). person(bob).
age(alice, 30). age(bob, -2). age(bob, 5).
label(1, "one"). label(2, "two"). label(3, "three").
:- age(P, A), A < 0.
:- person(P), count(age(P, _), N), N > 1.
:- label(X, S), S > "p".
cat(S) :- label(_, S), S != "two".
lt(X, Y) :- label(X, A), label(Y, B), A < B.
"""

[<Fact>]
let ``Compiled: same rule head reached through several bodies and facts with zero arity`` () =
    assertProgram "misc" """
flag.
p(1). p(2). p(3).
q(X) :- p(X), flag.
q(X) :- p(Y), X = Y + 10.
r :- q(11).
s(X, X) :- p(X).
t(X) :- s(X, Y), p(Y).
"""

[<Fact>]
let ``Compiled: magic sets queries match`` () =
    let prog = """
edge(a, b). edge(b, c). edge(c, d). edge(x, y). edge(y, z).
path(X, Y) :- edge(X, Y).
path(X, Z) :- path(X, Y), edge(Y, Z).
"""
    let db = buildDb prog
    for qt in [ "?- path(a, X)."; "?- path(X, d)."; "?- path(X, Y)."; "?- path(x, z)." ] do
        let q = parseQuery qt
        for magic in [ true; false ] do
            let r1 = withEngine Engine.Interpreted (fun () -> queryWith magic db q limits)
            let r2 = withEngine Engine.Compiled (fun () -> queryWith magic db q limits)
            match r1, r2 with
            | Ok a, Ok b -> Assert.Equal<string list>(a |> List.map string, b |> List.map string)
            | _ -> failwith "queryWith: ошибка"

// ------------------------------------------------------------
// Фаззинг: случайные безопасные стратифицированные программы
// ------------------------------------------------------------

/// Случайная программа: EDB e0/2, e1/2, e2/1 (целые и константы) + IDB d0..d3/2.
/// Тела: Pos-атомы EDB/нижних d (и своя рекурсия), затем Neq/сравнения/not над связанными
/// переменными, арифметика и агрегаты — только в нерекурсивных правилах.
let private randomProgram (seed: int) : string =
    let rnd = Random(seed)
    let sb = Text.StringBuilder()
    let value () = if rnd.Next 5 = 0 then [| "a"; "b"; "c" |].[rnd.Next 3] else string (rnd.Next 12)
    for _ in 1 .. 10 + rnd.Next 70 do sb.AppendLine($"e0({value ()}, {value ()}).") |> ignore
    for _ in 1 .. 5 + rnd.Next 40 do sb.AppendLine($"e1({value ()}, {rnd.Next 12}).") |> ignore
    for _ in 1 .. 3 + rnd.Next 8 do sb.AppendLine($"e2({value ()}).") |> ignore
    let vars = [| "X"; "Y"; "Z"; "W" |]
    for d in 0 .. 3 do
        for _ in 1 .. 1 + rnd.Next 3 do
            let recursive = rnd.Next 3 = 0
            let sources = [| "e0"; "e1" |] |> Array.append (if d > 0 then Array.init d (fun i -> $"d{i}") else [||])
            let pickArg () = if rnd.Next 6 = 0 then value () else vars.[rnd.Next vars.Length]
            let atoms = ResizeArray<string>()
            let bound = Collections.Generic.HashSet<string>()
            let addAtom (p: string) (arity: int) =
                let args = [ for _ in 1 .. arity -> pickArg () ]
                for a in args do if Char.IsUpper a.[0] then bound.Add a |> ignore
                let joined = String.concat ", " args
                atoms.Add($"{p}({joined})")
            for _ in 1 .. 1 + rnd.Next 3 do
                let p = sources.[rnd.Next sources.Length]
                addAtom p 2
            if rnd.Next 4 = 0 then addAtom "e2" 1
            if recursive then addAtom $"d{d}" 2
            while bound.Count = 0 do addAtom "e0" 2
            let bs = Array.ofSeq bound
            let b () = bs.[rnd.Next bs.Length]
            let lits = ResizeArray<string>(atoms)
            if rnd.Next 3 = 0 then lits.Add($"{b ()} != {b ()}")
            if rnd.Next 4 = 0 then lits.Add($"{b ()} < {b ()}")
            if rnd.Next 5 = 0 then lits.Add($"{b ()} >= {rnd.Next 12}")
            if rnd.Next 4 = 0 then lits.Add($"not e2({b ()})")
            if rnd.Next 6 = 0 then lits.Add($"{b ()} = {rnd.Next 12}")
            if rnd.Next 6 = 0 then lits.Add($"not e0({b ()}, {b ()})")
            if not recursive && rnd.Next 3 = 0 then
                let v = b ()
                lits.Add($"N = {v} + 1")
                bound.Add "N" |> ignore
            if not recursive && rnd.Next 4 = 0 then
                lits.Add($"Q = {rnd.Next 12}")
                bound.Add "Q" |> ignore
            if not recursive && rnd.Next 5 = 0 then
                let v = b ()
                match rnd.Next 4 with
                | 0 -> lits.Add($"count(e0({v}, _), C)")
                | 1 -> lits.Add($"sum(e1({v}, S0), S0, C)")
                | 2 -> lits.Add($"max(e1({v}, S0), S0, C)")
                | _ -> lits.Add($"min(e1(_, S0), S0, C)")
                bound.Add "C" |> ignore
            let all = Array.ofSeq bound
            let h1 = all.[rnd.Next all.Length]
            let h2 = all.[rnd.Next all.Length]
            let body = String.concat ", " lits
            sb.AppendLine($"d{d}({h1}, {h2}) :- {body}.") |> ignore
    sb.ToString()

[<Fact>]
let ``Compiled equals interpreted equals naive on 300 random programs`` () =
    let mutable checkedPrograms = 0
    for seed in 1 .. 300 do
        let prog = randomProgram seed
        match Datalog.Cli.buildDatabase prog with
        | Error (_, m) ->   // небезопасная/нестратифицируемая случайность — пропускаем
            if seed < 8 then Console.Error.WriteLine($"seed {seed}: {m}")
        | Ok db ->
            checkedPrograms <- checkedPrograms + 1
            match assertSameModel $"seed {seed}\n{prog}" db with
            | Some facts ->
                for q in autoQueries facts |> List.truncate 12 do assertSameAnswers $"seed {seed}" facts q
            | None -> ()
    Assert.True(checkedPrograms >= 150, $"слишком мало валидных случайных программ: {checkedPrograms}")

// ------------------------------------------------------------
// CLI: флаг --engine, batch
// ------------------------------------------------------------

[<Fact>]
let ``CLI: --engine compiled gives the same output as interp for run and ask, unknown engine is an error`` () =
    let root = IO.Path.Combine(__SOURCE_DIRECTORY__, "..")
    for name in [ "graph.dl"; "aggregates.dl"; "arith.dl"; "numbers.dl"; "taint.dl" ] do
        let path = IO.Path.Combine(root, "examples", name)
        for extra in [ [| "run" |]; [| "run"; "--stats" |] ] do
            let c1, o1 = Datalog.Cli.run (Array.append extra [| path; "--engine"; "interp" |])
            let c2, o2 = Datalog.Cli.run (Array.append extra [| path; "--engine"; "compiled" |])
            Assert.Equal(c1, c2)
            // время в --stats различается — нормализуем.
            let norm (s: string) = Text.RegularExpressions.Regex.Replace(s, @"время: \d+ мс", "время: N мс")
            Assert.Equal(norm o1, norm o2)
    let code, _ = Datalog.Cli.run [| "run"; IO.Path.Combine(root, "examples", "graph.dl"); "--engine"; "jit" |]
    Assert.Equal(1, code)

[<Fact>]
let ``CLI batch: --engine as common default and per job, output equals interp`` () =
    let dir = IO.Path.Combine(IO.Path.GetTempPath(), "cmp_" + Guid.NewGuid().ToString("N"))
    IO.Directory.CreateDirectory dir |> ignore
    let p (n: string) = IO.Path.Combine(dir, n)
    try
        IO.File.WriteAllText(p "e.csv", "a,b\n" + ([ for i in 0 .. 59 -> $"{i},{(i * 7 + 1) % 60}" ] |> String.concat "\n") + "\n")
        IO.File.WriteAllText(p "a.dl", "@csv e from \"e.csv\" header.\nreach(X, Y) :- e(X, Y).\nreach(X, Z) :- reach(X, Y), e(Y, Z).\nn(N) :- count(reach(_, _), N).\nhasIn(X) :- e(_, X).\nsrc(X) :- e(X, _), not hasIn(X).\n")
        IO.File.WriteAllText(p "b.dl", "@csv e from \"e.csv\" header.\ndeg(X, N) :- e(X, _), count(e(X, _), N).\nmx(M) :- max(deg(_, N), N, M).\n")
        IO.File.WriteAllText(p "q.q", "?- n(N).\n?- reach(1, X).\n?- src(X).\n?- deg(X, 1).\n?- mx(M).\n")
        let run (args: string list) =
            let code, out = Datalog.Cli.run (Array.ofList ("batch" :: args))
            let norm (s: string) = Text.RegularExpressions.Regex.Replace(s, @"\d+ мс", "N мс")
            code, norm out
        let progs eng1 eng2 =
            [ p "a.dl"; "--queries-file"; p "q.q" ] @ eng1 @ [ p "b.dl"; "--queries-file"; p "q.q" ] @ eng2
        let ci, oi = run ([ "--engine"; "interp" ] @ progs [] [])
        let cc, oc = run ([ "--engine"; "compiled" ] @ progs [] [])
        let cm, om = run (progs [ "--engine"; "compiled" ] [ "--engine"; "interp" ])
        Assert.Equal(0, ci)
        Assert.Equal(ci, cc)
        Assert.Equal(ci, cm)
        Assert.Equal(oi, oc)
        Assert.Equal(oi, om)
    finally IO.Directory.Delete(dir, true)

// ------------------------------------------------------------
// Компилятор плана
// ------------------------------------------------------------

let private ruleOf (text: string) : Rule =
    match Datalog.Parser.parseStatement text with
    | Ok (RuleStmt r) -> r
    | _ -> failwith "rule"

[<Fact>]
let ``Plan: ordinary rule compiles, disassembly shows index column and head`` () =
    let plan = Datalog.Plan.compileRule (ruleOf "p(X, Z) :- e(X, Y), e(Y, Z), X != Z, not f(Z), N = X + 1, count(e(X, _), C), C > 0.")
    Assert.NotNull plan
    let text = Datalog.Plan.disassemble plan
    Assert.Contains("POS e/2", text)
    Assert.Contains("index[0]=r1", text)   // второй e(Y, Z): Y связан первой целью
    Assert.Contains("NEQ", text)
    Assert.Contains("COUNT", text)
    Assert.Contains("EMIT p(", text)

[<Fact>]
let ``Plan: rules outside the subset are not compiled (interpreter fallback)`` () =
    // Eq двух свободных переменных (алиасинг) и небезопасная голова.
    Assert.Null(Datalog.Plan.compileRule (ruleOf "p(X) :- q(Z), X = Y, Y = Z."))
    Assert.Null(Datalog.Plan.compileRule (ruleOf "p(X, W) :- q(X)."))
    // Заведомо ложные цели (несвязанный операнд) — компилируются в FAIL, как у интерпретатора.
    let plan = Datalog.Plan.compileRule (ruleOf "p(X) :- q(X), X < W.")
    Assert.NotNull plan
    Assert.Contains("FAIL", Datalog.Plan.disassemble plan)

[<Fact>]
let ``Compiled and interpreter agree on rules with unsafe leftovers (unbound operands, aliasing Eq)`` () =
    // Программы мимо checks: проверяем движки напрямую на базе без safety.
    let rules =
        [ "p(X) :- q(X), X < W."; "r(X) :- q(X), not s(X, W)."; "t(X) :- q(X), W != X."
          "u(X) :- q(X), X = Y, Y = X."; "v(X, Y) :- q(X), q(Y), X = Y."; "w(X) :- q(X), M = X + W." ]
        |> List.map ruleOf
    let facts = [ 1; 2; 3 ] |> List.map (fun i -> { Predicate = "q"; Terms = [ Int (int64 i) ] }) |> Set.ofList
    let db = { Facts = facts; Rules = rules; Constraints = [] }
    match modelOf Engine.Interpreted db, modelOf Engine.Compiled db with
    | Ok (a, _), Ok (b, _) -> Assert.True((a = b))
    | Error x, Error y -> Assert.Equal(string x, string y)
    | _ -> failwith "движки разошлись по успеху/ошибке"

// ------------------------------------------------------------
// Регрессия: уже связанная переменная результата агрегата/арифметики — СВЕРКА, не перезапись
// ------------------------------------------------------------

let private factStrings (e: Engine) (db: Database) (pred: string) : string list =
    match modelOf e db with
    | Ok (m, _) -> m |> Seq.filter (fun a -> a.Predicate = pred) |> Seq.map string |> Seq.sort |> List.ofSeq
    | Error x -> failwith (string x)

[<Fact>]
let ``Bound result variable of aggregate or arithmetic is checked, not overwritten`` () =
    let prog = """
q(a, 1). q(a, 2). q(b, 1).
claim(a, 5). claim(b, 1).
ok(X, N) :- claim(X, N), count(q(X, _), N).
two(X, N) :- claim(X, N), N = 1 + 1.
sm(X, N) :- claim(X, N), sum(q(X, V), V, N).
mn(X, N) :- claim(X, N), min(q(X, V), V, N).
mx(X, N) :- claim(X, N), max(q(X, V), V, N).
av(X, N) :- claim(X, N), avg(q(X, V), V, N).
d(1.0). d(2.5).
w(1). w(3).
decEq(N) :- w(N), M = 0.5 + 0.5, N = M.
decCmp(N) :- w(N), M = N * 1.0, N = M.
decAgg(X, N) :- w(X), d(N), sum(d(V), V, N).
decInt(N) :- d(N), count(w(_), N).
"""
    let db = buildDb prog
    for e in [ Engine.Interpreted; Engine.Compiled ] do
        Assert.Equal<string list>([ "ok(b, 1)" ], factStrings e db "ok")
        Assert.Empty(factStrings e db "two")
        Assert.Equal<string list>([ "sm(b, 1)" ], factStrings e db "sm")
        Assert.Equal<string list>([ "mn(b, 1)" ], factStrings e db "mn")
        Assert.Equal<string list>([ "mx(b, 1)" ], factStrings e db "mx")
        Assert.Equal<string list>([ "av(b, 1)" ], factStrings e db "av")
        // Int против Dec: 1 = 0.5 + 0.5 (промоция) истинно; N * 1.0 = N истинно.
        Assert.Equal<string list>([ "decEq(1)" ], factStrings e db "decEq")
        Assert.Equal<string list>([ "decCmp(1)"; "decCmp(3)" ], factStrings e db "decCmp")
        // sum(d) = 3.5 не равно ни 1.0, ни 2.5; count(w) = 2 не равно Dec 2.5/1.0.
        Assert.Empty(factStrings e db "decAgg")
        Assert.Empty(factStrings e db "decInt")
    assertProgram "bound-result" prog
    // сумма Dec против связанного Dec
    assertProgram "bound-result-dec" "d(1.5). d(2.0). t(3.5). t(2). s(N) :- t(N), sum(d(V), V, N). c(N) :- t(N), count(d(_), N)."
    let ds = buildDb "d(1.5). d(2.0). t(3.5). t(2). s(N) :- t(N), sum(d(V), V, N). c(N) :- t(N), count(d(_), N)."
    for e in [ Engine.Interpreted; Engine.Compiled ] do
        Assert.Equal<string list>([ "s(3.5)" ], factStrings e ds "s")
        Assert.Equal<string list>([ "c(2)" ], factStrings e ds "c")
