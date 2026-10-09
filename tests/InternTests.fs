module Datalog.InternTests

// ============================================================
// InternTests.fs
// ============================================================
// Интернирование термов (Store.fs, Exec.fs, Evaluator.fs): таблица символов, различение
// видов термов (Const/Str/Int/Dec), откат на Atom-путь (NoIntern), общие слои EDB batch
// с общей таблицей символов. Инвариант: скомпилированный движок (по id) == интерпретатор
// (по Atom) == наивный — модель, статистика, хеш, ответы.
// ============================================================

open System
open Xunit
open Datalog.Ast
open Datalog.Store
open Datalog.Evaluator

let private limits = { MaxFacts = 300000; MaxIterations = 10000; TimeoutMs = 120000 }

let private buildDb (prog: string) : Database =
    match Datalog.Cli.buildDatabase prog with
    | Ok db -> db
    | Error (k, m) -> failwith $"{k}: {m}"

let private withEngine (e: Engine) (f: unit -> 'a) : 'a = EngineSwitches.With(Some e, f)

let private parseQuery (text: string) : Query =
    match Datalog.Cli.parseQueryText text with
    | Ok q -> q
    | Error e -> failwith e

/// interp == compiled == naive: модель, страты, итерации, число фактов, хеш.
let private assertSameModel (name: string) (db: Database) : Set<Atom> =
    let run e = withEngine e (fun () -> materializeWithStats db limits)
    match run Engine.Interpreted, run Engine.Compiled, materializeNaiveForTests db limits with
    | Ok (mi, si), Ok (mc, sc), Ok naive ->
        Assert.True((mi = mc), $"{name}: модели interp и compiled различаются")
        Assert.True((mi = naive), $"{name}: interp != naive")
        Assert.Equal(si.Strata, sc.Strata)
        Assert.Equal(si.Iterations, sc.Iterations)
        Assert.Equal(si.TotalFacts, sc.TotalFacts)
        Assert.Equal(si.DerivedFacts, sc.DerivedFacts)
        Assert.Equal(si.FactsHash, sc.FactsHash)
        Assert.Equal(factsHash mi, sc.FactsHash)
        // Печать фактов одинакова (первый встреченный вариант десятичных и т.п.).
        Assert.Equal<string list>(mi |> Seq.map string |> List.ofSeq, mc |> Seq.map string |> List.ofSeq)
        mi
    | _ -> failwith $"{name}: вычисление не удалось"

let private assertSameAnswers (name: string) (db: Database) (queries: string list) =
    let facts = assertSameModel name db
    for qt in queries do
        let q = parseQuery qt
        let a = withEngine Engine.Interpreted (fun () -> answerOnFacts facts q |> List.map string)
        let b = withEngine Engine.Compiled (fun () -> answerOnFacts facts q |> List.map string)
        Assert.True((a = b), $"{name}: ответы на {qt} различаются:\n{a}\n{b}")

let private atom (p: string) (ts: Term list) : Atom = { Predicate = p; Terms = ts }

// ------------------------------------------------------------
// Таблица символов
// ------------------------------------------------------------

[<Fact>]
let ``TermTable: same term gives same id, kinds and values stay distinct`` () =
    let t = TermTable()
    let a = t.Intern(Const "a")
    let s = t.Intern(Str "a")
    let i = t.Intern(Int 1L)
    let d = t.Intern(Dec 1.0m)
    let all = [ a; s; i; d ]
    Assert.Equal(4, (List.distinct all).Length)                  // Const "a" != Str "a", Int 1 != Dec 1.0
    Assert.Equal(a, t.Intern(Const "a"))
    Assert.Equal(s, t.Intern(Str "a"))
    Assert.Equal(i, t.Intern(Int 1L))
    Assert.Equal(d, t.Intern(Dec 1.0m))
    Assert.Equal(4, t.Count)
    // id -> терм и вид.
    Assert.Equal(Const "a", t.Term a)
    Assert.Equal(Str "a", t.Term s)
    Assert.Equal(Int 1L, t.Term i)
    Assert.Equal(Dec 1.0m, t.Term d)
    Assert.Equal<int list>([ 0; 3; 1; 2 ], [ t.Kind a; t.Kind s; t.Kind i; t.Kind d ])
    // Текст как у Term.ToString (кавычки строки, масштаб десятичного).
    Assert.Equal<string list>([ "a"; "\"a\""; "1"; "1.0" ], [ t.Text a; t.Text s; t.Text i; t.Text d ])
    // TryFind не регистрирует.
    Assert.Equal(-1, t.TryFind(Int 2L))
    Assert.Equal(-1, t.TryFind(Const "zzz"))
    Assert.Equal(4, t.Count)
    Assert.Equal(i, t.TryFind(Int 1L))
    // Разные числа и пустая строка.
    Assert.NotEqual(t.Intern(Int 2L), t.Intern(Int -2L))
    Assert.NotEqual(t.Intern(Str ""), t.Intern(Const "x"))

[<Fact>]
let ``TermTable: variables and equal decimals of different scale are rejected (fallback to Atom path)`` () =
    let t = TermTable()
    t.Intern(Dec 1.0m) |> ignore
    Assert.Equal(t.Intern(Dec 1.0m), t.Intern(Dec 1.0m))
    Assert.Throws<NoIntern>(fun () -> t.Intern(Dec 1.00m) |> ignore) |> ignore
    Assert.Throws<NoIntern>(fun () -> t.Intern(Var "X") |> ignore) |> ignore
    // Другое значение — можно.
    Assert.True(t.Intern(Dec 1.5m) >= 0)

// ------------------------------------------------------------
// Различение видов термов в моделях
// ------------------------------------------------------------

[<Fact>]
let ``Interned: Const vs Str vs Int vs Dec are distinct facts, Eq and comparisons promote numbers by value`` () =
    let prog = """
p(a). p("a"). p(1). p(1.0). p(2). p(2.5). p(b).
q(X) :- p(X).
n(N) :- count(q(_), N).
isint(X) :- p(X), X = 1.
isdec(X) :- p(X), X = 1.0.
lt(X) :- p(X), X < 2.
ge(X) :- p(X), X >= 2.
ne(X) :- p(X), X != 1.
str(X) :- p(X), X = "a".
cst(X) :- p(X), X = a.
r(1). r(1.0). r(2).
rs(S) :- sum(r(Y), Y, S).
rm(M) :- max(r(Y), Y, M).
sh(X) :- r(X), p(X).
plus(Z) :- r(X), Z = X + 1.
"""
    let db = buildDb prog
    let m = assertSameModel "kinds" db
    Assert.Contains(atom "n" [ Int 7L ], m)                      // семь различных значений p
    for t in [ Const "a"; Str "a"; Int 1L; Dec 1.0m; Int 2L; Dec 2.5m; Const "b" ] do
        Assert.Contains(atom "q" [ t ], m)
    // Eq с промоцией по ЗНАЧЕНИЮ: = 1 и = 1.0 берут и Int 1, и Dec 1.0.
    Assert.Equal(2, m |> Set.filter (fun a -> a.Predicate = "isint") |> Set.count)
    Assert.Equal(2, m |> Set.filter (fun a -> a.Predicate = "isdec") |> Set.count)
    // Строка и константа с одним текстом не равны друг другу.
    Assert.Contains(atom "str" [ Str "a" ], m)
    Assert.DoesNotContain(atom "str" [ Const "a" ], m)
    Assert.Contains(atom "cst" [ Const "a" ], m)
    Assert.DoesNotContain(atom "cst" [ Str "a" ], m)
    // Сопоставление фактов строгое по виду: общих у p и r — Int 1, Dec 1.0, Int 2 (не Dec 2.0).
    Assert.Equal(3, m |> Set.filter (fun a -> a.Predicate = "sh") |> Set.count)
    assertSameAnswers "kinds" db [ "?- p(X)."; "?- p(1)."; "?- p(1.0)."; "?- p(\"a\")."; "?- p(a)."; "?- q(X), X > 1."; "?- r(X), not p(X)." ]

[<Fact>]
let ``Interned: arithmetic and aggregates create new terms (Int and Dec results)`` () =
    let prog = """
v(1). v(2). v(3). v(10).
w(0.5). w(1.5).
sq(Z) :- v(X), Z = X * X.
sm(S) :- sum(v(X), X, S).
av(A) :- avg(v(X), X, A).
dsum(S) :- sum(w(X), X, S).
mix(Z) :- v(X), w(Y), Z = X + Y.
big(Z) :- v(X), Z = X * 4000000000000000000.
md(Z) :- v(X), Z = X mod 3.
"""
    let db = buildDb prog
    let m = assertSameModel "arith" db
    Assert.Contains(atom "sq" [ Int 100L ], m)
    Assert.Contains(atom "dsum" [ Dec 2.0m ], m)
    Assert.Contains(atom "mix" [ Dec 11.5m ], m)
    assertSameAnswers "arith" db [ "?- sq(X)."; "?- mix(X)."; "?- md(X)." ]

// ------------------------------------------------------------
// Откат на Atom-путь (NoIntern)
// ------------------------------------------------------------

[<Fact>]
let ``Interned: equal decimals of different scale fall back to the Atom path with identical result`` () =
    // 1.0 и 1.00 — один факт для Set<Atom>, но печатаются по-разному: вывод не должен измениться.
    let db = buildDb "p(1.0).\np(1.00).\nq(X) :- p(X).\nr(Z) :- p(X), Z = X + 1.\ns(2.50).\nt(X) :- s(X), X > 1.\n"
    assertSameModel "dec-scale" db |> ignore
    assertSameAnswers "dec-scale" db [ "?- q(X)."; "?- r(X)."; "?- t(X)." ]
    // Результат арифметики того же значения другого масштаба: 0.5 + 0.5 = 1.0 против факта 1.00.
    let db2 = buildDb "a(0.5).\nb(1.00).\nc(Z) :- a(X), Z = X + X.\nd(Z) :- c(Z), b(Z).\n"
    assertSameModel "dec-scale-arith" db2 |> ignore

[<Fact>]
let ``Interned: facts with variables use the Atom path`` () =
    // Факт с переменной: вне допущений интернирования.
    let db =
        { Database.Empty with
            Facts = Set.ofList [ atom "p" [ Var "X" ]; atom "p" [ Const "a" ] ]
            Rules = (match Datalog.Parser.parseProgram "q(Y) :- p(Y)." with
                     | Ok [ RuleStmt r ] -> [ r ]
                     | _ -> failwith "rule") }
    let i = withEngine Engine.Interpreted (fun () -> materializeWithStats db limits)
    let c = withEngine Engine.Compiled (fun () -> materializeWithStats db limits)
    match i, c with
    | Ok (mi, si), Ok (mc, sc) ->
        Assert.True((mi = mc))
        Assert.Equal(si.FactsHash, sc.FactsHash)
    | _ -> failwith "ожидалась модель"

[<Fact>]
let ``Interned: limits are the same (MaxFacts, MaxIterations)`` () =
    let prog = "e(1,2). e(2,3). e(3,4). e(4,5). e(5,6).\np(X,Y) :- e(X,Y).\np(X,Z) :- p(X,Y), e(Y,Z).\n"
    let db = buildDb prog
    for maxFacts in [ 5; 10; 15; 16; 17; 100 ] do
        let l = { limits with MaxFacts = maxFacts }
        let a = withEngine Engine.Interpreted (fun () -> materializeWithStats db l |> Result.map snd |> Result.map (fun s -> s.TotalFacts, s.Iterations))
        let b = withEngine Engine.Compiled (fun () -> materializeWithStats db l |> Result.map snd |> Result.map (fun s -> s.TotalFacts, s.Iterations))
        match a, b with
        | Ok x, Ok y -> Assert.Equal(x, y)
        | Error x, Error y -> Assert.Equal(string x, string y)
        | _ -> failwith $"MaxFacts {maxFacts}: движки разошлись"
    for maxIt in [ 1; 2; 3; 100 ] do
        let l = { limits with MaxIterations = maxIt }
        let a = withEngine Engine.Interpreted (fun () -> materializeWithStats db l |> Result.map (fun (f, _) -> f.Count))
        let b = withEngine Engine.Compiled (fun () -> materializeWithStats db l |> Result.map (fun (f, _) -> f.Count))
        match a, b with
        | Ok x, Ok y -> Assert.Equal(x, y)
        | Error x, Error y -> Assert.Equal(string x, string y)
        | _ -> failwith $"MaxIterations {maxIt}: движки разошлись"

// ------------------------------------------------------------
// Общие слои EDB batch с общей таблицей символов
// ------------------------------------------------------------

let private edbE : Atom list =
    [ for i in 0 .. 119 -> atom "e" [ Int (int64 i); Int (int64 ((i * 7 + 1) % 120)) ] ]
let private edbW : Atom list =
    [ for i in 0 .. 39 -> atom "w" [ Int (int64 i); Str $"узел {i}" ] ]
let private edbS : Atom list =
    [ for i in 0 .. 49 -> atom "s" [ Const $"k{i % 7}"; Str $"k{i % 7}"; Dec (decimal i / 4m) ] ]

let private programA = """
e(0, 1).
e(500, 501).
e(Y, X) :- e(X, Y), X > 100.
reach(X, Y) :- e(X, Y).
reach(X, Z) :- reach(X, Y), e(Y, Z).
leaf(X) :- e(X, Y), not e(Y, X).
deg(X, N) :- w(X, _), count(e(X, _), N).
tot(S) :- w(K, _), K = 3, sum(e(K, Y), Y, S).
sc(C, S) :- s(C, _, _), s(_, S, _), C != S.
big(X) :- s(_, _, X), X > 10.
"""
let private programB = """
ok(X) :- w(X, _), not reach(X, X).
cnt(N) :- count(reach(_, _), N).
ne(N) :- count(e(_, _), N).
w(100, "новый").
w(0, "узел 0").
flag.
"""
let private queries =
    [ "?- reach(X, 5)."; "?- deg(X, N)."; "?- ok(X)."; "?- e(5, Y)."; "?- cnt(N)."; "?- ne(N)."
      "?- leaf(X)."; "?- tot(S)."; "?- big(X)."; "?- sc(C, S)."; "?- s(k1, S, D)."; "?- w(100, Y)."; "?- flag." ]

let private parseDb (program: string) : Database = buildDb program

let private both (layers: EdbLayer list) (program: string) =
    let own = parseDb program
    let baseFacts = Set.ofList (edbE @ edbW @ edbS)
    let full = { own with Facts = Set.union baseFacts own.Facts }
    let edb = BaseEdb layers
    let plain = withEngine Engine.Interpreted (fun () -> materializeWithStats full limits)
    let shared = materializeShared edb own.Facts full limits
    // Без полного db.Facts: только собственные факты + ленивый полный набор.
    let ownOnly = materializeSharedOwn edb own.Facts own (lazy full.Facts) limits
    plain, shared, ownOnly, own

let private checkBoth (table: TermTable option) (layers: EdbLayer list) (program: string) =
    let plain, shared, ownOnly, _ = both layers program
    match plain, shared, ownOnly with
    | Ok (f1, s1), Ok (f2, s2, p2), Ok (s3, p3) ->
        Assert.Equal<Set<Atom>>(f1, f2)
        Assert.Equal<Set<Atom>>(f1, p3.Facts)
        for s in [ s2; s3 ] do
            Assert.Equal(s1.TotalFacts, s.TotalFacts)
            Assert.Equal(s1.DerivedFacts, s.DerivedFacts)
            Assert.Equal(s1.Iterations, s.Iterations)
            Assert.Equal(s1.Strata, s.Strata)
            Assert.Equal(s1.FactsHash, s.FactsHash)
        Assert.Equal(factsHash f1, s3.FactsHash)
        for qt in queries do
            let q = parseQuery qt
            let expected = withEngine Engine.Interpreted (fun () -> answerOnFacts f1 q |> List.map string)
            Assert.Equal<string list>(expected, answerOnPrepared p2 q |> List.map string)
            Assert.Equal<string list>(expected, answerOnPrepared p3 q |> List.map string)
        f1
    | _ -> failwith "ожидалась модель всеми путями"

[<Fact>]
let ``EDB layers with a shared symbol table: interned path equals plain (lifted predicate, own facts, hash, answers)`` () =
    let table = TermTable()
    let mk () = [ EdbLayer("e", edbE, table); EdbLayer("w", edbW, table); EdbLayer("s", edbS, table) ]
    let layers = mk ()
    let m = checkBoth (Some table) layers programA
    Assert.Contains(atom "e" [ Int 501L; Int 500L ], m)       // вывод в базовый предикат (подъём слоя)
    Assert.True(table.Count > 0, "слои интернированы в общую таблицу")
    // Следующая программа над теми же слоями: выведенное A не просачивается.
    let mb = checkBoth (Some table) layers programB
    Assert.False(mb |> Set.exists (fun a -> a.Predicate = "reach" || a.Predicate = "deg"))
    Assert.Contains(atom "ne" [ Int 120L ], mb)
    Assert.Contains(atom "w" [ Int 100L; Str "новый" ], mb)   // собственный факт поверх слоя
    // Повтор A после B — тот же результат; слои не изменились.
    let ma2 = checkBoth (Some table) layers programA
    Assert.Equal<Set<Atom>>(m, ma2)
    Assert.Equal(120 + 40 + 50, BaseEdb(layers).Count)
    // Другой набор слоёв (подмножество), те же таблица и слои.
    let sub = [ layers.[1] ]
    let own = parseDb "x(N) :- count(w(_, _), N).\n"
    match materializeSharedOwn (BaseEdb sub) own.Facts own (lazy (Set.union (Set.ofList edbW) own.Facts)) limits with
    | Ok (s, p) ->
        Assert.Equal(41, s.TotalFacts)
        Assert.Contains(atom "x" [ Int 40L ], p.Facts)
    | Error e -> failwith (string e)

[<Fact>]
let ``EDB layers with separate symbol tables fall back to the Atom path with identical result`` () =
    // Слои без общей таблицы (конструктор по умолчанию — у каждого своя): id несравнимы.
    let layers = [ EdbLayer("e", edbE); EdbLayer("w", edbW); EdbLayer("s", edbS) ]
    checkBoth None layers programA |> ignore
    checkBoth None layers programB |> ignore

[<Fact>]
let ``EDB layers: equal decimals of different scale in a layer fall back with identical hash`` () =
    let table = TermTable()
    let layerAtoms = [ atom "d" [ Int 1L; Dec 1.0m ]; atom "d" [ Int 2L; Dec 1.00m ]; atom "d" [ Int 3L; Dec 7.5m ] ]
    let layers = [ EdbLayer("d", layerAtoms, table) ]
    let own = parseDb "q(X) :- d(_, X).\nr(N) :- count(d(_, _), N).\n"
    let full = { own with Facts = Set.union (Set.ofList layerAtoms) own.Facts }
    let plain = withEngine Engine.Interpreted (fun () -> materializeWithStats full limits)
    match plain, materializeShared (BaseEdb layers) own.Facts full limits with
    | Ok (f1, s1), Ok (f2, s2, _) ->
        Assert.Equal<Set<Atom>>(f1, f2)
        Assert.Equal(s1.FactsHash, s2.FactsHash)
        Assert.Equal(s1.TotalFacts, s2.TotalFacts)
    | _ -> failwith "ожидалась модель"

[<Fact>]
let ``PreparedFacts from a model: queries with constants unknown to the table and negation`` () =
    let db = buildDb "e(1,2). e(2,3). e(3,4).\np(X,Y) :- e(X,Y).\nlone(X) :- e(X,Y), not e(Y,X).\n"
    match materializePreparedLazy db limits with
    | Ok (_, prepared) ->
        let ans qt = answerOnPrepared prepared (parseQuery qt) |> List.map string
        match withEngine Engine.Interpreted (fun () -> materializeWithStats db limits) with
        | Ok (f, _) ->
            for qt in [ "?- p(99, X)."; "?- p(X, \"zzz\")."; "?- p(1.5, X)."; "?- lone(X)."; "?- p(1, Y)."; "?- p(X, Y), not e(Y, X)." ] do
                let expected = withEngine Engine.Interpreted (fun () -> answerOnFacts f (parseQuery qt) |> List.map string)
                Assert.Equal<string list>(expected, ans qt)
            Assert.Equal<string list>([], ans "?- p(99, X).")               // констант нет в таблице
            Assert.Equal<string list>([], ans "?- p(X, \"zzz\").")
            Assert.Equal(3, (ans "?- lone(X).").Length)
            // Ленивая модель = модель обычного вычисления.
            Assert.Equal<Set<Atom>>(f, prepared.Facts)
        | Error e -> failwith (string e)
    | Error e -> failwith (string e)
