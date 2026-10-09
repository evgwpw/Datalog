module Datalog.Ast

// ============================================================
// Ast.fs
// ============================================================
// Абстрактное синтаксическое дерево (AST) языка Datalog.
// Здесь описаны все структуры данных, которые представляют
// программу внутри интерпретатора после разбора.
//
// Поддерживаемые конструкции языка:
//   edge(a, b).                                % факт
//   path(X, Y) :- edge(X, Y).                  % правило
//   path(X, Z) :- path(X, Y), edge(Y, Z).      % рекурсия
//   unreachable(X, Y) :- node(X), node(Y),     % отрицание
//                        not reach(X, Y), X != Y.
//   ?- path(a, Z), edge(Z, d).                 % запрос (конъюнкция)
// ============================================================

/// Имя — просто строка (предикаты, константы, переменные).
type Name = string

/// Префикс, который парсер даёт анонимным переменным `_`.
/// Каждое вхождение `_` получает уникальное имя `_G1`, `_G2`, ...
/// Благодаря префиксу мы можем отличать анонимы от обычных переменных
/// (например, чтобы не показывать их в привязках ответа).
[<Literal>]
let AnonVarPrefix = "_G"

/// Терм — аргумент предиката.
type Term =
    /// Переменная: начинается с заглавной буквы или подчёркивания.
    /// Анонимная переменная `_` после парсинга превращается в Var "_G<n>".
    | Var of Name
    /// Константа-идентификатор: начинается со строчной буквы (a, foo).
    | Const of Name
    /// Целочисленная константа: 42, -7.
    | Int of int64
    /// Строковая константа: "текст" (с экранированием \" и \\).
    | Str of string
    /// Десятичная константа: 19.99, -0.5 (точная база-10 без округления).
    | Dec of decimal

    /// Красивый вывод терма.
    override this.ToString() =
        match this with
        | Var n -> n
        | Const n -> n
        | Int i -> string i
        | Str s -> $"\"{s}\""
        | Dec d -> d.ToString(System.Globalization.CultureInfo.InvariantCulture)

/// Атом — вызов предиката с аргументами: edge(a, b), path(X, Y).
type Atom =
    { Predicate: Name
      Terms: Term list }

    override this.ToString() =
        if this.Terms.IsEmpty then this.Predicate
        else
            let args = this.Terms |> Seq.map string |> String.concat ", "
            $"{this.Predicate}({args})"

/// Арифметическая операция литерала Arith.
type ArithOp =
    | Add   // +
    | Sub   // -
    | Mul   // *
    | Mod   // mod (остаток от деления; делитель 0 → литерал ложен)

    override this.ToString() =
        match this with
        | Add -> "+"
        | Sub -> "-"
        | Mul -> "*"
        | Mod -> "mod"

/// Литерал — элемент тела правила или запроса.
/// Тело — это конъюнкция литералов, разделённых запятыми.
type Lit =
    /// Положительный атом: edge(X, Y).
    | Pos of Atom
    /// Отрицание атома: not reach(X, Y).
    /// Стратифицированное отрицание — проверяется семантически.
    | Neg of Atom
    /// Сравнение термов на равенство: X = a.
    | Eq of Term * Term
    /// Сравнение термов на неравенство: X != Y.
    | Neq of Term * Term
    /// Сравнение чисел: меньше: N < 10.
    | Lt of Term * Term
    /// Сравнение чисел: больше: N > 10.
    | Gt of Term * Term
    /// Сравнение чисел: меньше или равно: N <= 10.
    | Le of Term * Term
    /// Сравнение чисел: больше или равно: N >= 10.
    | Ge of Term * Term
    /// Агрегат COUNT: count(Pattern, Result) — число фактов, унифицируемых
    /// с Pattern при уже связанных переменных (они играют роль группировки).
    /// Свободные переменные Pattern — локальны для агрегата (scoped).
    /// Пустая группа даёт 0.
    | Count of Atom * Term
    /// Агрегат SUM: sum(Pattern, Col, Result) — сумма int64-значений
    /// переменной Col по фактам, унифицируемым с Pattern.
    /// Если хоть одно значение не число — литерал ложен.
    | Sum of Atom * Term * Term
    /// Агрегат MIN: min(Pattern, Col, Result) — минимум int64-значений
    /// переменной Col по фактам, унифицируемым с Pattern.
    /// Пустая группа или не-числовое значение — литерал ложен
    /// (у минимума нет нейтрального элемента, как 0 у суммы).
    | Min of Atom * Term * Term
    /// Агрегат MAX: max(Pattern, Col, Result) — максимум int64-значений
    /// переменной Col по фактам, унифицируемым с Pattern.
    /// Пустая группа или не-числовое значение — литерал ложен.
    | Max of Atom * Term * Term
    /// Агрегат AVG: avg(Pattern, Col, Result) — среднее int64-значений
    /// переменной Col по фактам, унифицируемым с Pattern.
    /// Модель целочисленная: среднее считается только НАЦЕЛО
    /// (sum mod count = 0), иначе литерал ложен — без тихого округления.
    /// Пустая группа или не-числовое значение — литерал ложен.
    | Avg of Atom * Term * Term
    /// Арифметика в теле: Result = Left op Right.
    /// Assignment-семантика: оба операнда обязаны быть связаны ДО литерала
    /// (safety — Checks.fs); литерал вычисляет значение и связывает Result
    /// (или сверяет, если Result — целое число). mod 0 и переполнение
    /// int64 → литерал ложен (fail-closed).
    | Arith of Term * ArithOp * Term * Term

    override this.ToString() =
        match this with
        | Pos a -> string a
        | Neg a -> $"not {a}"
        | Eq (t1, t2) -> $"{t1} = {t2}"
        | Neq (t1, t2) -> $"{t1} != {t2}"
        | Lt (t1, t2) -> $"{t1} < {t2}"
        | Gt (t1, t2) -> $"{t1} > {t2}"
        | Le (t1, t2) -> $"{t1} <= {t2}"
        | Ge (t1, t2) -> $"{t1} >= {t2}"
        | Count (a, t) -> $"count({a}, {t})"
        | Sum (a, c, t) -> $"sum({a}, {c}, {t})"
        | Min (a, c, t) -> $"min({a}, {c}, {t})"
        | Max (a, c, t) -> $"max({a}, {c}, {t})"
        | Avg (a, c, t) -> $"avg({a}, {c}, {t})"
        | Arith (res, op, l, r) -> $"{res} = {l} {op} {r}"

/// Исходный код правила: файл и координаты.
type RuleSource =
    { File: string      // имя/путь к файлу (пусто = неизвестен)
      Line: int         // номер начальной строки правила (1-based)
      LineEnd: int }    // номер конечной строки после '.' (1-based)

/// Правило Datalog: голова :- тело.
/// Если все литералы тела истинны, то истинна и голова.
/// ВНИМАНИЕ: точка в конце НЕ добавляется при выводе.
type Rule =
    { Head: Atom
      Body: Lit list
      Source: RuleSource option }  // опциональные координаты источника

    override this.ToString() =
        let body = this.Body |> Seq.map string |> String.concat ", "
        $"{this.Head} :- {body}"

/// Запрос — конъюнкция целей, которые нужно решить.
/// В простейшем случае — один положительный атом.
type Query = { Goals: Lit list }

/// Верхнеуровневое предложение программы.
type Statement =
    | Fact of Atom                      // Факт: edge(a, b).
    | RuleStmt of Rule                  // Правило: path(X, Y) :- edge(X, Y).
    | QueryStmt of Query                // Запрос: ?- path(a, Z).
    | Constraint of Lit list * int      // Integrity constraint: :- body. (limit=0) или constraint atom <= N.
                                        // Тело и порог: число решений тела ≤ порог (нарушение при count > limit).
    /// Директива импорта фактов из CSV (roadmap P3, C1):
    ///   @csv edge from "edges.csv" header.
    /// Path — путь к файлу (относительный резолвится от каталога .dl-файла),
    /// HasHeader — пропустить первую строку-заголовок.
    | CsvImport of Name * string * bool
    | Empty                             // Пустая конструкция (не используется после рефакторинга).

/// База данных интерпретатора.
/// Множество фактов автоматически исключает дубликаты.
type Database =
    { Facts: Set<Atom>
      Rules: Rule list
      /// Integrity constraints: (тело, порог).
      /// Нарушение = число решений тела > порог.
      /// Порог 0 = старое поведение (нарушение при любом решении).
      Constraints: (Lit list * int) list }

    /// Пустая база данных.
    static member Empty = { Facts = Set.empty; Rules = []; Constraints = [] }

