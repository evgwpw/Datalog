module Datalog.Unification

// ============================================================
// Unification.fs
// ============================================================
// Унификация — ключевая операция логического программирования.
//
// Унификация отвечает на вопрос: можно ли два терма (или атома)
// сделать одинаковыми, подставив вместо переменных какие-то термы?
// Если можно, результат — подстановка (substitution).
//
// Реализован классический алгоритм Робинсона с occurs-check
// (для плоских термов Datalog occurs-check вырождается в проверку
// равенства имён переменных, но оставлен для единообразия).
// ============================================================

open System
open Datalog.Ast

/// Подстановка: отображение имён переменных в термы.
/// Пример: [X -> a; Y -> Z] означает «вместо X подставь a, вместо Y — Z».
type Subst = Map<Name, Term>

/// Применить подстановку к терму с догонкой цепочек связей.
/// Например, при [X -> Y; Y -> a] терм Var X должен дать Const a,
/// поэтому применяем подстановку рекурсивно к результату.
let rec apply (subst: Subst) (term: Term) : Term =
    match term with
    | Const _ | Int _ | Dec _ | Str _ -> term
    | Var v ->
        match Map.tryFind v subst with
        | Some t -> apply subst t   // Догоняем цепочку: X -> Y -> a.
        | None -> term

/// Применить подстановку ко всем аргументам атома.
let applyToAtom (subst: Subst) (atom: Atom) : Atom =
    { atom with Terms = atom.Terms |> List.map (apply subst) }

/// Термы структурно равны с учётом подстановки?
/// Используется для литералов Eq/Neq — их вычисляет сам движок,
/// а не унификация (в отличие от Pos/Neg).
let resolve (subst: Subst) (term: Term) : Term = apply subst term

/// Проверка вхождения переменной в терм (occurs check).
/// В плоском Datalog переменная может встретиться только в Var,
/// поэтому проверка простая: сравниваем имена.
let occurs (var: Name) (term: Term) : bool =
    match term with
    | Var v -> v = var
    | Const _ | Int _ | Dec _ | Str _ -> false

/// Унифицировать два терма относительно текущей подстановки.
/// Возвращает Some (новая подстановка) или None при неудаче.
let rec unifyTerms (s: Term) (t: Term) (subst: Subst) : Subst option =
    // Сначала применяем уже известную подстановку к обоим термам.
    let s' = apply subst s
    let t' = apply subst t
    match s', t' with
    // Две одинаковые константы любого вида — уже унифицированы.
    | Const a, Const b when a = b -> Some subst
    | Int a, Int b when a = b -> Some subst
    | Dec a, Dec b when a = b -> Some subst
    | Str a, Str b when a = b -> Some subst
    // Разные константы — унифицировать нельзя.
    | Const _, Const _
    | Int _, Int _
    | Dec _, Dec _
    | Str _, Str _
    | Const _, Int _ | Int _, Const _
    | Const _, Dec _ | Dec _, Const _
    | Const _, Str _ | Str _, Const _
    | Int _, Dec _ | Dec _, Int _
    | Int _, Str _ | Str _, Int _
    | Dec _, Str _ | Str _, Dec _ -> None
    // Одна и та же переменная с обеих сторон — тривиально унифицированы.
    | Var v, Var w when v = w -> Some subst
    // Хотя бы один терм — переменная: связываем её с другим термом.
    | Var v, term | term, Var v ->
        if occurs v term then None
        else Some (Map.add v term subst)

/// Унифицировать два атома относительно подстановки.
/// Требуется совпадение имени предиката и арности.
let unifyAtoms (a1: Atom) (a2: Atom) (subst: Subst) : Subst option =
    if a1.Predicate <> a2.Predicate then None
    elif a1.Terms.Length <> a2.Terms.Length then None
    else
        // Попарно унифицируем аргументы, накапливая подстановку.
        (Some subst, List.zip a1.Terms a2.Terms)
        ||> List.fold (fun acc (s, t) ->
            Option.bind (unifyTerms s t) acc)