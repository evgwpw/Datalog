module Datalog.Parser

// ============================================================
// Parser.fs
// ============================================================
// Разбор текста программы на Datalog в список Statement (см. Ast.fs).
//
// Внешние библиотеки парсеров (FParsec) недоступны, поэтому парсер
// написан вручную. Это ПОЗИЦИОННЫЙ парсер: он читает вход по
// строкам/столбцам и при ошибке сообщает точное место (строка, столбец)
// и что именно ожидалось — это критично для LLM, который должен уметь
// исправлять сгенерированные программы.
//
// Поддерживаемый синтаксис:
//   edge(a, b).                        факт
//   path(X, Y) :- edge(X, Y).          правило
//   p(X) :- q(X), not r(X), X != c.    литералы: атом, not, =, !=
//   ?- path(a, Z), edge(Z, d).         запрос (конъюнкция целей)
//   age(bob, 42).  name(bob, "Bob").   числа и строки
//   p(X) :- q(X, _).                   анонимная переменная _
//   deg(X, N) :- edge(X, _),           агрегаты count/sum
//       count(edge(X, _), N).
//   total(S) :- sum(item(_, P), P, S).
//   % комментарий до конца строки      в любом месте
// ============================================================

open System
open System.Globalization
open Datalog.Ast

/// Ошибка разбора с точной позицией во входном тексте.
/// Message — человекочитаемое описание на русском языке.
type ParseError =
    { Line: int      // номер строки, 1-based
      Column: int    // номер столбца, 1-based
      Message: string }
    override this.ToString() = $"строка {this.Line}, столбец {this.Column}: {this.Message}"

/// Состояние парсера: весь текст + текущая позиция + счётчик анонимов.
/// Неизменяемое (immutable): каждое продвижение создаёт новое состояние,
/// поэтому откат (backtracking) — это просто возврат к старому состоянию.
type PState =
    { Text: string
      Pos: int    // абсолютный индекс текущего символа в Text
      Line: int   // текущая строка (1-based)
      Col: int    // текущий столбец (1-based)
      Anon: int } // счётчик анонимных переменных _G1, _G2, ...

/// Начальное состояние для входной строки (с удалением BOM).
/// ВАЖНО: сравнение строго порядковое (по символу), а не StartsWith —
/// U+FEFF является «игнорируемым» символом в culture-чувствительных
/// сравнениях, из-за чего StartsWith("\uFEFF") вернул бы true для
/// ЛЮБОЙ строки и первый символ входа молча съедался.
let private startState (input: string) =
    let text = if input.Length > 0 && input.[0] = '\uFEFF' then input.Substring(1) else input
    { Text = text; Pos = 0; Line = 1; Col = 1; Anon = 0 }

/// Продвинуть позицию на один символ (с учётом переносов строк).
let private advance (st: PState) : PState =
    if st.Pos >= st.Text.Length then st
    else
        let c = st.Text.[st.Pos]
        if c = '\n' then { st with Pos = st.Pos + 1; Line = st.Line + 1; Col = 1 }
        else { st with Pos = st.Pos + 1; Col = st.Col + 1 }

/// Посмотреть текущий символ (без продвижения).
let private peek (st: PState) : char option =
    if st.Pos < st.Text.Length then Some st.Text.[st.Pos] else None

/// Проверить, начинается ли с текущей позиции заданная строка.
let private peekStr (s: string) (st: PState) : bool =
    st.Pos + s.Length <= st.Text.Length &&
    st.Text.Substring(st.Pos, s.Length) = s

/// Пропустить пробельные символы и комментарии `% ...` до конца строки.
/// Комментарии разрешены везде, где допустимы пробелы.
let private skipWs (st: PState) : PState =
    let mutable st = st
    let mutable go = true
    while go do
        match peek st with
        | Some c when Char.IsWhiteSpace c -> st <- advance st
        | Some '%' ->
            // Комментарий: съедаем всё до конца строки (сам \n не трогаем).
            let mutable s2 = st
            let mutable eat = true
            while eat do
                match peek s2 with
                | Some '\n' | None -> eat <- false
                | _ -> s2 <- advance s2
            st <- s2
        | _ -> go <- false
    st

/// Результат парсера: (значение, новое состояние) либо ошибка с позицией.
type PResult<'a> = Result<'a * PState, ParseError>

/// Парсер — функция из состояния в результат.
type Parser<'a> = PState -> PResult<'a>

/// Построить ошибку в текущей позиции состояния st.
let private perr (st: PState) (msg: string) : PResult<'a> =
    Error { Line = st.Line; Column = st.Col; Message = msg }

/// Описание текущего символа для сообщений вида «найдено X».
let private shown (st: PState) : string =
    match peek st with Some c -> $"'{c}'" | None -> "конец ввода"

/// Съесть точную лексему (например "?-", ":-", "not").
let private tokenStr (s: string) : Parser<unit> = fun st ->
    if peekStr s st then
        let mutable st' = st
        for _ in 1..s.Length do st' <- advance st'
        Ok ((), st')
    else perr st $"ожидалась лексема '{s}', найдено {shown st}"

/// Символ может быть частью идентификатора?
let private isIdentChar (c: char) =
    Char.IsLetter c || Char.IsDigit c || c = '_'

/// Проверить, что после подстроки s НЕ идёт символ идентификатора.
/// Нужно, чтобы отличить ключевое слово `not` от имени `note`.
let private notFollowedByIdent (s: string) (st: PState) : bool =
    let after = st.Pos + s.Length
    if after < st.Text.Length then not (isIdentChar st.Text.[after])
    else true

/// В позиции st начинается цифра? (для различия бинарного '-' и знака числа)
let private isDigitAt (st: PState) : bool =
    match peek st with Some c -> Char.IsDigit c | None -> false
// ------------------------------------------------------------
// Лексические парсеры термов
// ------------------------------------------------------------

/// Идентификатор: буква или '_', затем буквы/цифры/'_' (латиница и кириллица).
/// Возвращает (первый символ, полный текст).
let private pIdent : Parser<char * string> = fun st ->
    match peek st with
    | Some c when Char.IsLetter c || c = '_' ->
        let mutable s = advance st
        let sb = Text.StringBuilder()
        sb.Append c |> ignore
        while (match peek s with Some c2 when isIdentChar c2 -> true | _ -> false) do
            sb.Append (Option.get (peek s)) |> ignore
            s <- advance s
        Ok ((c, sb.ToString()), s)
    | _ -> perr st $"ожидался идентификатор, найдено {shown st}"

/// Число со знаком: целое 42, -7, +3 (int64) или десятичное 19.99, -0.5 (decimal).
let private pInt : Parser<Term> = fun st ->
    let mutable s = st
    let mutable sign = ""
    match peek s with
    | Some '-' -> s <- advance s; sign <- "-"
    | Some '+' -> s <- advance s; sign <- "+"
    | _ -> ()
    let digits = ResizeArray<char>()
    while (match peek s with Some c when Char.IsDigit c -> true | _ -> false) do
        digits.Add (Option.get (peek s)); s <- advance s
    if digits.Count = 0 then
        perr st $"ожидалось число, найдено {shown st}"
    else
        let txt = sign + String(Array.ofSeq digits)
        // Дробный литерал <цифры>.<цифры>: распознаём и парсим как десятичное.
        // Точка, за которой НЕ цифра, — не дробь (например, точка-терминатор
        // после `p(x, 19).`): её разбирает вызывающий код как обычно.
        let isFracStart =
            match peek s with
            | Some '.' ->
                match peek (advance s) with
                | Some c -> Char.IsDigit c
                | None -> false
            | _ -> false
        if isFracStart then
            let mutable s2 = advance s
            let frac = ResizeArray<char>()
            while (match peek s2 with Some c when Char.IsDigit c -> true | _ -> false) do
                frac.Add (Option.get (peek s2)); s2 <- advance s2
            let fracTxt = String(Array.ofSeq frac)
            let fullTxt = txt + "." + fracTxt
            match Decimal.TryParse(fullTxt, NumberStyles.Number ||| NumberStyles.AllowLeadingSign, CultureInfo.InvariantCulture) with
            | true, v -> Ok (Dec v, s2)
            | _ -> perr st $"не удалось распарсить десятичное число: '{fullTxt}'"
        else
            match Int64.TryParse txt with
            | true, v -> Ok (Int v, s)
            | _ -> perr st $"число {txt} слишком большое для int64"

/// Строка в кавычках с экранированием: \" \\ \n \t.
/// Возвращает (текст, состояние) — общая для терма Str и пути
/// в директиве @csv (roadmap P3, C1).
let private pStringRaw : Parser<string> = fun st ->
    if not (peekStr "\"" st) then perr st $"ожидалась строка в кавычках, найдено {shown st}"
    else
        let mutable s = advance st   // пропускаем открывающую кавычку
        let sb = Text.StringBuilder()
        let mutable finished = false
        let mutable err : PResult<string> option = None
        while not finished && err.IsNone do
            match peek s with
            | None -> err <- Some (perr s "незакрытая строка — не хватает закрывающей кавычки")
            | Some '"' -> s <- advance s; finished <- true
            | Some '\\' ->
                match peek (advance s) with
                | Some 'n' -> sb.Append '\n' |> ignore; s <- advance (advance s)
                | Some 't' -> sb.Append '\t' |> ignore; s <- advance (advance s)
                | Some '\\' -> sb.Append '\\' |> ignore; s <- advance (advance s)
                | Some '"' -> sb.Append '"' |> ignore; s <- advance (advance s)
                | _ -> err <- Some (perr (advance s) "неизвестное экранирование после \\")
            | Some c -> sb.Append c |> ignore; s <- advance s
        match err with Some e -> e | None -> Ok (sb.ToString(), s)

/// Терм-строка (Str).
let private pStr : Parser<Term> = fun st ->
    match pStringRaw st with
    | Ok (s, st') -> Ok (Str s, st')
    | Error e -> Error e

/// Терм: переменная (заглавная/_), константа (строчная), число, строка.
/// Анонимная переменная `_` получает уникальное имя _G<n>.
let private pTerm : Parser<Term> = fun st ->
    match peek st with
    | Some '-' -> pInt st
    | Some '+' -> pInt st
    | Some c when Char.IsDigit c -> pInt st
    | Some '"' -> pStr st
    | Some c when Char.IsLetter c || c = '_' ->
        match pIdent st with
        | Error e -> Error e
        | Ok ((first, name), st') ->
            if name = "_" then
                // Анонимная переменная: каждое вхождение — новая переменная.
                let n = st'.Anon + 1
                Ok (Var (AnonVarPrefix + string n), { st' with Anon = n })
            elif Char.IsUpper first then Ok (Var name, st')
            else Ok (Const name, st')
    | _ -> perr st $"ожидался терм (переменная, константа, число или строка), найдено {shown st}"

// ------------------------------------------------------------
// Атомы и литералы
// ------------------------------------------------------------

/// Разобрать список аргументов предиката: уже стоит на '('.
/// Возвращает (термы, состояние после закрывающей скобки).
let private parenTerms (pred: string) (st: PState) : PResult<Term list> =
    let mutable s = skipWs (advance st)   // пропускаем '('
    if peekStr ")" s then Ok ([], advance s)
    else
        let acc = ResizeArray<Term>()
        let mutable err : PResult<Term list> option = None
        let mutable closed = false
        while not closed && err.IsNone do
            match pTerm s with
            | Error e -> err <- Some (Error e)
            | Ok (t, s2) ->
                acc.Add t
                s <- skipWs s2
                if peekStr "," s then s <- skipWs (advance s)
                elif peekStr ")" s then s <- advance s; closed <- true
                else err <- Some (perr s $"ожидалась ',' или ')' в аргументах предиката '{pred}', найдено {shown s}")
        match err with
        | Some (Error e) -> Error e
        | _ -> Ok (List.ofSeq acc, s)

/// Атом: имя предиката (со строчной буквы) + аргументы в скобках.
/// БЕЗ скобок — 0-арный (пропозициональный) атом: `flag.`, `a :- b.`
/// (roadmap B2). Скобочная форма `a()` эквивалентна `a`.
let private pAtom : Parser<Atom> = fun st ->
    match pIdent st with
    | Error e -> Error e
    | Ok ((first, name), st') ->
        if name = "_" then
            perr st "анонимная переменная '_' не может быть предикатом"
        elif Char.IsUpper first then
            perr st $"имя предиката '{name}' не должно начинаться с заглавной буквы (заглавные — переменные)"
        else
            let st2 = skipWs st'
            if not (peekStr "(" st2) then
                // 0-арный атом без скобок. Отдельные случаи (не «просто атом»)
                // отсекаются выше по цепочке вызовов: сравнение `a = b`
                // разбирается веткой терма (pLit пробует её раньше), "_" —
                // анонимная переменная, заглавная — переменная.
                Ok ({ Predicate = name; Terms = [] }, st2)
            else
                match parenTerms name st2 with
                | Error e -> Error e
                | Ok (terms, st3) -> Ok ({ Predicate = name; Terms = terms }, st3)

/// Литерал тела правила или запроса:
/// атом | not атом | count(...) | sum(...) | min(...) | max(...) | avg(...) | терм = терм ...
/// Порядок веток важен: count/sum/min/max/avg — зарезервированные слова в телах.
let private pAggAtom (kw: string) : Parser<Atom> = fun st ->
    // Шаблон агрегата: count(p(X, Y), ...) / sum(p(X, Y), ...).
    // После kw обязана идти '(' — иначе это обычный предикат count(...).
    // (вызов pAtom затем как обычного предиката не сработает, т.к. count/sum
    // в pLit-ветке уже съедены; здесь только синтаксическая проверка).
    match tokenStr kw st with
    | Error e -> Error e
    | Ok (_, s1) ->
        let s2 = skipWs s1
        if not (peekStr "(" s2) then perr s2 $"ожидалась '(' после '{kw}', найдено {shown s2}"
        else pAtom (skipWs (advance s2))

/// Разобрать результат агрегата: ", Результат)" — count(Шаблон, Результат).
let private pAggResult (kw: string) (a: Atom) : Parser<Lit> = fun st ->
    let s1 = skipWs st
    if not (peekStr "," s1) then perr s1 $"ожидалась ',' после шаблона {kw}, найдено {shown s1}"
    else
        let s2 = skipWs (advance s1)
        match pTerm s2 with
        | Error e -> Error e
        | Ok (t, s3) ->
            let s4 = skipWs s3
            if not (peekStr ")" s4) then perr s4 $"ожидалась ')' после результата {kw}, найдено {shown s4}"
            else Ok (Count (a, t), advance s4)

/// Разобрать результат агрегата: ", Результат)" — sum(Шаблон, Колонка, Результат).
/// Общий для всех 3-аргументных агрегатов: sum/min/max/avg.
let private pAggResult2 (mk: Atom * Term * Term -> Lit) (a: Atom) (col: Term) : Parser<Lit> = fun st ->
    let s1 = skipWs st
    if not (peekStr "," s1) then perr s1 $"ожидалась ',' после колонки агрегата, найдено {shown s1}"
    else
        let s2 = skipWs (advance s1)
        match pTerm s2 with
        | Error e -> Error e
        | Ok (t, s3) ->
            let s4 = skipWs s3
            if not (peekStr ")" s4) then perr s4 $"ожидалась ')' после результата агрегата, найдено {shown s4}"
            else Ok (mk (a, col, t), advance s4)

/// Разобрать операцию арифметики: '+' | '-' | '*' | 'mod'.
/// 'mod' — ключевое слово (notFollowedByIdent), чтобы не съедать предикаты.
let private pArithOp : Parser<ArithOp> = fun st ->
    let s1 = skipWs st
    if peekStr "+" s1 then Ok (Add, advance s1)
    elif peekStr "*" s1 then Ok (Mul, advance s1)
    elif peekStr "mod" s1 && notFollowedByIdent "mod" s1 then Ok (Mod, s1 |> advance |> advance |> advance)
    else
        // '-' неоднозначен: это бинарный минус, а не знак числа.
        // pInt съедает унарный минус как часть литерала (-7), поэтому
        // сюда мы попадаем только если справа НЕ число: X - Y.
        if peekStr "-" s1 then Ok (Sub, advance s1)
        else perr s1 $"ожидалась арифметическая операция (+, -, *, mod), найдено {shown s1}"

let private pLit : Parser<Lit> = fun st ->
    let st1 = skipWs st
    if peekStr "not" st1 && notFollowedByIdent "not" st1 then
        match tokenStr "not" st1 with
        | Error e -> Error e
        | Ok (_, s) ->
            match pAtom (skipWs s) with
            | Error e -> Error e
            | Ok (a, s2) -> Ok (Neg a, s2)
    elif peekStr "count" st1 && notFollowedByIdent "count" st1 then
        // Агрегат count(Шаблон, Результат).
        match pAggAtom "count" st1 with
        | Error e -> Error e
        | Ok (a, s2) -> pAggResult "count" a s2
    elif peekStr "sum" st1 && notFollowedByIdent "sum" st1 then
        // Агрегат sum(Шаблон, Колонка, Результат).
        match pAggAtom "sum" st1 with
        | Error e -> Error e
        | Ok (a, s2) ->
            let s3 = skipWs s2
            if not (peekStr "," s3) then perr s3 $"ожидалась ',' после шаблона sum, найдено {shown s3}"
            else
                let s4 = skipWs (advance s3)
                match pTerm s4 with
                | Error e -> Error e
                | Ok (col, s5) -> pAggResult2 Sum a col s5
    elif peekStr "min" st1 && notFollowedByIdent "min" st1 then
        // Агрегат min(Шаблон, Колонка, Результат).
        match pAggAtom "min" st1 with
        | Error e -> Error e
        | Ok (a, s2) ->
            let s3 = skipWs s2
            if not (peekStr "," s3) then perr s3 $"ожидалась ',' после шаблона min, найдено {shown s3}"
            else
                let s4 = skipWs (advance s3)
                match pTerm s4 with
                | Error e -> Error e
                | Ok (col, s5) -> pAggResult2 Min a col s5
    elif peekStr "max" st1 && notFollowedByIdent "max" st1 then
        // Агрегат max(Шаблон, Колонка, Результат).
        match pAggAtom "max" st1 with
        | Error e -> Error e
        | Ok (a, s2) ->
            let s3 = skipWs s2
            if not (peekStr "," s3) then perr s3 $"ожидалась ',' после шаблона max, найдено {shown s3}"
            else
                let s4 = skipWs (advance s3)
                match pTerm s4 with
                | Error e -> Error e
                | Ok (col, s5) -> pAggResult2 Max a col s5
    elif peekStr "avg" st1 && notFollowedByIdent "avg" st1 then
        // Агрегат avg(Шаблон, Колонка, Результат).
        match pAggAtom "avg" st1 with
        | Error e -> Error e
        | Ok (a, s2) ->
            let s3 = skipWs s2
            if not (peekStr "," s3) then perr s3 $"ожидалась ',' после шаблона avg, найдено {shown s3}"
            else
                let s4 = skipWs (advance s3)
                match pTerm s4 with
                | Error e -> Error e
                | Ok (col, s5) -> pAggResult2 Avg a col s5
    else
        // Сначала пробуем «терм + оператор» (сравнение/арифметика), затем —
        // атом. Порядок обязателен после разрешения 0-арных атомов (roadmap
        // B2): `a = b` начинается как 0-арный атом `a`, и «атом первым»
        // съел бы первый операнд сравнения. Откат бесплатен — состояние
        // парсера неизменяемо.
        match pTerm st1 with
        | Error termErr ->
            // Терм не разобрался вовсе. pTerm покрывает все возможные
            // старты атома (буква/'_'), значит pAtom здесь тоже падает;
            // ошибка терма информативнее (в т.ч. адресная подсказка
            // про дробный литерал из pInt, которая раньше маскировалась).
            match pAtom st1 with
            | Ok (a, s2) -> Ok (Pos a, s2)   // недостижимо; для полноты
            | Error _ -> Error termErr
        | Ok (t1, s2) ->
            let s3 = skipWs s2
            // Порядок важен: "<=" раньше "<", ">=" раньше ">".
            let op =
                if peekStr "<=" s3 then Some ("<=", Le)
                elif peekStr ">=" s3 then Some (">=", Ge)
                elif peekStr "!=" s3 then Some ("!=", Neq)
                elif peekStr "=" s3 then Some ("=", Eq)
                elif peekStr "<" s3 then Some ("<", Lt)
                elif peekStr ">" s3 then Some (">", Gt)
                else None
            match op with
            | Some (tok, mk) ->
                match tokenStr tok s3 with
                | Error e -> Error e
                | Ok (_, s4) ->
                    match pTerm (skipWs s4) with
                    | Error e -> Error e
                    | Ok (t2, s5) ->
                        // Арифметика: Result = Left op Right.
                        // Проверяем ПОСЛЕ правого терма сравнения:
                        // "X = 5" остаётся Eq, "X = 5 + 3" — Arith.
                        let s6 = skipWs s5
                        let isOp =
                            peekStr "+" s6 || peekStr "*" s6
                            || (peekStr "-" s6 && not (isDigitAt (advance s6)))
                            || (peekStr "mod" s6 && notFollowedByIdent "mod" s6)
                        if tok = "=" && isOp then
                            match pArithOp s6 with
                            | Error e -> Error e
                            | Ok (op2, s7) ->
                                match pTerm (skipWs s7) with
                                | Error e -> Error e
                                | Ok (t3, s8) -> Ok (Arith (t1, op2, t2, t3), s8)
                        else Ok (mk (t1, t2), s5)
            | None ->
                // Оператора после терма нет — значит, это атом: обычный
                // edge(...) или 0-арный flag. Пробуем с исходной позиции.
                match pAtom st1 with
                | Ok (a, s2') -> Ok (Pos a, s2')
                | Error atomErr -> Error atomErr   // адреснее generic-сообщения
                    // (позиция — начало цели, а не «что нашлось дальше»)

/// Конъюнкция литералов через запятую (тело правила, цели запроса).
let private pLits : Parser<Lit list> = fun st ->
    let mutable s = skipWs st
    let acc = ResizeArray<Lit>()
    let mutable err : PResult<Lit list> option = None
    let mutable done' = false
    while not done' && err.IsNone do
        match pLit s with
        | Error e -> err <- Some (Error e)
        | Ok (lit, s2) ->
            acc.Add lit
            s <- skipWs s2
            if peekStr "," s then s <- skipWs (advance s)
            else done' <- true
    match err with
    | Some (Error e) -> Error e
    | _ -> Ok (List.ofSeq acc, s)

/// Парсить дизъюнктивное тело: альтернативы, разделённые 'or' или ';'.
/// Возвращает (альтернативы, новое состояние, было ли дизъюнкция).
/// Каждая альтернатива — это конъюнкция литералов.
/// Если дизъюнкция найдена и какая-то альтернатива содержит 'not', ошибка.
let private pDisjunctiveBody : Parser<Lit list list * bool> = fun st ->
    let acc = ResizeArray<Lit list>()
    let mutable s = skipWs st
    let mutable err : PResult<Lit list list * bool> option = None
    let mutable hasDisjunction = false
    let mutable done' = false
    while not done' && err.IsNone do
        match pLits s with
        | Error e -> err <- Some (Error e)
        | Ok (lits, s2) ->
            acc.Add lits
            s <- skipWs s2
            // Проверяем разделители дизъюнкции: 'or' или ';'
            if peekStr "or" s && notFollowedByIdent "or" s then
                hasDisjunction <- true
                // Пропускаем 'or' (2 символа)
                s <- skipWs (advance (advance s))
            elif peekStr ";" s then
                hasDisjunction <- true
                // Пропускаем ';' (1 символ)
                s <- skipWs (advance s)
            else
                done' <- true

    match err with
    | Some (Error e) -> Error e
    | _ ->
        // Если дизъюнкция была, проверяем что ни одна альтернатива не содержит 'not'.
        if hasDisjunction then
            let hasNegation = acc |> Seq.exists (fun lits ->
                lits |> List.exists (fun lit ->
                    match lit with
                    | Neg _ -> true
                    | _ -> false
                )
            )
            if hasNegation then
                perr st "отрицание внутри дизъюнкта не поддержано — вынесите вручную"
            else
                Ok ((List.ofSeq acc, hasDisjunction), s)
        else
            Ok ((List.ofSeq acc, hasDisjunction), s)
// ------------------------------------------------------------
// Утверждения
// ------------------------------------------------------------

/// Разобрать одно утверждение (факт, правило или запрос).
/// Возвращает список утверждений (обычно один, для дизъюнктивного правила — несколько).
/// Пустой список, если на входе только пробелы/комментарии.
let private pStatement : Parser<Statement list> = fun st ->
    let st1 = skipWs st
    if st1.Pos >= st1.Text.Length then Ok ([], st1)   // конец ввода
    elif peekStr "?-" st1 then
        // Запрос: ?- цели через запятую, точка опциональна.
        match tokenStr "?-" st1 with
        | Error e -> Error e
        | Ok (_, s2) ->
            match pLits (skipWs s2) with
            | Error e -> Error e
            | Ok ([], s3) -> perr s3 "пустой запрос после ?- (нужна хотя бы одна цель)"
            | Ok (goals, s3) ->
                let s4 = skipWs s3
                if peekStr "." s4 then Ok ([QueryStmt { Goals = goals }], advance s4)
                else Ok ([QueryStmt { Goals = goals }], s4)
    elif peekStr "constraint" st1 && notFollowedByIdent "constraint" st1 then
        // Новая форма: constraint <atom> <= <int>.
        // Дизамбигуация: 'constraint' — ключевое слово только в начале statement,
        // за которым идёт атом и '<='.
        let s1b = skipWs st1
        // Ожидаем слово "constraint" - 10 символов
        let mutable s1c = s1b
        for _ in 1..10 do s1c <- advance s1c
        let s2 = skipWs s1c
        match pAtom s2 with
        | Error e -> Error e
        | Ok (atom, s3) ->
            let s4 = skipWs s3
            if not (peekStr "<=" s4) then
                perr s4 $"ожидалась '<=' в constraint, найдено {shown s4}"
            else
                let s4b = skipWs s4
                // Ожидаем оператор "<=" - 2 символа
                let mutable s5a = s4b
                for _ in 1..2 do s5a <- advance s5a
                let s5 = skipWs s5a
                match pInt s5 with
                | Error e -> Error e
                | Ok (Int limit, s6) ->
                    if limit < 0L then
                        perr s5 $"порог в constraint должен быть неотрицательным, найдено {limit}"
                    else
                        let s7 = skipWs s6
                        if not (peekStr "." s7) then
                            perr s7 $"ожидалась '.' в конце constraint, найдено {shown s7}"
                        else
                            Ok ([Constraint ([Pos atom], int limit)], advance s7)
                | Ok (_, _) ->
                    perr s5 "порог в constraint должен быть целым числом"
    elif peekStr ":-" st1 then
        // Integrity constraint: :- тело. — «этого быть не должно».
        // Ветка обязана идти ДО попытки pAtom: у констрейнта нет головы.
        let sTmp = advance (advance st1)
        match pLits (skipWs sTmp) with
        | Error e -> Error e
        | Ok ([], s4) -> perr s4 "пустое тело констрейнта после :- (нужен хотя бы один литерал)"
        | Ok (body, s4) ->
            let s5 = skipWs s4
            if peekStr "." s5 then Ok ([Constraint (body, 0)], advance s5)
            else perr s5 $"ожидалась '.' в конце констрейнта, найдено {shown s5}"
    elif peekStr "@" st1 then
        // Директива (roadmap P3, C1): @csv <предикат> from "<файл>" [header].
        // '@' зарезервирован под директивы — обычные программы его не
        // встречают, значит коллизий с фактами/правилами нет.
        let s1 = advance st1   // съели '@'
        let s2 = skipWs s1
        match pIdent s2 with
        | Error e -> Error e
        | Ok ((_, kw), s3) ->
            if kw <> "csv" then perr s2 $"неизвестная директива '@{kw}' — поддерживается только @csv"
            else
                let s4 = skipWs s3
                match pIdent s4 with
                | Error e -> Error e
                | Ok ((first, pred), s5) ->
                    if first = '_' || Char.IsUpper first then
                        perr s4 $"имя предиката '{pred}' в @csv должно начинаться со строчной буквы (заглавные — переменные)"
                    else
                        let s6 = skipWs s5
                        if not (peekStr "from" s6 && notFollowedByIdent "from" s6) then
                            perr s6 $"ожидалось 'from' в директиве @csv, найдено {shown s6}"
                        else
                            // Съедаем ключевое слово "from" (4 символа).
                            let s7 = s6 |> advance |> advance |> advance |> advance
                            match pStringRaw (skipWs s7) with
                            | Error e -> Error e
                            | Ok (filePath, s8) ->
                                let s9 = skipWs s8
                                let hasHeader = peekStr "header" s9 && notFollowedByIdent "header" s9
                                // "header" — 6 символов.
                                let s10 =
                                    if hasHeader
                                    then s9 |> advance |> advance |> advance |> advance |> advance |> advance
                                    else s9
                                let s11 = skipWs s10
                                if peekStr "." s11 then Ok ([CsvImport (pred, filePath, hasHeader)], advance s11)
                                else perr s11 $"ожидалась '.' в конце директивы @csv, найдено {shown s11}"
    else
        // Факт или правило: оба начинаются с атома.
        let startLine = st1.Line   // Запомнить строку начала правила/факта
        match pAtom st1 with
        | Error e -> Error e
        | Ok (head, s2) ->
            let s3 = skipWs s2
            if peekStr ":-" s3 then
                // Правило: голова :- тело. Пропускаем два символа ":-".
                let sTmp = advance (advance s3)
                match pDisjunctiveBody (skipWs sTmp) with
                | Error e -> Error e
                | Ok ((bodies, hasDisjunction), s4) ->
                    if List.isEmpty bodies then
                        perr s4 "пустое тело правила после :- (нужен хотя бы один литерал)"
                    else
                        let s5 = skipWs s4
                        if peekStr "." s5 then
                            let endLine = s5.Line   // Строка точки конца правила
                            let source = Some { File = ""; Line = startLine; LineEnd = endLine }
                            let rules = bodies |> List.map (fun body -> RuleStmt { Head = head; Body = body; Source = source })
                            Ok (rules, advance s5)
                        else perr s5 $"ожидалась '.' в конце правила, найдено {shown s5}"
            else
                // Факт: атом + точка.
                if peekStr "." s3 then Ok ([Fact head], advance s3)
                else perr s3 $"ожидалась '.' в конце факта или ':-' для правила, найдено {shown s3}"

/// Разобрать всю программу: несколько утверждений подряд,
/// разделённых точками; многострочность допустима.
let private pProgram : Parser<Statement list> = fun st ->
    let acc = ResizeArray<Statement>()
    let mutable s = st
    let mutable err : PResult<Statement list> option = None
    let mutable fin = false
    while not fin && err.IsNone do
        match pStatement s with
        | Error e -> err <- Some (Error e)
        | Ok (stmts, s2) ->
            // pStatement теперь возвращает список (обычно один, для дизъюнкции — несколько)
            if List.isEmpty stmts then
                fin <- true; s <- s2
            else
                acc.AddRange stmts
                s <- s2
    match err with
    | Some (Error e) -> Error e
    | _ -> Ok (List.ofSeq acc, s)

// ------------------------------------------------------------
// Публичные функции
// ------------------------------------------------------------

/// Разобрать одно утверждение из строки (используется REPL'ом).
/// Дизъюнкция не поддерживается для одиночных утверждений (только в программах).
let parseStatement (input: string) : Result<Statement, ParseError list> =
    let st0 = startState input
    match pStatement st0 with
    | Error e -> Error [e]
    | Ok (stmts, st') ->
        // После утверждения допускаются только пробелы/комментарии.
        let rest = skipWs st'
        if rest.Pos >= rest.Text.Length then
            match stmts with
            | [] -> Ok Empty
            | [stmt] -> Ok stmt
            | _ -> Error [{ Line = st0.Line; Column = st0.Col; Message = "дизъюнкция в теле правила не поддерживается в parseStatement (используй parseProgram)" }]
        else Error [{ Line = rest.Line; Column = rest.Col; Message = $"лишний текст после утверждения: {shown rest}" }]

/// Разобрать целую программу (несколько утверждений подряд).
let parseProgram (input: string) : Result<Statement list, ParseError list> =
    match pProgram (startState input) with
    | Error e -> Error [e]
    | Ok (stmts, st') ->
        let rest = skipWs st'
        if rest.Pos >= rest.Text.Length then Ok stmts
        else Error [{ Line = rest.Line; Column = rest.Col; Message = $"не удалось разобрать утверждение: {shown rest}" }]