// =====================================================================
// Распознаватель модельного языка программирования (вариант 4).
// Курсовая работа по теории автоматов и формальных языков.
// Лексический анализ (конечный автомат) + синтаксический анализ
// (рекурсивный спуск) + совмещённый с ним семантический анализ.
//
// Сборка:  g++ -std=c++17 main.cpp -o recognizer
// Запуск:  ./recognizer [путь_к_файлу]   (по умолчанию input.txt)
// =====================================================================

#include <iostream>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>
#include <unordered_map>
#include <regex>
#include <cctype>
#include <iomanip>
#include <stdexcept>

using namespace std;

// =====================================================================
//                       ОБЩИЕ ТИПЫ И ТАБЛИЦЫ
// =====================================================================

// Категории лексем (номер таблицы n в паре (n,k))
enum Category {
    CAT_EOF   = 0, // конец файла (служебный маркер, не настоящая лексема)
    CAT_KW    = 1, // служебное слово   -> таблица TW
    CAT_DELIM = 2, // ограничитель      -> таблица TL
    CAT_ID    = 3, // идентификатор     -> таблица TI
    CAT_NUM   = 4, // число             -> таблица TN
    CAT_NL    = 5  // конец строки (значащий разделитель составного оператора,
                    // в файл лексем не печатается, используется только парсером)
};

// Семантический тип значения
enum Type { T_INT, T_FLOAT, T_BOOL, T_ERROR };

string typeName(Type t) {
    switch (t) {
        case T_INT: return "int";
        case T_FLOAT: return "float";
        case T_BOOL: return "bool";
        default: return "?";
    }
}

// ---------------------------------------------------------------------
// Таблица служебных слов TW
// ---------------------------------------------------------------------
static const vector<string> TW = {
    "program","var","begin","end","int","float","bool","as",
    "if","then","else","for","to","do","while","read","write",
    "true","false","or","and","not"
};

// ---------------------------------------------------------------------
// Таблица ограничителей TL
// ---------------------------------------------------------------------
static const vector<string> TL = {
    "+","-","*","/","(",")","[","]",",",";",":",".",
    "<",">","<=",">=","<>","="
};

// Быстрый поиск индекса в TW/TL
static unordered_map<string,int> TW_index, TL_index;
void initIndexes() {
    for (size_t i = 0; i < TW.size(); ++i) TW_index[TW[i]] = (int)i;
    for (size_t i = 0; i < TL.size(); ++i) TL_index[TL[i]] = (int)i;
}

// ---------------------------------------------------------------------
// Таблица идентификаторов TI (она же таблица идентификаторов семантики:
// расширена полями "описан", "тип", "адрес")
// ---------------------------------------------------------------------
struct IdentInfo {
    string name;
    bool   declared = false;
    Type   type     = T_ERROR;
    int    address  = -1;
};
static vector<IdentInfo> TI;

int putTI(const string& name) {            // look(TI) + put(TI), если не найдено
    for (size_t i = 0; i < TI.size(); ++i)
        if (TI[i].name == name) return (int)i;
    TI.push_back(IdentInfo{name});
    return (int)TI.size() - 1;
}

// ---------------------------------------------------------------------
// Таблица чисел TN
// ---------------------------------------------------------------------
struct NumEntry {
    string text;      // исходный текст числа
    bool   isFloat;   // true - действительное, false - целое
    double value;      // значение (для целых хранится как double без потери точности в учебных пределах)
};
static vector<NumEntry> TN;

int putTN(const string& text, bool isFloat, double value) {
    TN.push_back(NumEntry{text, isFloat, value});
    return (int)TN.size() - 1;
}

// ---------------------------------------------------------------------
// Лексема — пара (n,k) + номер строки + исходный текст (для диагностики)
// ---------------------------------------------------------------------
struct Lexeme {
    int n, k;
    int line;
    string text;
};

// =====================================================================
//                    ОБРАБОТКА ОШИБОК (Приложение В)
// =====================================================================

struct AnalysisError {
    int code;
    int line;
    bool semantic; // false - синтаксическая/лексическая, true - семантическая
};

static unordered_map<int,string> ERRMSG = {
    {10, "Неожиданный конец файла"},
    {11, "Недопустимый символ"},
    {13, "Неправильное число"},
    {20, "Повторное описание переменной"},
    {21, "Переменная не описана"},
    {30, "Ожидалось служебное слово"},
    {40, "Ожидался идентификатор"},
    {41, "Ожидался операнд выражения"},
    {50, "Ожидался разделитель"},
    {51, "Не найдена точка входа в программу"},
    {52, "Неправильное объявление переменной"},
    {60, "Ожидался оператор"},
    {67, "Нарушен баланс скобок составного оператора"},
    {70, "Несовместимые типы операндов"},
    {71, "Недопустимая операция для данных типов"},
    {72, "Операция not применима только к bool"},
    {73, "Несоответствие типов в присваивании"},
    {74, "Тип условия должен быть bool"},
    {75, "Счётчик цикла for не является целым"},
    {76, "Ожидалась точка в конце программы"},
    {77, "Ожидалась скобка"}
};

string fmtErr(int code, int line) {
    ostringstream o;
    o << "#" << setfill('0') << setw(4) << code << " "
      << (ERRMSG.count(code) ? ERRMSG[code] : "Неизвестная ошибка")
      << " (строка " << line << ")";
    return o.str();
}

// =====================================================================
//                         ЛЕКСИЧЕСКИЙ АНАЛИЗАТОР
// =====================================================================
// Реализован как конечный автомат с состояниями:
//   H   - начальное состояние (ожидание начала лексемы)
//   I   - накопление идентификатора/служебного слова
//   N   - накопление "сырого" буфера числа (объединяет состояния
//         N2/N8/N10/N16, B/O/D/HX, E11/E12/E13/E21/E22/ZN, P1/P2 из
//         методички - после накопления буфер целиком классифицируется
//         процедурой translate/convert по терминальному символу системы
//         счисления, что эквивалентно проходу по этим состояниям)
//   M1  - неоднозначность "<", "<=", "<>"
//   M2  - неоднозначность ">", ">="
//   C1  - тело комментария { ... }
//   OG  - однозначный ограничитель
//   V   - выход из автомата (лексема накоплена) - реализован неявно
//         через return из функции nextToken()
//   ER  - ошибочное состояние (лексическая ошибка)
// =====================================================================

static string SRC;
static size_t POS = 0;
static int LINE = 1;

char gc_peek() { return POS < SRC.size() ? SRC[POS] : '\0'; }       // подсмотреть текущий символ
char gc_peek2() { return POS + 1 < SRC.size() ? SRC[POS+1] : '\0'; } // подсмотреть следующий
void gc() {                                                          // прочитать (сдвинуть) символ
    if (POS < SRC.size()) {
        if (SRC[POS] == '\n') LINE++;
        POS++;
    }
}

bool isLetterCh(char c) { return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z'); }
bool isDigitCh(char c)  { return c >= '0' && c <= '9'; }
bool isIdCh(char c)     { return isLetterCh(c) || isDigitCh(c); }

// Классификация накопленного "сырого" буфера числа (translate/convert)
bool classifyNumber(const string& buf, bool& isFloat, double& value) {
    if (buf.empty()) return false;
    char last = (char)toupper((unsigned char)buf.back());
    auto allMatch = [](const string& s, const string& pattern) {
        return !s.empty() && regex_match(s, regex(pattern));
    };
    try {
        if (last == 'B') {
            string rest = buf.substr(0, buf.size() - 1);
            if (allMatch(rest, "^[01]+$")) { value = (double)stoll(rest, nullptr, 2); isFloat = false; return true; }
            return false;
        }
        if (last == 'O') {
            string rest = buf.substr(0, buf.size() - 1);
            if (allMatch(rest, "^[0-7]+$")) { value = (double)stoll(rest, nullptr, 8); isFloat = false; return true; }
            return false;
        }
        if (last == 'H') {
            string rest = buf.substr(0, buf.size() - 1);
            if (allMatch(rest, "^[0-9][0-9A-Fa-f]*$")) { value = (double)stoll(rest, nullptr, 16); isFloat = false; return true; }
            return false;
        }
        if (last == 'D') {
            string rest = buf.substr(0, buf.size() - 1);
            if (allMatch(rest, "^[0-9]+$")) { value = (double)stoll(rest, nullptr, 10); isFloat = false; return true; }
            return false;
        }
        // без явного суффикса системы счисления: десятичное целое или действительное
        if (regex_match(buf, regex("^[0-9]+$"))) { value = (double)stoll(buf, nullptr, 10); isFloat = false; return true; }
        if (regex_match(buf, regex("^[0-9]*\\.[0-9]+([Ee][+-]?[0-9]+)?$")) ||
            regex_match(buf, regex("^[0-9]+[Ee][+-]?[0-9]+$"))) {
            value = stod(buf); isFloat = true; return true;
        }
    } catch (...) {
        return false; // переполнение и т.п. -> лексическая ошибка
    }
    return false;
}

vector<Lexeme> LEX;

void addToken(int n, int k, int line, const string& text) {
    LEX.push_back(Lexeme{n, k, line, text});
}

// Пропуск комментария { ... } (состояния C1/C2/C3 методички)
void skipComment(int startLine) {
    gc(); // съели '{'
    while (true) {
        if (POS >= SRC.size()) throw AnalysisError{10, startLine, false};
        if (gc_peek() == '}') { gc(); return; }
        gc();
    }
}

// Считать одну лексему начиная с текущей позиции (состояние H -> ... -> V/ER)
void scanOne() {
    char c = gc_peek();

    // --- пробельные символы ---
    if (c == ' ' || c == '\t' || c == '\r') { gc(); return; }
    if (c == '\n') { int ln = LINE; gc(); addToken(CAT_NL, 0, ln, "\\n"); return; }

    // --- комментарий ---
    if (c == '{') { skipComment(LINE); return; }

    int startLine = LINE;

    // --- идентификатор / служебное слово (состояние I) ---
    if (isLetterCh(c)) {
        string buf;
        while (isIdCh(gc_peek())) { buf += gc_peek(); gc(); }
        auto it = TW_index.find(buf);
        if (it != TW_index.end()) addToken(CAT_KW, it->second, startLine, buf);
        else { int idx = putTI(buf); addToken(CAT_ID, idx, startLine, buf); }
        return;
    }

    // --- число (объединённые числовые состояния) ---
    // запускается и от цифры, и от точки с цифрой после (пустая целая часть)
    if (isDigitCh(c) || (c == '.' && isDigitCh(gc_peek2()))) {
        string buf;
        while (true) {
            char cc = gc_peek();
            if (isDigitCh(cc) || isLetterCh(cc)) { buf += cc; gc(); }
            else if (cc == '.' && isDigitCh(gc_peek2())) { buf += cc; gc(); }
            else if ((cc == '+' || cc == '-') && !buf.empty() &&
                     (buf.back() == 'E' || buf.back() == 'e')) { buf += cc; gc(); }
            else break;
        }
        bool isFloat; double value;
        if (!classifyNumber(buf, isFloat, value)) throw AnalysisError{13, startLine, false};
        int idx = putTN(buf, isFloat, value);
        addToken(CAT_NUM, idx, startLine, buf);
        return;
    }

    // --- операторы сравнения с возможной неоднозначностью (M1/M2) ---
    if (c == '<') {
        gc();
        if (gc_peek() == '=') { gc(); addToken(CAT_DELIM, TL_index["<="], startLine, "<="); return; }
        if (gc_peek() == '>') { gc(); addToken(CAT_DELIM, TL_index["<>"], startLine, "<>"); return; }
        addToken(CAT_DELIM, TL_index["<"], startLine, "<");
        return;
    }
    if (c == '>') {
        gc();
        if (gc_peek() == '=') { gc(); addToken(CAT_DELIM, TL_index[">="], startLine, ">="); return; }
        addToken(CAT_DELIM, TL_index[">"], startLine, ">");
        return;
    }

    // --- однозначные ограничители (состояние OG) ---
    {
        string s(1, c);
        if (TL_index.count(s)) { gc(); addToken(CAT_DELIM, TL_index[s], startLine, s); return; }
    }

    // --- неизвестный символ (состояние ER) ---
    throw AnalysisError{11, startLine, false};
}

void runLexer() {
    while (POS < SRC.size()) scanOne();
    addToken(CAT_EOF, 0, LINE, "EOF");
}

// =====================================================================
//      ВЫВОД ТАБЛИЦ ЛЕКСЕМ И ПОСЛЕДОВАТЕЛЬНОСТИ ПАР (n,k)
// =====================================================================

void printTables(ostringstream& OUT) {
    OUT << "=== Таблица служебных слов TW ===\n";
    for (size_t i = 0; i < TW.size(); ++i) OUT << i << ": " << TW[i] << "\n";

    OUT << "\n=== Таблица ограничителей TL ===\n";
    for (size_t i = 0; i < TL.size(); ++i) OUT << i << ": " << TL[i] << "\n";

    OUT << "\n=== Таблица идентификаторов TI (имя, описан, тип, адрес) ===\n";
    for (size_t i = 0; i < TI.size(); ++i) {
        OUT << i << ": " << TI[i].name
            << ", описан=" << (TI[i].declared ? "1" : "0")
            << ", тип=" << (TI[i].declared ? typeName(TI[i].type) : "-")
            << ", адрес=" << TI[i].address << "\n";
    }

    OUT << "\n=== Таблица чисел TN (текст, тип, значение) ===\n";
    for (size_t i = 0; i < TN.size(); ++i) {
        OUT << i << ": " << TN[i].text << " -> "
            << (TN[i].isFloat ? "float" : "int") << " = " << TN[i].value << "\n";
    }

    OUT << "\n=== Файл лексем (последовательность пар (n,k)) ===\n";
    for (auto& t : LEX) {
        if (t.n == CAT_NL || t.n == CAT_EOF) continue; // не настоящие лексемы
        OUT << "(" << t.n << "," << t.k << ")  ; " << t.text << "  [строка " << t.line << "]\n";
    }
    OUT << "\n";
}

// =====================================================================
//                СИНТАКСИЧЕСКИЙ И СЕМАНТИЧЕСКИЙ АНАЛИЗ
// =====================================================================
// Метод рекурсивного спуска. Семантические проверки выполняются
// непосредственно по ходу разбора (совмещённый анализ).
// =====================================================================

static size_t LP = 0; // указатель текущей лексемы в LEX (gl/EQ работают через него)
static int nextAddress = 0;

Lexeme& cur() { return LEX[LP]; }

void gl() { if (LP + 1 < LEX.size()) LP++; }          // gl - читать очередную лексему

void skipNL() { while (cur().n == CAT_NL) gl(); }      // пропустить незначащие переводы строк

[[noreturn]] void synError(int code) {
    int c = (cur().n == CAT_EOF) ? 10 : code;
    throw AnalysisError{c, cur().line, false};
}
[[noreturn]] void semError(int code) {
    throw AnalysisError{code, cur().line, true};
}

bool curIsKW(const string& kw)    { return cur().n == CAT_KW && TW[cur().k] == kw; }
bool curIsDelim(const string& d)  { return cur().n == CAT_DELIM && TL[cur().k] == d; }
bool ID()  { return cur().n == CAT_ID; }
bool NUM() { return cur().n == CAT_NUM; }

void expectKW(const string& kw, int errCode)   { skipNL(); if (!curIsKW(kw)) synError(errCode); gl(); }
void expectDelim(const string& d, int errCode) { skipNL(); if (!curIsDelim(d)) synError(errCode); gl(); }

bool curIsTypeKW() { return curIsKW("int") || curIsKW("float") || curIsKW("bool"); }
bool startsOperator() {
    return curIsDelim("[") || ID() || curIsKW("if") || curIsKW("for") ||
           curIsKW("while") || curIsKW("read") || curIsKW("write");
}

// ---------------------------------------------------------------------
// Семантические вспомогательные процедуры
// ---------------------------------------------------------------------

void declareVar(Type t) {                 // checkid (объявление)
    int k = cur().k;
    if (TI[k].declared) semError(20);
    TI[k].declared = true;
    TI[k].type = t;
    TI[k].address = nextAddress++;
}

Type useVar() {                            // checkid (использование)
    int k = cur().k;
    if (!TI[k].declared) semError(21);
    return TI[k].type;
}

bool isNumeric(Type t) { return t == T_INT || t == T_FLOAT; }

// gettype(op,t1,t2) - таблица двуместных операций TOP
Type gettype(const string& op, Type t1, Type t2) {
    static const std::vector<string> arith = {"+","-","*","/"};
    static const std::vector<string> cmp   = {"<>","=","<","<=",">",">="};
    bool isArith = (find(arith.begin(), arith.end(), op) != arith.end());
    bool isCmp   = (find(cmp.begin(), cmp.end(), op) != cmp.end());

    if (isArith) {
        if (t1 == T_INT && t2 == T_INT) return T_INT;
        if (isNumeric(t1) && isNumeric(t2)) return T_FLOAT;
        semError(70);
    }
    if (op == "and" || op == "or") {
        if (t1 == T_BOOL && t2 == T_BOOL) return T_BOOL;
        semError(71);
    }
    if (isCmp) {
        if (isNumeric(t1) && isNumeric(t2)) return T_BOOL;
        if (t1 == T_BOOL && t2 == T_BOOL && (op == "=" || op == "<>")) return T_BOOL;
        semError(70);
    }
    semError(70);
}

Type checknot(Type t) {                    // checknot
    if (t != T_BOOL) semError(72);
    return T_BOOL;
}

bool eqtype(Type idType, Type exprType) {   // eqtype - совместимость в присваивании
    return idType == exprType || (idType == T_FLOAT && exprType == T_INT);
}

// ---------------------------------------------------------------------
// Прототипы процедур разбора нетерминалов
// ---------------------------------------------------------------------
void PROG();
void OPIS();
void parseDeclGroup();
void OPER();
void COMPOUND();
Type ASSIGN();
void IFSTMT();
void FORSTMT();
void WHILESTMT();
void READSTMT();
void WRITESTMT();
Type EXPR();
Type OPERAND();
Type TERM();
Type FACTOR();

// ---------------------------------------------------------------------
// <выражение> ::= <операнд> {(<>|=|<|<=|>|>=) <операнд>}
// ---------------------------------------------------------------------
Type EXPR() {
    Type t1 = OPERAND();
    skipNL();
    static const std::vector<string> cmp = {"<>","=","<","<=",">",">="};
    while (cur().n == CAT_DELIM && find(cmp.begin(), cmp.end(), TL[cur().k]) != cmp.end()) {
        string op = TL[cur().k];
        gl(); skipNL();
        Type t2 = OPERAND();
        t1 = gettype(op, t1, t2);
        skipNL();
    }
    return t1;
}

// <операнд> ::= <слагаемое> {(+|-|or) <слагаемое>}
Type OPERAND() {
    Type t1 = TERM();
    while (curIsDelim("+") || curIsDelim("-") || curIsKW("or")) {
        string op = curIsKW("or") ? "or" : TL[cur().k];
        gl(); skipNL();
        Type t2 = TERM();
        t1 = gettype(op, t1, t2);
        skipNL();
    }
    return t1;
}

// <слагаемое> ::= <множитель> {(*|/|and) <множитель>}
Type TERM() {
    Type t1 = FACTOR();
    while (curIsDelim("*") || curIsDelim("/") || curIsKW("and")) {
        string op = curIsKW("and") ? "and" : TL[cur().k];
        gl(); skipNL();
        Type t2 = FACTOR();
        t1 = gettype(op, t1, t2);
        skipNL();
    }
    return t1;
}

// <множитель> ::= id | число | true|false | not <множитель> | "(" <выражение> ")"
Type FACTOR() {
    skipNL();
    if (curIsKW("not")) { gl(); skipNL(); Type t = FACTOR(); return checknot(t); }
    if (curIsDelim("(")) {
        gl(); skipNL();
        Type t = EXPR();
        skipNL();
        if (!curIsDelim(")")) synError(77);
        gl();
        return t;
    }
    if (curIsKW("true") || curIsKW("false")) { gl(); return T_BOOL; }
    if (NUM()) { Type t = TN[cur().k].isFloat ? T_FLOAT : T_INT; gl(); return t; }
    if (ID())  { Type t = useVar(); gl(); return t; }
    synError(41);
}

// <присваивания> ::= id as <выражение>
Type ASSIGN() {
    if (!ID()) synError(40);
    Type idType = useVar();
    gl();
    expectKW("as", 30);
    skipNL();
    Type et = EXPR();
    if (!eqtype(idType, et)) semError(73);
    return idType;
}

// <условный> ::= if <выражение> then <оператор> [else <оператор>]
void IFSTMT() {
    gl(); skipNL();
    Type t = EXPR();
    if (t != T_BOOL) semError(74);
    expectKW("then", 30);
    OPER();
    skipNL();
    if (curIsKW("else")) { gl(); OPER(); }
}

// <фиксированного_цикла> ::= for <присваивания> to <выражение> do <оператор>
void FORSTMT() {
    gl(); skipNL();
    if (!ID()) synError(40);
    Type idType = useVar();
    if (idType != T_INT) semError(75);
    gl();
    expectKW("as", 30);
    skipNL();
    Type et = EXPR();
    if (!eqtype(idType, et)) semError(73);
    expectKW("to", 30);
    skipNL();
    Type bt = EXPR();
    if (!isNumeric(bt)) semError(70);
    expectKW("do", 30);
    OPER();
}

// <условного_цикла> ::= while <выражение> do <оператор>
void WHILESTMT() {
    gl(); skipNL();
    Type t = EXPR();
    if (t != T_BOOL) semError(74);
    expectKW("do", 30);
    OPER();
}

// <ввода> ::= read "(" id {, id} ")"
void READSTMT() {
    gl(); skipNL();
    expectDelim("(", 77);
    while (true) {
        skipNL();
        if (!ID()) synError(40);
        useVar();
        gl(); skipNL();
        if (curIsDelim(",")) { gl(); continue; }
        break;
    }
    expectDelim(")", 77);
}

// <вывода> ::= write "(" <выражение> {, <выражение>} ")"
void WRITESTMT() {
    gl(); skipNL();
    expectDelim("(", 77);
    while (true) {
        skipNL();
        EXPR();
        skipNL();
        if (curIsDelim(",")) { gl(); continue; }
        break;
    }
    expectDelim(")", 77);
}

// <составной> ::= "[" <оператор> {(":" | перевод_строки) <оператор>} "]"
void COMPOUND() {
    gl(); skipNL();           // съели '['
    OPER();
    skipNL();
    while (!curIsDelim("]")) {
        if (curIsDelim(":")) { gl(); skipNL(); }
        if (curIsDelim("]")) break;
        if (!startsOperator()) synError(67);
        OPER();
        skipNL();
    }
    if (!curIsDelim("]")) synError(67);
    gl();
}

// <оператор> ::= <составной> | <присваивания> | <условный>
//              | <фиксированного_цикла> | <условного_цикла> | <ввода> | <вывода>
void OPER() {
    skipNL();
    if (curIsDelim("["))      COMPOUND();
    else if (ID())             ASSIGN();
    else if (curIsKW("if"))    IFSTMT();
    else if (curIsKW("for"))   FORSTMT();
    else if (curIsKW("while")) WHILESTMT();
    else if (curIsKW("read"))  READSTMT();
    else if (curIsKW("write")) WRITESTMT();
    else synError(60);
}

// Одна группа описания: <тип> id {, id}
void parseDeclGroup() {
    Type t = curIsKW("int") ? T_INT : curIsKW("bool") ? T_BOOL : T_FLOAT;
    gl(); skipNL();
    while (true) {
        if (!ID()) synError(52);
        declareVar(t);
        gl(); skipNL();
        if (curIsDelim(",")) { gl(); skipNL(); continue; }
        break;
    }
}

// <описание> (расширено: одна или несколько групп через ";")
void OPIS() {
    skipNL();
    if (!curIsTypeKW()) synError(52);
    parseDeclGroup();
    skipNL();
    while (curIsDelim(";")) {
        size_t save = LP;
        gl(); skipNL();
        if (curIsTypeKW()) parseDeclGroup();
        else { LP = save; break; }
        skipNL();
    }
}

// <программа> ::= program var <описание> begin <оператор> {; <оператор>} end.
void PROG() {
    skipNL();
    if (!curIsKW("program")) synError(51);
    gl();
    expectKW("var", 51);
    OPIS();
    expectKW("begin", 51);
    OPER();
    skipNL();
    while (curIsDelim(";")) {
        gl(); skipNL();
        OPER();
        skipNL();
    }
    if (!curIsKW("end")) synError(51);
    gl();
    if (!curIsDelim(".")) synError(76);
    gl();
}

// =====================================================================
//                                main
// =====================================================================

int main(int argc, char** argv) {
    initIndexes();

    string filename = (argc > 1) ? argv[1] : "input.txt";
    ifstream in(filename, ios::binary);
    if (!in) {
        cerr << "Не удаётся открыть файл: " << filename << "\n";
        return 1;
    }
    SRC.assign((istreambuf_iterator<char>(in)), istreambuf_iterator<char>());

    ostringstream OUT;
    OUT << "Файл: " << filename << "\n\n";

    bool lexOk = true;
    AnalysisError lexErr{0,0,false};
    try {
        runLexer();
    } catch (AnalysisError& e) {
        lexOk = false;
        lexErr = e;
    }

    printTables(OUT);

    if (!lexOk) {
        OUT << "Лексический анализ: ОШИБКА\n";
        OUT << fmtErr(lexErr.code, lexErr.line) << "\n";
        cout << OUT.str();
        ofstream res("result.txt"); res << OUT.str();
        return 1;
    }
    OUT << "Лексический анализ: OK\n\n";

    try {
        LP = 0;
        PROG();
        OUT << "Синтаксический анализ: OK\n";
        OUT << "Семантический анализ: OK\n";
    } catch (AnalysisError& e) {
        if (e.semantic) {
            OUT << "Синтаксический анализ: OK\n";
            OUT << "Семантический анализ: ОШИБКА\n";
        } else {
            OUT << "Синтаксический анализ: ОШИБКА\n";
        }
        OUT << fmtErr(e.code, e.line) << "\n";
    }

    cout << OUT.str();
    ofstream res("result.txt");
    res << OUT.str();
    return 0;
}
