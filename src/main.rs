// lll (lean-like-language): um subconjunto do Lean 4, escrito em Rattle (dialeto Rust).
//
// Pipeline: léxico -> parser -> tipos -> terminação (recursão estrutural) e casamento exaustivo
// -> kernel que prova `decide`/`rfl` avaliando os dois lados -> compilação para IR com slots
// -> interpretador da IR.
//
// Uso: lll check ARQUIVO [--no-proofs]   (checa tudo, prova os teoremas, compila)
//      lll run ARQUIVO                   (checa, compila e executa `main`, sem provas)
//
// O subconjunto: `def` com parâmetros e equações (`| p, q => e`), `theorem nome : a = b := by
// decide [+kernel] | by rfl | rfl`, os tipos Nat, Bool, List T e IO Unit, `if`, `match`, `do` com
// `IO.println (toString e)`. Nat é u64 com overflow checado (o Lean usa precisão arbitrária).

use std::rc::Rc;

// ------------------------------------------------------------------------------------- léxico

#[derive(Clone, PartialEq)]
enum Tok {
    Ident(String),
    Num(u64),
    Sym(String),
    Eof,
}

#[derive(Clone)]
struct Token {
    tok: Tok,
    line: usize,
    col: usize,
    first: bool, // primeiro token da linha (o layout do Lean depende disso)
}

const SYMS: [&str; 28] = [
    ":=", "=>", "::", "->", "<=", ">=", "==", "!=", "&&", "||", "→", "≤", "≥", "(", ")", "[", "]",
    ",", ":", "|", "+", "-", "*", "/", "%", "<", ">", "=",
];

fn canon(s: &str) -> String {
    if s == "->" {
        "→".to_string()
    } else if s == "<=" {
        "≤".to_string()
    } else if s == ">=" {
        "≥".to_string()
    } else {
        s.to_string()
    }
}

fn starts_with_at(cs: &[char], i: usize, s: &str) -> bool {
    let mut j = i;
    for c in s.chars() {
        if j >= cs.len() || cs[j] != c {
            return false;
        }
        j += 1;
    }
    true
}

fn lex(src: &str) -> Result<Vec<Token>, String> {
    let cs: Vec<char> = src.chars().collect();
    let mut out: Vec<Token> = Vec::new();
    let mut i = 0;
    let mut line = 1;
    let mut col = 0;
    let mut first = true;
    while i < cs.len() {
        let c = cs[i];
        if c == '\n' {
            i += 1;
            line += 1;
            col = 0;
            first = true;
            continue;
        }
        if c.is_whitespace() {
            i += 1;
            col += 1;
            continue;
        }
        if c == '-' && i + 1 < cs.len() && cs[i + 1] == '-' {
            while i < cs.len() && cs[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if c == '/' && i + 1 < cs.len() && cs[i + 1] == '-' {
            let mut depth = 0;
            loop {
                if i + 1 >= cs.len() {
                    return Err(format!("linha {}: comentário sem fim", line));
                }
                if cs[i] == '/' && cs[i + 1] == '-' {
                    depth += 1;
                    i += 2;
                    col += 2;
                } else if cs[i] == '-' && cs[i + 1] == '/' {
                    depth -= 1;
                    i += 2;
                    col += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    if cs[i] == '\n' {
                        line += 1;
                        col = 0;
                        first = true;
                    } else {
                        col += 1;
                    }
                    i += 1;
                }
            }
            continue;
        }
        let start = col;
        let tok = if c.is_ascii_digit() {
            let mut n: u64 = 0;
            while i < cs.len() && cs[i].is_ascii_digit() {
                let d = (cs[i] as u32 - '0' as u32) as u64;
                n = match n.checked_mul(10) {
                    Some(m) => match m.checked_add(d) {
                        Some(r) => r,
                        None => return Err(format!("linha {}: número grande demais", line)),
                    },
                    None => return Err(format!("linha {}: número grande demais", line)),
                };
                i += 1;
                col += 1;
            }
            Tok::Num(n)
        } else if c.is_alphabetic() || c == '_' {
            let mut s = String::new();
            while i < cs.len()
                && (cs[i].is_alphanumeric() || cs[i] == '_' || cs[i] == '.' || cs[i] == '\'')
            {
                s.push(cs[i]);
                i += 1;
                col += 1;
            }
            Tok::Ident(s)
        } else {
            let mut found = String::new();
            for s in SYMS {
                if starts_with_at(&cs, i, s) {
                    found = s.to_string();
                    break;
                }
            }
            if found.is_empty() {
                return Err(format!("linha {}:{}: caractere inesperado '{}'", line, col + 1, c));
            }
            let n = found.chars().count();
            i += n;
            col += n;
            Tok::Sym(canon(found.as_str()))
        };
        out.push(Token { tok, line, col: start, first });
        first = false;
    }
    out.push(Token { tok: Tok::Eof, line: line + 1, col: 0, first: true });
    Ok(out)
}

// ---------------------------------------------------------------------------------------- AST

#[derive(Clone, Copy, PartialEq)]
enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Le,
    Lt,
    Ge,
    Gt,
    Eq,
    Ne,
    And,
    Or,
    PropEq, // o `=` do enunciado de um teorema
}

#[derive(Clone, PartialEq)]
enum Ty {
    Nat,
    Bool,
    List(Box<Ty>),
    Arrow(Box<Ty>, Box<Ty>),
    Io,
    Str,
}

enum Pat {
    Wild,
    Var(String),
    Num(u64),
    Succ(String, u64), // `n + k`; o nome pode ser "_"
    Nil,
    Cons(Box<Pat>, Box<Pat>),
    Bool(bool),
}

enum Expr {
    Num(u64),
    Bool(bool),
    Nil,
    Cons(Box<Expr>, Box<Expr>),
    App(String, Vec<Expr>), // variável local, função global ou primitiva
    Bin(Op, Box<Expr>, Box<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Match(Vec<Expr>, Vec<Arm>),
    Do(Vec<Expr>),
}

struct Arm {
    pats: Vec<Pat>,
    body: Expr,
}

struct Func {
    name: String,
    params: Vec<(String, Ty)>,
    ret: Ty,
    body: Expr,
    line: usize,
}

struct Thm {
    name: String,
    lhs: Expr,
    rhs: Expr,
    line: usize,
}

struct Program {
    funcs: Vec<Func>,
    thms: Vec<Thm>,
}

// ------------------------------------------------------------------------------------- parser

fn is_keyword(s: &str) -> bool {
    s == "def"
        || s == "theorem"
        || s == "by"
        || s == "if"
        || s == "then"
        || s == "else"
        || s == "match"
        || s == "with"
        || s == "do"
}

// (operador, precedência, associa à direita); `None` é o `::`.
fn binop(s: &str) -> Option<(Option<Op>, u32, bool)> {
    if s == "||" {
        Some((Some(Op::Or), 30, true))
    } else if s == "&&" {
        Some((Some(Op::And), 35, true))
    } else if s == "==" {
        Some((Some(Op::Eq), 50, false))
    } else if s == "!=" {
        Some((Some(Op::Ne), 50, false))
    } else if s == "<" {
        Some((Some(Op::Lt), 50, false))
    } else if s == "≤" {
        Some((Some(Op::Le), 50, false))
    } else if s == ">" {
        Some((Some(Op::Gt), 50, false))
    } else if s == "≥" {
        Some((Some(Op::Ge), 50, false))
    } else if s == "=" {
        Some((Some(Op::PropEq), 50, false))
    } else if s == "::" {
        Some((None, 67, true))
    } else if s == "+" {
        Some((Some(Op::Add), 65, false))
    } else if s == "-" {
        Some((Some(Op::Sub), 65, false))
    } else if s == "*" {
        Some((Some(Op::Mul), 70, false))
    } else if s == "/" {
        Some((Some(Op::Div), 70, false))
    } else if s == "%" {
        Some((Some(Op::Mod), 70, false))
    } else {
        None
    }
}

struct Parser {
    toks: Vec<Token>,
    pos: usize,
    stop_col: i64, // um token que abre linha numa coluna <= esta encerra a expressão
}

impl Parser {
    fn cur(&self) -> &Token {
        &self.toks[self.pos]
    }

    fn bump(&mut self) -> Token {
        let t = self.toks[self.pos].clone();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        t
    }

    fn fail<T>(&self, msg: &str) -> Result<T, String> {
        let t = self.cur();
        Err(format!("linha {}:{}: {}", t.line, t.col + 1, msg))
    }

    fn is_sym(&self, s: &str) -> bool {
        match &self.cur().tok {
            Tok::Sym(x) => x.as_str() == s,
            _ => false,
        }
    }

    fn is_word(&self, w: &str) -> bool {
        match &self.cur().tok {
            Tok::Ident(x) => x.as_str() == w,
            _ => false,
        }
    }

    fn expect_sym(&mut self, s: &str) -> Result<(), String> {
        if self.is_sym(s) {
            self.bump();
            Ok(())
        } else {
            self.fail(&format!("esperava `{}`", s))
        }
    }

    fn expect_word(&mut self, w: &str) -> Result<(), String> {
        if self.is_word(w) {
            self.bump();
            Ok(())
        } else {
            self.fail(&format!("esperava `{}`", w))
        }
    }

    fn ident(&mut self) -> Result<String, String> {
        let name = match &self.cur().tok {
            Tok::Ident(s) => s.clone(),
            _ => String::new(),
        };
        if name.is_empty() || is_keyword(name.as_str()) {
            return self.fail("esperava um nome");
        }
        self.bump();
        Ok(name)
    }

    fn at_stop(&self) -> bool {
        let t = self.cur();
        t.tok == Tok::Eof || (t.first && (t.col as i64) <= self.stop_col)
    }

    fn program(&mut self) -> Result<Program, String> {
        let mut funcs = Vec::new();
        let mut thms = Vec::new();
        while self.cur().tok != Tok::Eof {
            let line = self.cur().line;
            if self.is_word("def") {
                self.bump();
                funcs.push(self.def(line)?);
            } else if self.is_word("theorem") {
                self.bump();
                thms.push(self.theorem(line)?);
            } else {
                return self.fail("esperava `def` ou `theorem`");
            }
        }
        Ok(Program { funcs, thms })
    }

    fn def(&mut self, line: usize) -> Result<Func, String> {
        let name = self.ident()?;
        let mut params: Vec<(String, Ty)> = Vec::new();
        while self.is_sym("(") {
            self.bump();
            let mut names = Vec::new();
            while !self.is_sym(":") {
                names.push(self.ident()?);
            }
            self.bump();
            let ty = self.ty()?;
            self.expect_sym(")")?;
            for n in names {
                params.push((n, ty.clone()));
            }
        }
        self.expect_sym(":")?;
        let ty = self.ty()?;
        if self.is_sym(":=") {
            self.bump();
            let body = self.expr()?;
            return Ok(Func { name, params, ret: ty, body, line });
        }
        // Equações: cada padrão casa um argumento do tipo flecha, que vira o parâmetro `#k`.
        let arms = self.arms()?;
        let mut ret = ty;
        let mut scruts = Vec::new();
        let mut k = 0;
        while k < arms[0].pats.len() {
            let (a, b) = match ret {
                Ty::Arrow(a, b) => (a, b),
                _ => return Err(format!("linha {}: `{}` tem mais padrões que argumentos", line, name)),
            };
            let v = format!("#{}", k);
            params.push((v.clone(), *a));
            scruts.push(Expr::App(v, Vec::new()));
            ret = *b;
            k += 1;
        }
        Ok(Func { name, params, ret, body: Expr::Match(scruts, arms), line })
    }

    fn theorem(&mut self, line: usize) -> Result<Thm, String> {
        let name = self.ident()?;
        self.expect_sym(":")?;
        let stmt = self.expr()?;
        self.expect_sym(":=")?;
        if self.is_word("by") {
            self.bump();
            if self.is_word("decide") {
                self.bump();
                if self.is_sym("+") {
                    self.bump();
                    self.expect_word("kernel")?;
                }
            } else {
                self.expect_word("rfl")?;
            }
        } else {
            self.expect_word("rfl")?;
        }
        match stmt {
            Expr::Bin(Op::PropEq, l, r) => Ok(Thm { name, lhs: *l, rhs: *r, line }),
            _ => Err(format!("linha {}: o enunciado de `{}` precisa ser uma igualdade", line, name)),
        }
    }

    fn arms(&mut self) -> Result<Vec<Arm>, String> {
        let mut arms: Vec<Arm> = Vec::new();
        while self.is_sym("|") && !self.at_stop() {
            self.bump();
            let mut pats = vec![self.pat()?];
            while self.is_sym(",") {
                self.bump();
                pats.push(self.pat()?);
            }
            self.expect_sym("=>")?;
            let body = self.expr()?;
            if !arms.is_empty() && arms[0].pats.len() != pats.len() {
                return self.fail("as equações têm números diferentes de padrões");
            }
            arms.push(Arm { pats, body });
        }
        if arms.is_empty() {
            return self.fail("esperava `:=` ou `|`");
        }
        Ok(arms)
    }

    fn ty(&mut self) -> Result<Ty, String> {
        let a = self.ty_atom()?;
        if self.is_sym("→") {
            self.bump();
            let b = self.ty()?;
            return Ok(Ty::Arrow(Box::new(a), Box::new(b)));
        }
        Ok(a)
    }

    fn ty_atom(&mut self) -> Result<Ty, String> {
        if self.is_sym("(") {
            self.bump();
            let t = self.ty()?;
            self.expect_sym(")")?;
            return Ok(t);
        }
        let n = self.ident()?;
        if n.as_str() == "Nat" {
            Ok(Ty::Nat)
        } else if n.as_str() == "Bool" {
            Ok(Ty::Bool)
        } else if n.as_str() == "List" {
            let e = self.ty_atom()?;
            Ok(Ty::List(Box::new(e)))
        } else if n.as_str() == "IO" {
            self.expect_word("Unit")?;
            Ok(Ty::Io)
        } else {
            self.fail(&format!("tipo desconhecido `{}`", n))
        }
    }

    fn expr(&mut self) -> Result<Expr, String> {
        self.binary(0)
    }

    fn binary(&mut self, min: u32) -> Result<Expr, String> {
        let mut lhs = self.prefix()?;
        loop {
            if self.at_stop() {
                break;
            }
            let found = match &self.cur().tok {
                Tok::Sym(s) => binop(s.as_str()),
                _ => None,
            };
            let (op, prec, right) = match found {
                Some(x) => x,
                None => break,
            };
            if prec < min {
                break;
            }
            self.bump();
            let rhs = self.binary(if right { prec } else { prec + 1 })?;
            lhs = match op {
                None => Expr::Cons(Box::new(lhs), Box::new(rhs)),
                Some(o) => Expr::Bin(o, Box::new(lhs), Box::new(rhs)),
            };
        }
        Ok(lhs)
    }

    fn prefix(&mut self) -> Result<Expr, String> {
        if self.is_word("if") {
            self.bump();
            let c = self.expr()?;
            self.expect_word("then")?;
            let t = self.expr()?;
            self.expect_word("else")?;
            let e = self.expr()?;
            return Ok(Expr::If(Box::new(c), Box::new(t), Box::new(e)));
        }
        if self.is_word("match") {
            self.bump();
            let mut scruts = vec![self.expr()?];
            while self.is_sym(",") {
                self.bump();
                scruts.push(self.expr()?);
            }
            self.expect_word("with")?;
            let arms = self.arms()?;
            return Ok(Expr::Match(scruts, arms));
        }
        if self.is_word("do") {
            self.bump();
            let col = self.cur().col;
            let saved = self.stop_col;
            self.stop_col = col as i64;
            let mut stmts = Vec::new();
            loop {
                stmts.push(self.expr()?);
                let t = self.cur();
                if t.tok == Tok::Eof || !t.first || t.col != col {
                    break;
                }
            }
            self.stop_col = saved;
            return Ok(Expr::Do(stmts));
        }
        self.app()
    }

    fn starts_atom(&self) -> bool {
        match &self.cur().tok {
            Tok::Ident(s) => !is_keyword(s.as_str()),
            Tok::Num(_) => true,
            Tok::Sym(s) => s.as_str() == "(" || s.as_str() == "[",
            Tok::Eof => false,
        }
    }

    fn app(&mut self) -> Result<Expr, String> {
        let head = match &self.cur().tok {
            Tok::Ident(s) => {
                if is_keyword(s.as_str()) || s.as_str() == "true" || s.as_str() == "false" {
                    String::new()
                } else {
                    s.clone()
                }
            }
            _ => String::new(),
        };
        if head.is_empty() {
            return self.atom();
        }
        self.bump();
        let mut args = Vec::new();
        while !self.at_stop() && self.starts_atom() {
            args.push(self.atom()?);
        }
        Ok(Expr::App(head, args))
    }

    fn atom(&mut self) -> Result<Expr, String> {
        let t = self.bump();
        let here = format!("linha {}:{}", t.line, t.col + 1);
        match t.tok {
            Tok::Num(n) => Ok(Expr::Num(n)),
            Tok::Ident(s) => {
                if s.as_str() == "true" {
                    Ok(Expr::Bool(true))
                } else if s.as_str() == "false" {
                    Ok(Expr::Bool(false))
                } else if is_keyword(s.as_str()) {
                    Err(format!("{}: `{}` inesperado", here, s))
                } else {
                    Ok(Expr::App(s, Vec::new()))
                }
            }
            Tok::Sym(s) => {
                let saved = self.stop_col;
                self.stop_col = -1;
                let result = if s.as_str() == "(" {
                    let e = self.expr()?;
                    self.expect_sym(")")?;
                    e
                } else if s.as_str() == "[" {
                    let mut items = Vec::new();
                    if !self.is_sym("]") {
                        items.push(self.expr()?);
                        while self.is_sym(",") {
                            self.bump();
                            items.push(self.expr()?);
                        }
                    }
                    self.expect_sym("]")?;
                    let mut e = Expr::Nil;
                    while let Some(x) = items.pop() {
                        e = Expr::Cons(Box::new(x), Box::new(e));
                    }
                    e
                } else {
                    return Err(format!("{}: `{}` inesperado", here, s));
                };
                self.stop_col = saved;
                Ok(result)
            }
            Tok::Eof => Err(format!("{}: fim de arquivo inesperado", here)),
        }
    }

    fn pat(&mut self) -> Result<Pat, String> {
        let p = self.pat_atom()?;
        if self.is_sym("::") {
            self.bump();
            let t = self.pat()?;
            return Ok(Pat::Cons(Box::new(p), Box::new(t)));
        }
        if self.is_sym("+") {
            let v = match p {
                Pat::Var(v) => v,
                Pat::Wild => "_".to_string(),
                _ => return self.fail("`+` num padrão só vem depois de um nome"),
            };
            self.bump();
            let k = match self.cur().tok {
                Tok::Num(k) => k,
                _ => 0,
            };
            if k == 0 {
                return self.fail("esperava um número positivo depois de `+`");
            }
            self.bump();
            return Ok(Pat::Succ(v, k));
        }
        Ok(p)
    }

    fn pat_atom(&mut self) -> Result<Pat, String> {
        let t = self.bump();
        let here = format!("linha {}:{}", t.line, t.col + 1);
        match t.tok {
            Tok::Num(n) => Ok(Pat::Num(n)),
            Tok::Ident(s) => {
                if s.as_str() == "_" {
                    Ok(Pat::Wild)
                } else if s.as_str() == "true" {
                    Ok(Pat::Bool(true))
                } else if s.as_str() == "false" {
                    Ok(Pat::Bool(false))
                } else if is_keyword(s.as_str()) {
                    Err(format!("{}: `{}` inesperado num padrão", here, s))
                } else {
                    Ok(Pat::Var(s))
                }
            }
            Tok::Sym(s) => {
                if s.as_str() == "(" {
                    let p = self.pat()?;
                    self.expect_sym(")")?;
                    Ok(p)
                } else if s.as_str() == "[" {
                    let mut items = Vec::new();
                    if !self.is_sym("]") {
                        items.push(self.pat()?);
                        while self.is_sym(",") {
                            self.bump();
                            items.push(self.pat()?);
                        }
                    }
                    self.expect_sym("]")?;
                    let mut p = Pat::Nil;
                    while let Some(x) = items.pop() {
                        p = Pat::Cons(Box::new(x), Box::new(p));
                    }
                    Ok(p)
                } else {
                    Err(format!("{}: `{}` inesperado num padrão", here, s))
                }
            }
            Tok::Eof => Err(format!("{}: fim de arquivo inesperado", here)),
        }
    }
}

// -------------------------------------------------------------------------------------- tipos

fn show_ty(t: &Ty) -> String {
    match t {
        Ty::Nat => "Nat".to_string(),
        Ty::Bool => "Bool".to_string(),
        Ty::List(e) => format!("List ({})", show_ty(e)),
        Ty::Arrow(a, b) => format!("{} → {}", show_ty(a), show_ty(b)),
        Ty::Io => "IO Unit".to_string(),
        Ty::Str => "String".to_string(),
    }
}

fn is_eq_ty(t: &Ty) -> bool {
    match t {
        Ty::Nat => true,
        Ty::Bool => true,
        Ty::List(e) => is_eq_ty(e),
        _ => false,
    }
}

struct Checker<'a> {
    funcs: &'a [Func],
    visible: usize, // só as funções declaradas antes (e a própria, para recursão)
}

impl<'a> Checker<'a> {
    fn lookup(&self, name: &str) -> Option<&'a Func> {
        let funcs = self.funcs;
        let mut i = self.visible;
        while i > 0 {
            i -= 1;
            if funcs[i].name.as_str() == name {
                return Some(&funcs[i]);
            }
        }
        None
    }

    fn check(&self, e: &Expr, locals: &mut Vec<(String, Ty)>, want: Option<&Ty>) -> Result<Ty, String> {
        let got = self.infer(e, locals, want)?;
        if let Some(w) = want {
            if *w != got {
                return Err(format!("esperava {}, mas a expressão tem tipo {}", show_ty(w), show_ty(&got)));
            }
        }
        Ok(got)
    }

    fn infer(&self, e: &Expr, locals: &mut Vec<(String, Ty)>, want: Option<&Ty>) -> Result<Ty, String> {
        match e {
            Expr::Num(_) => Ok(Ty::Nat),
            Expr::Bool(_) => Ok(Ty::Bool),
            Expr::Nil => match want {
                Some(Ty::List(t)) => Ok(Ty::List(t.clone())),
                _ => Err("não sei o tipo de `[]` aqui".to_string()),
            },
            Expr::Cons(h, t) => {
                let elem = match want {
                    Some(Ty::List(x)) => self.check(h, locals, Some(x))?,
                    _ => self.check(h, locals, None)?,
                };
                let lt = Ty::List(Box::new(elem));
                self.check(t, locals, Some(&lt))?;
                Ok(lt)
            }
            Expr::App(name, args) => self.app(name.as_str(), args, locals),
            Expr::Bin(op, a, b) => match op {
                Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod => {
                    self.check(a, locals, Some(&Ty::Nat))?;
                    self.check(b, locals, Some(&Ty::Nat))?;
                    Ok(Ty::Nat)
                }
                Op::Le | Op::Lt | Op::Ge | Op::Gt => {
                    self.check(a, locals, Some(&Ty::Nat))?;
                    self.check(b, locals, Some(&Ty::Nat))?;
                    Ok(Ty::Bool)
                }
                Op::And | Op::Or => {
                    self.check(a, locals, Some(&Ty::Bool))?;
                    self.check(b, locals, Some(&Ty::Bool))?;
                    Ok(Ty::Bool)
                }
                Op::Eq | Op::Ne => {
                    let ta = self.check(a, locals, None)?;
                    self.check(b, locals, Some(&ta))?;
                    if !is_eq_ty(&ta) {
                        return Err(format!("`==` não está definido para {}", show_ty(&ta)));
                    }
                    Ok(Ty::Bool)
                }
                Op::PropEq => Err("`=` só pode aparecer no enunciado de um teorema".to_string()),
            },
            Expr::If(c, t, f) => {
                self.check(c, locals, Some(&Ty::Bool))?;
                let tt = self.check(t, locals, want)?;
                self.check(f, locals, Some(&tt))?;
                Ok(tt)
            }
            Expr::Match(scruts, arms) => {
                let mut tys = Vec::new();
                for s in scruts {
                    tys.push(self.check(s, locals, None)?);
                }
                let mut result: Option<Ty> = match want {
                    Some(w) => Some(w.clone()),
                    None => None,
                };
                for arm in arms {
                    if arm.pats.len() != tys.len() {
                        return Err("número de padrões diferente do número de argumentos".to_string());
                    }
                    let mark = locals.len();
                    let mut k = 0;
                    while k < tys.len() {
                        bind_pat(&arm.pats[k], &tys[k], locals)?;
                        k += 1;
                    }
                    let t = self.check(&arm.body, locals, result.as_ref())?;
                    locals.truncate(mark);
                    result = Some(t);
                }
                match result {
                    Some(t) => Ok(t),
                    None => Err("`match` sem casos".to_string()),
                }
            }
            Expr::Do(stmts) => {
                for s in stmts {
                    self.check(s, locals, Some(&Ty::Io))?;
                }
                Ok(Ty::Io)
            }
        }
    }

    fn app(&self, name: &str, args: &[Expr], locals: &mut Vec<(String, Ty)>) -> Result<Ty, String> {
        let mut i = locals.len();
        while i > 0 {
            i -= 1;
            if locals[i].0.as_str() == name {
                if !args.is_empty() {
                    return Err(format!("`{}` é uma variável e não pode ser aplicada", name));
                }
                return Ok(locals[i].1.clone());
            }
        }
        if name == "toString" || name == "IO.println" {
            if args.len() != 1 {
                return Err(format!("`{}` recebe um argumento", name));
            }
            if name == "IO.println" {
                self.check(&args[0], locals, Some(&Ty::Str))?;
                return Ok(Ty::Io);
            }
            let t = self.check(&args[0], locals, None)?;
            if !is_eq_ty(&t) {
                return Err(format!("`toString` não aceita {}", show_ty(&t)));
            }
            return Ok(Ty::Str);
        }
        match self.lookup(name) {
            Some(f) => {
                if f.params.len() != args.len() {
                    return Err(format!(
                        "`{}` espera {} argumentos e recebeu {} (aplicação parcial não é suportada)",
                        name,
                        f.params.len(),
                        args.len()
                    ));
                }
                let mut k = 0;
                while k < args.len() {
                    self.check(&args[k], locals, Some(&f.params[k].1))?;
                    k += 1;
                }
                Ok(f.ret.clone())
            }
            None => Err(format!("nome desconhecido `{}`", name)),
        }
    }
}

fn bind_pat(p: &Pat, ty: &Ty, locals: &mut Vec<(String, Ty)>) -> Result<(), String> {
    match p {
        Pat::Wild => Ok(()),
        Pat::Var(v) => {
            locals.push((v.clone(), ty.clone()));
            Ok(())
        }
        Pat::Num(_) => expect_ty(ty, &Ty::Nat),
        Pat::Succ(v, _) => {
            expect_ty(ty, &Ty::Nat)?;
            if v.as_str() != "_" {
                locals.push((v.clone(), Ty::Nat));
            }
            Ok(())
        }
        Pat::Nil => match ty {
            Ty::List(_) => Ok(()),
            _ => Err(format!("o padrão `[]` não casa com {}", show_ty(ty))),
        },
        Pat::Cons(h, t) => match ty {
            Ty::List(e) => {
                bind_pat(h, e, locals)?;
                bind_pat(t, ty, locals)
            }
            _ => Err(format!("o padrão `::` não casa com {}", show_ty(ty))),
        },
        Pat::Bool(_) => expect_ty(ty, &Ty::Bool),
    }
}

fn expect_ty(got: &Ty, want: &Ty) -> Result<(), String> {
    if got == want {
        Ok(())
    } else {
        Err(format!("o padrão espera {}, mas o valor tem tipo {}", show_ty(want), show_ty(got)))
    }
}

// ------------------------------------------------------- casamento exaustivo (algoritmo de Maranget)

const ZERO: u8 = 0;
const SUCC: u8 = 1;
const NIL: u8 = 2;
const CONS: u8 = 3;
const FALSE: u8 = 4;
const TRUE: u8 = 5;

#[derive(Clone)]
enum CPat {
    Any,
    Con(u8, Vec<CPat>),
}

fn arity(c: u8) -> usize {
    if c == SUCC {
        1
    } else if c == CONS {
        2
    } else {
        0
    }
}

fn family(c: u8) -> [u8; 2] {
    if c == ZERO || c == SUCC {
        [ZERO, SUCC]
    } else if c == NIL || c == CONS {
        [NIL, CONS]
    } else {
        [FALSE, TRUE]
    }
}

fn to_cpat(p: &Pat) -> CPat {
    match p {
        Pat::Wild => CPat::Any,
        Pat::Var(_) => CPat::Any,
        Pat::Num(k) => succs(*k, CPat::Con(ZERO, Vec::new())),
        Pat::Succ(_, k) => succs(*k, CPat::Any),
        Pat::Nil => CPat::Con(NIL, Vec::new()),
        Pat::Cons(h, t) => CPat::Con(CONS, vec![to_cpat(h), to_cpat(t)]),
        Pat::Bool(b) => CPat::Con(if *b { TRUE } else { FALSE }, Vec::new()),
    }
}

fn succs(k: u64, inner: CPat) -> CPat {
    let mut p = inner;
    let mut i = 0;
    while i < k {
        p = CPat::Con(SUCC, vec![p]);
        i += 1;
    }
    p
}

fn specialize(rows: &[Vec<CPat>], c: u8) -> Vec<Vec<CPat>> {
    let mut out = Vec::new();
    for row in rows {
        let mut next: Vec<CPat> = Vec::new();
        let keep = match &row[0] {
            CPat::Con(d, args) => {
                if *d == c {
                    for a in args {
                        next.push(a.clone());
                    }
                    true
                } else {
                    false
                }
            }
            CPat::Any => {
                let mut i = 0;
                while i < arity(c) {
                    next.push(CPat::Any);
                    i += 1;
                }
                true
            }
        };
        if keep {
            let mut j = 1;
            while j < row.len() {
                next.push(row[j].clone());
                j += 1;
            }
            out.push(next);
        }
    }
    out
}

fn default_rows(rows: &[Vec<CPat>]) -> Vec<Vec<CPat>> {
    let mut out = Vec::new();
    for row in rows {
        if let CPat::Any = &row[0] {
            let mut next = Vec::new();
            let mut j = 1;
            while j < row.len() {
                next.push(row[j].clone());
                j += 1;
            }
            out.push(next);
        }
    }
    out
}

// Um vetor de `n` curingas é útil (casa algo que nenhuma linha casa)?
fn useful_any(rows: &[Vec<CPat>], n: usize) -> bool {
    if n == 0 {
        return rows.is_empty();
    }
    let mut heads: Vec<u8> = Vec::new();
    for row in rows {
        if let CPat::Con(c, _) = &row[0] {
            if !heads.contains(c) {
                heads.push(*c);
            }
        }
    }
    if heads.is_empty() {
        return useful_any(&default_rows(rows), n - 1);
    }
    let fam = family(heads[0]);
    if heads.contains(&fam[0]) && heads.contains(&fam[1]) {
        for c in fam {
            if useful_any(&specialize(rows, c), n - 1 + arity(c)) {
                return true;
            }
        }
        false
    } else {
        useful_any(&default_rows(rows), n - 1)
    }
}

fn check_exhaustive(e: &Expr) -> Result<(), String> {
    match e {
        Expr::Cons(a, b) => {
            check_exhaustive(a)?;
            check_exhaustive(b)
        }
        Expr::Bin(_, a, b) => {
            check_exhaustive(a)?;
            check_exhaustive(b)
        }
        Expr::If(c, t, f) => {
            check_exhaustive(c)?;
            check_exhaustive(t)?;
            check_exhaustive(f)
        }
        Expr::App(_, args) => {
            for a in args {
                check_exhaustive(a)?;
            }
            Ok(())
        }
        Expr::Do(stmts) => {
            for s in stmts {
                check_exhaustive(s)?;
            }
            Ok(())
        }
        Expr::Match(scruts, arms) => {
            for s in scruts {
                check_exhaustive(s)?;
            }
            let mut rows = Vec::new();
            for arm in arms {
                let mut row = Vec::new();
                for p in &arm.pats {
                    row.push(to_cpat(p));
                }
                rows.push(row);
                check_exhaustive(&arm.body)?;
            }
            if useful_any(&rows, scruts.len()) {
                return Err("o casamento de padrões não é exaustivo".to_string());
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

// ------------------------------------------------------------ terminação (recursão estrutural)

// `var` é menor que o parâmetro `param` por `by` construtores. `param == NONE`: sem relação.
struct Sz {
    var: String,
    param: usize,
    by: u64,
}

const NONE: usize = usize::MAX;

fn find_sz(sz: &[Sz], v: &str) -> Option<(usize, u64)> {
    let mut i = sz.len();
    while i > 0 {
        i -= 1;
        if sz[i].var.as_str() == v {
            return Some((sz[i].param, sz[i].by));
        }
    }
    None
}

fn shadow(p: &Pat, sz: &mut Vec<Sz>) {
    match p {
        Pat::Var(v) => sz.push(Sz { var: v.clone(), param: NONE, by: 0 }),
        Pat::Succ(v, _) => sz.push(Sz { var: v.clone(), param: NONE, by: 0 }),
        Pat::Cons(h, t) => {
            shadow(h, sz);
            shadow(t, sz);
        }
        _ => {}
    }
}

fn smaller(p: &Pat, param: usize, by: u64, sz: &mut Vec<Sz>) {
    match p {
        Pat::Var(v) => sz.push(Sz { var: v.clone(), param, by }),
        Pat::Succ(v, k) => sz.push(Sz { var: v.clone(), param, by: by + *k }),
        Pat::Cons(_, t) => smaller(t, param, by + 1, sz),
        _ => {}
    }
}

fn decreases(arg: &Expr, k: usize, sz: &[Sz]) -> bool {
    match arg {
        Expr::App(v, a) => {
            if !a.is_empty() {
                return false;
            }
            match find_sz(sz, v.as_str()) {
                Some((p, by)) => p == k && by >= 1,
                None => false,
            }
        }
        Expr::Bin(Op::Add, x, c) => match (&**x, &**c) {
            (Expr::App(v, a), Expr::Num(c)) => {
                if !a.is_empty() {
                    return false;
                }
                match find_sz(sz, v.as_str()) {
                    Some((p, by)) => p == k && by > *c,
                    None => false,
                }
            }
            _ => false,
        },
        _ => false,
    }
}

fn term_walk(e: &Expr, f: &Func, sz: &mut Vec<Sz>, calls: &mut Vec<Vec<bool>>) {
    match e {
        Expr::App(name, args) => {
            for a in args {
                term_walk(a, f, sz, calls);
            }
            if name.as_str() == f.name.as_str() && find_sz(sz, name.as_str()).is_none() {
                let mut dec = Vec::new();
                let mut k = 0;
                while k < args.len() {
                    dec.push(decreases(&args[k], k, sz));
                    k += 1;
                }
                calls.push(dec);
            }
        }
        Expr::Match(scruts, arms) => {
            for s in scruts {
                term_walk(s, f, sz, calls);
            }
            for arm in arms {
                let mark = sz.len();
                for p in &arm.pats {
                    shadow(p, sz);
                }
                let mut k = 0;
                while k < scruts.len() {
                    let rel = match &scruts[k] {
                        Expr::App(x, a) => {
                            if a.is_empty() {
                                find_sz(&sz[..mark], x.as_str())
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some((param, by)) = rel {
                        if param != NONE {
                            smaller(&arm.pats[k], param, by, sz);
                        }
                    }
                    k += 1;
                }
                term_walk(&arm.body, f, sz, calls);
                sz.truncate(mark);
            }
        }
        Expr::Cons(a, b) => {
            term_walk(a, f, sz, calls);
            term_walk(b, f, sz, calls);
        }
        Expr::Bin(_, a, b) => {
            term_walk(a, f, sz, calls);
            term_walk(b, f, sz, calls);
        }
        Expr::If(c, t, g) => {
            term_walk(c, f, sz, calls);
            term_walk(t, f, sz, calls);
            term_walk(g, f, sz, calls);
        }
        Expr::Do(stmts) => {
            for s in stmts {
                term_walk(s, f, sz, calls);
            }
        }
        _ => {}
    }
}

fn check_termination(f: &Func) -> Result<(), String> {
    let mut sz: Vec<Sz> = Vec::new();
    let mut k = 0;
    while k < f.params.len() {
        sz.push(Sz { var: f.params[k].0.clone(), param: k, by: 0 });
        k += 1;
    }
    let mut calls: Vec<Vec<bool>> = Vec::new();
    term_walk(&f.body, f, &mut sz, &mut calls);
    if calls.is_empty() {
        return Ok(());
    }
    let mut p = 0;
    while p < f.params.len() {
        let mut all = true;
        for c in &calls {
            if !c[p] {
                all = false;
            }
        }
        if all {
            return Ok(());
        }
        p += 1;
    }
    Err("não consegui provar que termina: nenhum argumento decresce estruturalmente em todas as chamadas".to_string())
}

fn check_program(p: &Program) -> Result<(), String> {
    let mut i = 0;
    while i < p.funcs.len() {
        let f = &p.funcs[i];
        let mut j = 0;
        while j < i {
            if p.funcs[j].name.as_str() == f.name.as_str() {
                return Err(format!("linha {}: `{}` já foi definida", f.line, f.name));
            }
            j += 1;
        }
        let ck = Checker { funcs: &p.funcs, visible: i + 1 };
        let mut locals: Vec<(String, Ty)> = f.params.clone();
        let ctx = format!("em `{}` (linha {})", f.name, f.line);
        if let Err(e) = ck.check(&f.body, &mut locals, Some(&f.ret)) {
            return Err(format!("{}: {}", ctx, e));
        }
        if let Err(e) = check_exhaustive(&f.body) {
            return Err(format!("{}: {}", ctx, e));
        }
        if let Err(e) = check_termination(f) {
            return Err(format!("{}: {}", ctx, e));
        }
        if f.name.as_str() == "main" && (!f.params.is_empty() || f.ret != Ty::Io) {
            return Err(format!("{}: `main` precisa ter tipo IO Unit", ctx));
        }
        i += 1;
    }
    for t in &p.thms {
        let mut visible = 0;
        while visible < p.funcs.len() && p.funcs[visible].line < t.line {
            visible += 1;
        }
        let ck = Checker { funcs: &p.funcs, visible };
        let mut locals: Vec<(String, Ty)> = Vec::new();
        let ctx = format!("no teorema `{}` (linha {})", t.name, t.line);
        let lt = match ck.check(&t.lhs, &mut locals, None) {
            Ok(x) => x,
            Err(e) => return Err(format!("{}: {}", ctx, e)),
        };
        if let Err(e) = ck.check(&t.rhs, &mut locals, Some(&lt)) {
            return Err(format!("{}: {}", ctx, e));
        }
        if !is_eq_ty(&lt) {
            return Err(format!("{}: a igualdade em {} não é decidível", ctx, show_ty(&lt)));
        }
    }
    Ok(())
}

// ------------------------------------------------------------------------------------- valores

#[derive(Clone)]
enum Value {
    Nat(u64),
    Bool(bool),
    Nil,
    Cons(Rc<Cell>),
    Str(String),
    Unit,
}

struct Cell {
    head: Value,
    tail: Value,
}

fn val_eq(a: &Value, b: &Value) -> bool {
    let mut x = a;
    let mut y = b;
    loop {
        match (x, y) {
            (Value::Nat(p), Value::Nat(q)) => return *p == *q,
            (Value::Bool(p), Value::Bool(q)) => return *p == *q,
            (Value::Nil, Value::Nil) => return true,
            (Value::Cons(c), Value::Cons(d)) => {
                if !val_eq(&c.head, &d.head) {
                    return false;
                }
                x = &c.tail;
                y = &d.tail;
            }
            _ => return false,
        }
    }
}

fn show(v: &Value) -> String {
    match v {
        Value::Nat(n) => format!("{}", n),
        Value::Bool(b) => {
            if *b {
                "true".to_string()
            } else {
                "false".to_string()
            }
        }
        Value::Str(s) => s.clone(),
        Value::Unit => "()".to_string(),
        _ => {
            let mut s = "[".to_string();
            let mut x = v;
            let mut first = true;
            while let Value::Cons(c) = x {
                if !first {
                    s.push_str(", ");
                }
                s.push_str(show(&c.head).as_str());
                first = false;
                x = &c.tail;
            }
            s.push(']');
            s
        }
    }
}

fn as_bool(v: &Value) -> Result<bool, String> {
    match v {
        Value::Bool(b) => Ok(*b),
        _ => Err("esperava um Bool".to_string()),
    }
}

fn overflow() -> String {
    "Nat passou de 2^64 (esta versão usa u64)".to_string()
}

fn arith(op: Op, x: &Value, y: &Value) -> Result<Value, String> {
    if op == Op::Eq {
        return Ok(Value::Bool(val_eq(x, y)));
    }
    if op == Op::Ne {
        return Ok(Value::Bool(!val_eq(x, y)));
    }
    let (a, b) = match (x, y) {
        (Value::Nat(a), Value::Nat(b)) => (*a, *b),
        _ => return Err("aritmética em algo que não é Nat".to_string()),
    };
    match op {
        Op::Add => match a.checked_add(b) {
            Some(r) => Ok(Value::Nat(r)),
            None => Err(overflow()),
        },
        Op::Sub => Ok(Value::Nat(if a > b { a - b } else { 0 })),
        Op::Mul => match a.checked_mul(b) {
            Some(r) => Ok(Value::Nat(r)),
            None => Err(overflow()),
        },
        Op::Div => Ok(Value::Nat(if b == 0 { 0 } else { a / b })),
        Op::Mod => Ok(Value::Nat(if b == 0 { a } else { a % b })),
        Op::Le => Ok(Value::Bool(a <= b)),
        Op::Lt => Ok(Value::Bool(a < b)),
        Op::Ge => Ok(Value::Bool(a >= b)),
        Op::Gt => Ok(Value::Bool(a > b)),
        _ => Err("operador inesperado".to_string()),
    }
}

// ---------------------------------------------------------------------------------------- kernel
//
// Prova `a = b` (por `decide` ou `rfl`) reduzindo os dois lados a valores fechados, direto sobre a
// AST tipada, e comparando-os. É independente do compilador e do interpretador abaixo.

struct Kernel<'a> {
    funcs: &'a [Func],
    env: Vec<(&'a str, Value)>,
}

impl<'a> Kernel<'a> {
    fn bind(&mut self, p: &'a Pat, v: &Value) -> bool {
        match p {
            Pat::Wild => true,
            Pat::Var(n) => {
                self.env.push((n.as_str(), v.clone()));
                true
            }
            Pat::Num(k) => match v {
                Value::Nat(x) => *x == *k,
                _ => false,
            },
            Pat::Succ(n, k) => match v {
                Value::Nat(x) => {
                    if *x < *k {
                        return false;
                    }
                    if n.as_str() != "_" {
                        self.env.push((n.as_str(), Value::Nat(*x - *k)));
                    }
                    true
                }
                _ => false,
            },
            Pat::Nil => match v {
                Value::Nil => true,
                _ => false,
            },
            Pat::Cons(h, t) => match v {
                Value::Cons(c) => self.bind(h, &c.head) && self.bind(t, &c.tail),
                _ => false,
            },
            Pat::Bool(b) => match v {
                Value::Bool(x) => *x == *b,
                _ => false,
            },
        }
    }

    fn eval(&mut self, e: &'a Expr, base: usize) -> Result<Value, String> {
        match e {
            Expr::Num(n) => Ok(Value::Nat(*n)),
            Expr::Bool(b) => Ok(Value::Bool(*b)),
            Expr::Nil => Ok(Value::Nil),
            Expr::Cons(h, t) => {
                let head = self.eval(h, base)?;
                let tail = self.eval(t, base)?;
                Ok(Value::Cons(Rc::new(Cell { head, tail })))
            }
            Expr::App(name, args) => {
                if args.is_empty() {
                    let mut i = self.env.len();
                    while i > base {
                        i -= 1;
                        if self.env[i].0 == name.as_str() {
                            return Ok(self.env[i].1.clone());
                        }
                    }
                }
                let funcs = self.funcs;
                let mut found: Option<&'a Func> = None;
                for f in funcs {
                    if f.name.as_str() == name.as_str() {
                        found = Some(f);
                    }
                }
                let f = match found {
                    Some(f) => f,
                    None => return Err(format!("o kernel não conhece `{}`", name)),
                };
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(self.eval(a, base)?);
                }
                let nb = self.env.len();
                let mut k = 0;
                for v in vals {
                    self.env.push((f.params[k].0.as_str(), v));
                    k += 1;
                }
                let r = self.eval(&f.body, nb);
                self.env.truncate(nb);
                r
            }
            Expr::Bin(op, a, b) => {
                let x = self.eval(a, base)?;
                if *op == Op::And {
                    return if as_bool(&x)? { self.eval(b, base) } else { Ok(Value::Bool(false)) };
                }
                if *op == Op::Or {
                    return if as_bool(&x)? { Ok(Value::Bool(true)) } else { self.eval(b, base) };
                }
                let y = self.eval(b, base)?;
                arith(*op, &x, &y)
            }
            Expr::If(c, t, f) => {
                let cv = self.eval(c, base)?;
                if as_bool(&cv)? {
                    self.eval(t, base)
                } else {
                    self.eval(f, base)
                }
            }
            Expr::Match(scruts, arms) => {
                let mut vals = Vec::with_capacity(scruts.len());
                for s in scruts {
                    vals.push(self.eval(s, base)?);
                }
                for arm in arms {
                    let mark = self.env.len();
                    let mut ok = true;
                    let mut k = 0;
                    while k < vals.len() {
                        if !self.bind(&arm.pats[k], &vals[k]) {
                            ok = false;
                            break;
                        }
                        k += 1;
                    }
                    if ok {
                        let r = self.eval(&arm.body, base);
                        self.env.truncate(mark);
                        return r;
                    }
                    self.env.truncate(mark);
                }
                Err("nenhum padrão casou".to_string())
            }
            Expr::Do(_) => Err("o kernel não executa IO".to_string()),
        }
    }
}

fn prove(p: &Program, t: &Thm) -> Result<(), String> {
    let mut k = Kernel { funcs: &p.funcs, env: Vec::new() };
    let a = k.eval(&t.lhs, 0)?;
    let b = k.eval(&t.rhs, 0)?;
    if val_eq(&a, &b) {
        Ok(())
    } else {
        Err(format!("o teorema `{}` (linha {}) é falso: {} ≠ {}", t.name, t.line, show(&a), show(&b)))
    }
}

// ------------------------------------------------------------------------- compilação para IR

enum Ir {
    Nat(u64),
    Bool(bool),
    Nil,
    Local(usize),
    Call(usize, Vec<Ir>),
    Cons(Box<Ir>, Box<Ir>),
    Bin(Op, Box<Ir>, Box<Ir>),
    If(Box<Ir>, Box<Ir>, Box<Ir>),
    Match(Vec<Ir>, Vec<IrArm>),
    ToString(Box<Ir>),
    Println(Box<Ir>),
    Seq(Vec<Ir>),
}

struct IrArm {
    pats: Vec<IrPat>,
    body: Ir,
}

enum IrPat {
    Any,
    Bind(usize),
    Nat(u64),
    Succ(usize, u64), // slot (ou NONE) e k
    Nil,
    Cons(Box<IrPat>, Box<IrPat>),
    Bool(bool),
}

struct IrFunc {
    nslots: usize,
    body: Ir,
}

struct Compiler<'a> {
    funcs: &'a [Func],
    scope: Vec<(String, usize)>,
    next: usize,
    max: usize,
}

impl<'a> Compiler<'a> {
    fn bind(&mut self, n: &str) -> usize {
        let s = self.next;
        self.next += 1;
        if self.next > self.max {
            self.max = self.next;
        }
        self.scope.push((n.to_string(), s));
        s
    }

    fn pat(&mut self, p: &Pat) -> IrPat {
        match p {
            Pat::Wild => IrPat::Any,
            Pat::Var(v) => IrPat::Bind(self.bind(v.as_str())),
            Pat::Num(k) => IrPat::Nat(*k),
            Pat::Succ(v, k) => {
                let s = if v.as_str() == "_" { NONE } else { self.bind(v.as_str()) };
                IrPat::Succ(s, *k)
            }
            Pat::Nil => IrPat::Nil,
            Pat::Cons(h, t) => {
                let hp = self.pat(h);
                let tp = self.pat(t);
                IrPat::Cons(Box::new(hp), Box::new(tp))
            }
            Pat::Bool(b) => IrPat::Bool(*b),
        }
    }

    fn boxed(&mut self, e: &Expr) -> Result<Box<Ir>, String> {
        Ok(Box::new(self.expr(e)?))
    }

    fn expr(&mut self, e: &Expr) -> Result<Ir, String> {
        match e {
            Expr::Num(n) => Ok(Ir::Nat(*n)),
            Expr::Bool(b) => Ok(Ir::Bool(*b)),
            Expr::Nil => Ok(Ir::Nil),
            Expr::Cons(h, t) => Ok(Ir::Cons(self.boxed(h)?, self.boxed(t)?)),
            Expr::Bin(op, a, b) => Ok(Ir::Bin(*op, self.boxed(a)?, self.boxed(b)?)),
            Expr::If(c, t, f) => Ok(Ir::If(self.boxed(c)?, self.boxed(t)?, self.boxed(f)?)),
            Expr::Do(stmts) => {
                let mut out = Vec::new();
                for s in stmts {
                    out.push(self.expr(s)?);
                }
                Ok(Ir::Seq(out))
            }
            Expr::App(name, args) => {
                if args.is_empty() {
                    let mut i = self.scope.len();
                    while i > 0 {
                        i -= 1;
                        if self.scope[i].0.as_str() == name.as_str() {
                            return Ok(Ir::Local(self.scope[i].1));
                        }
                    }
                }
                if name.as_str() == "toString" {
                    return Ok(Ir::ToString(self.boxed(&args[0])?));
                }
                if name.as_str() == "IO.println" {
                    return Ok(Ir::Println(self.boxed(&args[0])?));
                }
                let funcs = self.funcs;
                let mut idx = NONE;
                let mut i = 0;
                while i < funcs.len() {
                    if funcs[i].name.as_str() == name.as_str() {
                        idx = i;
                    }
                    i += 1;
                }
                if idx == NONE {
                    return Err(format!("nome desconhecido `{}`", name));
                }
                let mut out = Vec::new();
                for a in args {
                    out.push(self.expr(a)?);
                }
                Ok(Ir::Call(idx, out))
            }
            Expr::Match(scruts, arms) => {
                let mut ss = Vec::new();
                for s in scruts {
                    ss.push(self.expr(s)?);
                }
                let mut out = Vec::new();
                for arm in arms {
                    let mark = self.scope.len();
                    let next = self.next;
                    let mut pats = Vec::new();
                    for p in &arm.pats {
                        pats.push(self.pat(p));
                    }
                    let body = self.expr(&arm.body)?;
                    self.scope.truncate(mark);
                    self.next = next;
                    out.push(IrArm { pats, body });
                }
                Ok(Ir::Match(ss, out))
            }
        }
    }
}

fn compile(p: &Program) -> Result<Vec<IrFunc>, String> {
    let mut out = Vec::new();
    for f in &p.funcs {
        let mut c = Compiler { funcs: &p.funcs, scope: Vec::new(), next: 0, max: 0 };
        for param in &f.params {
            c.bind(param.0.as_str());
        }
        let body = c.expr(&f.body)?;
        out.push(IrFunc { nslots: c.max, body });
    }
    Ok(out)
}

// ------------------------------------------------------------------------------ interpretador

struct Vm<'a> {
    funcs: &'a [IrFunc],
    stack: Vec<Value>,
}

impl<'a> Vm<'a> {
    fn pmatch(&mut self, p: &IrPat, v: &Value, base: usize) -> bool {
        match p {
            IrPat::Any => true,
            IrPat::Bind(s) => {
                self.stack[base + *s] = v.clone();
                true
            }
            IrPat::Nat(k) => match v {
                Value::Nat(x) => *x == *k,
                _ => false,
            },
            IrPat::Succ(s, k) => match v {
                Value::Nat(x) => {
                    if *x < *k {
                        return false;
                    }
                    if *s != NONE {
                        self.stack[base + *s] = Value::Nat(*x - *k);
                    }
                    true
                }
                _ => false,
            },
            IrPat::Nil => match v {
                Value::Nil => true,
                _ => false,
            },
            IrPat::Cons(h, t) => match v {
                Value::Cons(c) => self.pmatch(h, &c.head, base) && self.pmatch(t, &c.tail, base),
                _ => false,
            },
            IrPat::Bool(b) => match v {
                Value::Bool(x) => *x == *b,
                _ => false,
            },
        }
    }

    fn run(&mut self, ir: &'a Ir, base: usize) -> Result<Value, String> {
        match ir {
            Ir::Nat(n) => Ok(Value::Nat(*n)),
            Ir::Bool(b) => Ok(Value::Bool(*b)),
            Ir::Nil => Ok(Value::Nil),
            Ir::Local(s) => Ok(self.stack[base + *s].clone()),
            Ir::Cons(h, t) => {
                let head = self.run(h, base)?;
                let tail = self.run(t, base)?;
                Ok(Value::Cons(Rc::new(Cell { head, tail })))
            }
            Ir::Call(f, args) => {
                let funcs = self.funcs;
                let func = &funcs[*f];
                let nb = self.stack.len();
                for a in args {
                    let v = self.run(a, base)?;
                    self.stack.push(v);
                }
                while self.stack.len() < nb + func.nslots {
                    self.stack.push(Value::Unit);
                }
                let r = self.run(&func.body, nb);
                self.stack.truncate(nb);
                r
            }
            Ir::Bin(op, a, b) => {
                let x = self.run(a, base)?;
                if *op == Op::And {
                    return if as_bool(&x)? { self.run(b, base) } else { Ok(Value::Bool(false)) };
                }
                if *op == Op::Or {
                    return if as_bool(&x)? { Ok(Value::Bool(true)) } else { self.run(b, base) };
                }
                let y = self.run(b, base)?;
                arith(*op, &x, &y)
            }
            Ir::If(c, t, f) => {
                let cv = self.run(c, base)?;
                if as_bool(&cv)? {
                    self.run(t, base)
                } else {
                    self.run(f, base)
                }
            }
            Ir::Match(scruts, arms) => {
                if scruts.len() == 1 {
                    let v = self.run(&scruts[0], base)?;
                    for arm in arms {
                        if self.pmatch(&arm.pats[0], &v, base) {
                            return self.run(&arm.body, base);
                        }
                    }
                } else {
                    let mut vals = Vec::with_capacity(scruts.len());
                    for s in scruts {
                        vals.push(self.run(s, base)?);
                    }
                    for arm in arms {
                        let mut ok = true;
                        let mut k = 0;
                        while k < vals.len() {
                            if !self.pmatch(&arm.pats[k], &vals[k], base) {
                                ok = false;
                                break;
                            }
                            k += 1;
                        }
                        if ok {
                            return self.run(&arm.body, base);
                        }
                    }
                }
                Err("nenhum padrão casou".to_string())
            }
            Ir::ToString(x) => {
                let v = self.run(x, base)?;
                Ok(Value::Str(show(&v)))
            }
            Ir::Println(x) => {
                let v = self.run(x, base)?;
                println!("{}", show(&v));
                Ok(Value::Unit)
            }
            Ir::Seq(items) => {
                for it in items {
                    self.run(it, base)?;
                }
                Ok(Value::Unit)
            }
        }
    }
}

fn run_main(p: &Program, ir: &[IrFunc]) -> Result<(), String> {
    let mut idx = NONE;
    let mut i = 0;
    while i < p.funcs.len() {
        if p.funcs[i].name.as_str() == "main" {
            idx = i;
        }
        i += 1;
    }
    if idx == NONE {
        return Err("o arquivo não tem `main`".to_string());
    }
    let mut vm = Vm { funcs: ir, stack: Vec::new() };
    while vm.stack.len() < ir[idx].nslots {
        vm.stack.push(Value::Unit);
    }
    vm.run(&ir[idx].body, 0)?;
    Ok(())
}

// -------------------------------------------------------------------------------------- driver

fn drive(mode: &str, src: &str, no_proofs: bool) -> Result<(), String> {
    let toks = lex(src)?;
    let mut parser = Parser { toks, pos: 0, stop_col: 0 };
    let prog = parser.program()?;
    check_program(&prog)?;
    let ir = compile(&prog)?;
    if mode == "check" {
        let mut proved = 0;
        if !no_proofs {
            for t in &prog.thms {
                prove(&prog, t)?;
                proved += 1;
            }
        }
        println!("ok: {} definições checadas, {} teoremas provados", prog.funcs.len(), proved);
        Ok(())
    } else if mode == "run" {
        run_main(&prog, &ir)
    } else {
        Err(format!("modo desconhecido `{}`", mode))
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        eprintln!("uso: lll check|run ARQUIVO [--no-proofs]");
        std::process::exit(2);
    }
    let no_proofs = args.len() > 3 && args[3].as_str() == "--no-proofs";
    let src = match std::fs::read_to_string(args[2].as_str()) {
        Ok(s) => s,
        Err(_) => {
            eprintln!("erro: não consegui ler {}", args[2]);
            std::process::exit(1);
        }
    };
    if let Err(e) = drive(args[1].as_str(), src.as_str(), no_proofs) {
        eprintln!("erro: {}", e);
        std::process::exit(1);
    }
}
