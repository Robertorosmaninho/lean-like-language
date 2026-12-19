// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// Surface syntax: the subset of Lean 4 that lll accepts (AST and parser).

use crate::lex::{Tok, Token};

// ---------------------------------------------------------------------------------------- AST

#[derive(Clone, Copy, PartialEq)]
pub enum Op {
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
    PropEq, // the `=` in a theorem statement
}

#[derive(Clone, PartialEq)]
pub enum Ty {
    Nat,
    Bool,
    List(Box<Ty>),
    Arrow(Box<Ty>, Box<Ty>),
    Io,
    Str,
}

pub enum Pat {
    Wild,
    Var(String),
    Num(u64),
    Succ(String, u64), // `n + k`; the name may be "_"
    Nil,
    Cons(Box<Pat>, Box<Pat>),
    Bool(bool),
}

pub enum Expr {
    Num(u64),
    BigNum(String), // literal larger than u64
    Bool(bool),
    Nil,
    Cons(Box<Expr>, Box<Expr>),
    App(String, Vec<Expr>), // local variable, global function or primitive
    Bin(Op, Box<Expr>, Box<Expr>),
    Not(Box<Expr>), // `!b`, i.e. `Bool.not b`
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Match(Vec<Expr>, Vec<Arm>),
    Do(Vec<Expr>),
}

pub struct Arm {
    pub pats: Vec<Pat>,
    pub body: Expr,
}

pub struct Func {
    pub name: String,
    pub params: Vec<(String, Ty)>,
    pub ret: Ty,
    pub body: Expr,
    pub line: usize,
}

pub struct Thm {
    pub name: String,
    pub lhs: Expr,
    pub rhs: Expr,
    pub by_rfl: bool, // `rfl` instead of `decide`
    pub line: usize,
}

pub struct Program {
    pub funcs: Vec<Func>,
    pub thms: Vec<Thm>,
}

// ------------------------------------------------------------------------------------- parser

pub fn is_keyword(s: &str) -> bool {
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

// (operator, precedence, right-associative); `None` is `::`.
pub fn binop(s: &str) -> Option<(Option<Op>, u32, bool)> {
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

pub struct Parser {
    pub toks: Vec<Token>,
    pub pos: usize,
    pub stop_col: i64, // a token that starts a line at a column <= this one ends the expression
}

impl Parser {
    pub fn cur(&self) -> &Token {
        &self.toks[self.pos]
    }

    pub fn bump(&mut self) -> Token {
        let t = self.toks[self.pos].clone();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        t
    }

    pub fn fail<T>(&self, msg: &str) -> Result<T, String> {
        let t = self.cur();
        Err(format!("line {}:{}: {}", t.line, t.col + 1, msg))
    }

    pub fn is_sym(&self, s: &str) -> bool {
        match &self.cur().tok {
            Tok::Sym(x) => x.as_str() == s,
            _ => false,
        }
    }

    pub fn is_word(&self, w: &str) -> bool {
        match &self.cur().tok {
            Tok::Ident(x) => x.as_str() == w,
            _ => false,
        }
    }

    pub fn expect_sym(&mut self, s: &str) -> Result<(), String> {
        if self.is_sym(s) {
            self.bump();
            Ok(())
        } else {
            self.fail(&format!("expected `{}`", s))
        }
    }

    pub fn expect_word(&mut self, w: &str) -> Result<(), String> {
        if self.is_word(w) {
            self.bump();
            Ok(())
        } else {
            self.fail(&format!("expected `{}`", w))
        }
    }

    pub fn ident(&mut self) -> Result<String, String> {
        let name = match &self.cur().tok {
            Tok::Ident(s) => s.clone(),
            _ => String::new(),
        };
        if name.is_empty() || is_keyword(name.as_str()) {
            return self.fail("expected a name");
        }
        self.bump();
        Ok(name)
    }

    pub fn at_stop(&self) -> bool {
        let t = self.cur();
        t.tok == Tok::Eof || (t.first && (t.col as i64) <= self.stop_col)
    }

    pub fn program(&mut self) -> Result<Program, String> {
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
                return self.fail("expected `def` or `theorem`");
            }
        }
        Ok(Program { funcs, thms })
    }

    pub fn def(&mut self, line: usize) -> Result<Func, String> {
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
        // Equations: each pattern matches one argument of the arrow type, which becomes parameter `#k`.
        let arms = self.arms()?;
        let mut ret = ty;
        let mut scruts = Vec::new();
        let mut k = 0;
        while k < arms[0].pats.len() {
            let (a, b) = match ret {
                Ty::Arrow(a, b) => (a, b),
                _ => return Err(format!("line {}: `{}` has more patterns than arguments", line, name)),
            };
            let v = format!("#{}", k);
            params.push((v.clone(), *a));
            scruts.push(Expr::App(v, Vec::new()));
            ret = *b;
            k += 1;
        }
        Ok(Func { name, params, ret, body: Expr::Match(scruts, arms), line })
    }

    pub fn theorem(&mut self, line: usize) -> Result<Thm, String> {
        let name = self.ident()?;
        self.expect_sym(":")?;
        let stmt = self.expr()?;
        self.expect_sym(":=")?;
        let mut by_rfl = true;
        if self.is_word("by") {
            self.bump();
            if self.is_word("decide") {
                self.bump();
                by_rfl = false;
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
            Expr::Bin(Op::PropEq, l, r) => Ok(Thm { name, lhs: *l, rhs: *r, by_rfl, line }),
            _ => Err(format!("line {}: the statement of `{}` must be an equality", line, name)),
        }
    }

    pub fn arms(&mut self) -> Result<Vec<Arm>, String> {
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
                return self.fail("the equations have different numbers of patterns");
            }
            arms.push(Arm { pats, body });
        }
        if arms.is_empty() {
            return self.fail("expected `:=` or `|`");
        }
        Ok(arms)
    }

    pub fn ty(&mut self) -> Result<Ty, String> {
        let a = self.ty_atom()?;
        if self.is_sym("→") {
            self.bump();
            let b = self.ty()?;
            return Ok(Ty::Arrow(Box::new(a), Box::new(b)));
        }
        Ok(a)
    }

    pub fn ty_atom(&mut self) -> Result<Ty, String> {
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
            self.fail(&format!("unknown type `{}`", n))
        }
    }

    pub fn expr(&mut self) -> Result<Expr, String> {
        self.binary(0)
    }

    pub fn binary(&mut self, min: u32) -> Result<Expr, String> {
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

    pub fn prefix(&mut self) -> Result<Expr, String> {
        if self.is_sym("!") {
            // as in Lean (`notation:max "!" b:40`): takes `==`, `≤`, `+`… but not `&&` or `||`
            self.bump();
            return Ok(Expr::Not(Box::new(self.binary(40)?)));
        }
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

    pub fn starts_atom(&self) -> bool {
        match &self.cur().tok {
            Tok::Ident(s) => !is_keyword(s.as_str()),
            Tok::Num(_) | Tok::Big(_) => true,
            Tok::Sym(s) => s.as_str() == "(" || s.as_str() == "[",
            Tok::Eof => false,
        }
    }

    pub fn app(&mut self) -> Result<Expr, String> {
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

    pub fn atom(&mut self) -> Result<Expr, String> {
        let t = self.bump();
        let here = format!("line {}:{}", t.line, t.col + 1);
        match t.tok {
            Tok::Num(n) => Ok(Expr::Num(n)),
            Tok::Ident(s) => {
                if s.as_str() == "true" {
                    Ok(Expr::Bool(true))
                } else if s.as_str() == "false" {
                    Ok(Expr::Bool(false))
                } else if is_keyword(s.as_str()) {
                    Err(format!("{}: unexpected `{}`", here, s))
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
                    return Err(format!("{}: unexpected `{}`", here, s));
                };
                self.stop_col = saved;
                Ok(result)
            }
            Tok::Big(d) => Ok(Expr::BigNum(d)),
            Tok::Eof => Err(format!("{}: unexpected end of file", here)),
        }
    }

    pub fn pat(&mut self) -> Result<Pat, String> {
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
                _ => return self.fail("`+` in a pattern may only follow a name"),
            };
            self.bump();
            let k = match self.cur().tok {
                Tok::Num(k) => k,
                _ => 0,
            };
            if k == 0 {
                return self.fail("expected a positive number after `+`");
            }
            self.bump();
            return Ok(Pat::Succ(v, k));
        }
        Ok(p)
    }

    pub fn pat_atom(&mut self) -> Result<Pat, String> {
        let t = self.bump();
        let here = format!("line {}:{}", t.line, t.col + 1);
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
                    Err(format!("{}: unexpected `{}` in a pattern", here, s))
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
                    Err(format!("{}: unexpected `{}` in a pattern", here, s))
                }
            }
            Tok::Big(_) => Err(format!("{}: number too large", here)),
            Tok::Eof => Err(format!("{}: unexpected end of file", here)),
        }
    }
}


pub fn show_ty(t: &Ty) -> String {
    match t {
        Ty::Nat => "Nat".to_string(),
        Ty::Bool => "Bool".to_string(),
        Ty::List(e) => format!("List ({})", show_ty(e)),
        Ty::Arrow(a, b) => format!("{} → {}", show_ty(a), show_ty(b)),
        Ty::Io => "IO Unit".to_string(),
        Ty::Str => "String".to_string(),
    }
}

// Patterns after desugaring: literals and `n + k` become successors.
#[derive(Clone)]
pub enum MP {
    Wild,
    Var(String),
    Zero,
    Succ(Box<MP>),
    Nil,
    Cons(Box<MP>, Box<MP>),
    Bool(bool),
}

pub fn to_mp(p: &Pat) -> Result<MP, String> {
    Ok(match p {
        Pat::Wild => MP::Wild,
        Pat::Var(v) => MP::Var(v.clone()),
        Pat::Num(n) => {
            if *n > 64 {
                return Err(format!("numeric pattern {} too large (lll accepts up to 64)", n));
            }
            let mut r = MP::Zero;
            let mut i = 0;
            while i < *n {
                r = MP::Succ(Box::new(r));
                i += 1;
            }
            r
        }
        Pat::Succ(v, k) => {
            let mut r = if v.as_str() == "_" { MP::Wild } else { MP::Var(v.clone()) };
            let mut i = 0;
            while i < *k {
                r = MP::Succ(Box::new(r));
                i += 1;
            }
            r
        }
        Pat::Nil => MP::Nil,
        Pat::Cons(h, t) => MP::Cons(Box::new(to_mp(h)?), Box::new(to_mp(t)?)),
        Pat::Bool(b) => MP::Bool(*b),
    })
}

