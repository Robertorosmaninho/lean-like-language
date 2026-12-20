// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// Core syntax: the prelude is written in it and every declaration goes through the kernel.
//
// Everything is explicit, with no implicit arguments and no universe inference:
//   inductive N.{u} (a : A) : T where | c : C ...      def n.{u} : T := v      theorem n : P := p      axiom n : T
//   fun (x y : A) => b      (x : A) → B      A → B      f a b      Sort l      Type l      Prop      c.{l, ...}

use crate::kernel::*;
use crate::lex::{lex, Tok, Token};
use crate::nat::Nat;
use std::rc::Rc;

struct P<'a> {
    toks: Vec<Token>,
    pos: usize,
    env: &'a mut Env,
    lparams: Vec<String>,
    locals: Vec<String>, // binders in scope; the last one is BVar 0
}

impl<'a> P<'a> {
    fn cur(&self) -> &Tok {
        &self.toks[self.pos].tok
    }

    fn bump(&mut self) {
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
    }

    fn fail<T>(&self, msg: &str) -> Result<T, String> {
        let t = &self.toks[self.pos];
        Err(format!("line {}:{}: {}", t.line, t.col + 1, msg))
    }

    fn is_sym(&self, s: &str) -> bool {
        match self.cur() {
            Tok::Sym(x) => x.as_str() == s,
            _ => false,
        }
    }

    fn is_word(&self, s: &str) -> bool {
        match self.cur() {
            Tok::Ident(x) => x.as_str() == s,
            _ => false,
        }
    }

    fn expect_sym(&mut self, s: &str) -> Result<(), String> {
        if self.is_sym(s) {
            self.bump();
            Ok(())
        } else {
            self.fail(&format!("expected `{}`", s))
        }
    }

    fn ident(&mut self) -> Result<String, String> {
        let s = match self.cur() {
            Tok::Ident(s) => s.clone(),
            _ => return self.fail("expected a name"),
        };
        self.bump();
        Ok(s)
    }

    // ------------------------------------------------------------------------------------- universes

    fn level(&mut self) -> Result<Level, String> {
        let mut l = self.level_atom()?;
        while self.is_sym("+") {
            self.bump();
            let k = match self.cur() {
                Tok::Num(k) => *k,
                _ => return self.fail("expected a number after `+`"),
            };
            self.bump();
            let mut i = 0;
            while i < k {
                l = lsucc(&l);
                i += 1;
            }
        }
        Ok(l)
    }

    fn level_atom(&mut self) -> Result<Level, String> {
        if let Tok::Num(k) = self.cur() {
            let k = *k;
            self.bump();
            return Ok(lnum(k));
        }
        if self.is_sym("(") {
            self.bump();
            let l = self.level()?;
            self.expect_sym(")")?;
            return Ok(l);
        }
        let s = self.ident()?;
        if s.as_str() == "max" || s.as_str() == "imax" {
            let a = self.level_atom()?;
            let b = self.level_atom()?;
            return Ok(if s.as_str() == "max" { lmax(&a, &b) } else { limax(&a, &b) });
        }
        let mut i = 0;
        while i < self.lparams.len() {
            if self.lparams[i] == s {
                return Ok(Level::Param(i as u32));
            }
            i += 1;
        }
        self.fail(&format!("unknown universe `{}`", s))
    }

    fn starts_level(&self) -> bool {
        match self.cur() {
            Tok::Num(_) => true,
            Tok::Sym(s) => s.as_str() == "(" && self.paren_is_level(),
            Tok::Ident(s) => {
                s.as_str() == "max" || s.as_str() == "imax" || self.lparams.iter().any(|p| p == s)
            }
            Tok::Eof | Tok::Big(_) => false,
        }
    }

    // `Sort (max 1 u)` vs `Type (...)`: a parenthesis opens a universe if it starts with max/imax/a number/a parameter.
    fn paren_is_level(&self) -> bool {
        if self.pos + 1 >= self.toks.len() {
            return false;
        }
        match &self.toks[self.pos + 1].tok {
            Tok::Num(_) => true,
            Tok::Ident(s) => s.as_str() == "max" || s.as_str() == "imax" || self.lparams.iter().any(|p| p == s),
            Tok::Sym(s) => s.as_str() == "(",
            Tok::Eof | Tok::Big(_) => false,
        }
    }

    // ------------------------------------------------------------------------------------- terms

    fn expr(&mut self) -> Result<E, String> {
        if self.is_word("fun") {
            self.bump();
            let n = self.binders()?;
            self.expect_sym("=>")?;
            let mut body = self.expr()?;
            return Ok(self.close(n, &mut body, true));
        }
        if self.is_sym("(") && self.is_binder_group() {
            let n = self.binders()?;
            self.expect_sym("→")?;
            let mut body = self.expr()?;
            return Ok(self.close(n, &mut body, false));
        }
        let a = self.app()?;
        if self.is_sym("→") {
            self.bump();
            self.locals.push("_".to_string());
            let b = self.expr();
            self.locals.pop();
            return Ok(mk_pi(a, b?));
        }
        Ok(a)
    }

    // The binders are already in `locals`, with their types in `btys`; closes the body.
    fn close(&mut self, tys: Vec<E>, body: &mut E, lam: bool) -> E {
        let mut r = body.clone();
        let mut k = tys.len();
        while k > 0 {
            k -= 1;
            self.locals.pop();
            r = if lam { mk_lam(tys[k].clone(), r) } else { mk_pi(tys[k].clone(), r) };
        }
        r
    }

    fn is_binder_group(&self) -> bool {
        let mut i = self.pos + 1;
        let mut any = false;
        while i < self.toks.len() {
            match &self.toks[i].tok {
                Tok::Ident(_) => any = true,
                Tok::Sym(s) => return any && s.as_str() == ":",
                _ => return false,
            }
            i += 1;
        }
        false
    }

    // Reads groups `(x y : A)` and leaves the names in `locals`; returns the type of each binder.
    fn binders(&mut self) -> Result<Vec<E>, String> {
        let mut tys: Vec<E> = Vec::new();
        while self.is_sym("(") && self.is_binder_group() {
            self.bump();
            let mut names: Vec<String> = Vec::new();
            while !self.is_sym(":") {
                names.push(self.ident()?);
            }
            self.bump();
            let t = self.expr()?;
            self.expect_sym(")")?;
            // the type is written in the scope before the group; each following binder sees it shifted
            let mut j = 0;
            for n in names {
                tys.push(lift(&t, j));
                self.locals.push(n);
                j += 1;
            }
        }
        if tys.is_empty() {
            return self.fail("expected `(x : A)`");
        }
        Ok(tys)
    }

    fn starts_atom(&self) -> bool {
        match self.cur() {
            Tok::Ident(s) => s.as_str() != "fun" && s.as_str() != "where" && !is_decl_word(s.as_str()),
            Tok::Num(_) | Tok::Big(_) => true,
            Tok::Sym(s) => s.as_str() == "(",
            Tok::Eof => false,
        }
    }

    fn app(&mut self) -> Result<E, String> {
        let mut f = self.atom()?;
        while self.starts_atom() {
            let a = self.atom()?;
            f = mk_app(f, a);
        }
        Ok(f)
    }

    fn atom(&mut self) -> Result<E, String> {
        if let Tok::Num(n) = self.cur() {
            let n = *n;
            self.bump();
            return Ok(mk_lit(Nat::Small(n)));
        }
        if let Tok::Big(d) = self.cur() {
            let n = Nat::from_decimal(d.as_str());
            self.bump();
            return Ok(mk_lit(n));
        }
        if self.is_sym("(") {
            self.bump();
            let e = self.expr()?;
            self.expect_sym(")")?;
            return Ok(e);
        }
        let s = self.ident()?;
        if s.as_str() == "proj" {
            // proj Structure i e  (i starts at 0)
            let st = self.ident()?;
            let st = match self.env.find(st.as_str()) {
                Some(c) => c,
                None => return self.fail(&format!("`{}` is not defined", st)),
            };
            let i = match self.cur() {
                Tok::Num(i) => *i as u32,
                _ => return self.fail("expected the field index"),
            };
            self.bump();
            let x = self.atom()?;
            return Ok(mk_proj(st, i, x));
        }
        if s.as_str() == "Prop" {
            return Ok(mk_sort(Level::Zero));
        }
        if s.as_str() == "Sort" {
            let l = self.level_atom()?;
            return Ok(mk_sort(l));
        }
        if s.as_str() == "Type" {
            let l = if self.starts_level() { self.level_atom()? } else { Level::Zero };
            return Ok(mk_sort(lsucc(&l)));
        }
        let mut k = self.locals.len();
        while k > 0 {
            k -= 1;
            if self.locals[k] == s {
                return Ok(mk_bvar((self.locals.len() - 1 - k) as u32));
            }
        }
        let c = match self.env.find(s.as_str()) {
            Some(c) => c,
            None => return self.fail(&format!("`{}` is not defined", s)),
        };
        let mut ls: Vec<Level> = Vec::new();
        if self.is_sym(".{") {
            self.bump();
            ls.push(self.level()?);
            while self.is_sym(",") {
                self.bump();
                ls.push(self.level()?);
            }
            self.expect_sym("}")?;
        }
        if ls.len() != self.env.consts[c as usize].lparams.len() {
            return self.fail(&format!(
                "`{}` expects {} universes",
                s,
                self.env.consts[c as usize].lparams.len()
            ));
        }
        Ok(mk_const(c, Rc::new(ls)))
    }

    // ------------------------------------------------------------------------------------- declarations

    fn lparam_names(&mut self) -> Result<Vec<String>, String> {
        let mut v: Vec<String> = Vec::new();
        if self.is_sym(".{") {
            self.bump();
            v.push(self.ident()?);
            while self.is_sym(",") {
                self.bump();
                v.push(self.ident()?);
            }
            self.expect_sym("}")?;
        }
        Ok(v)
    }

    fn decl(&mut self) -> Result<(), String> {
        let kw = self.ident()?;
        let name = self.ident()?;
        self.lparams = self.lparam_names()?;
        let lps = self.lparams.clone();
        if kw.as_str() == "inductive" {
            let mut ptys: Vec<E> = Vec::new();
            if self.is_sym("(") {
                ptys = self.binders()?;
            }
            let np = ptys.len();
            self.expect_sym(":")?;
            let body = self.expr()?;
            if !self.is_word("where") {
                return self.fail("expected `where`");
            }
            self.bump();
            // The inductive must be in the environment for the constructors to mention it: the kernel registers it before
            // checking them, so here we only read the types under a placeholder name.
            let ity = wrap_pis(&ptys, &body);
            let mut ctors: Vec<(String, E)> = Vec::new();
            let placeholder = self.env.reserve(name.as_str(), lps.clone(), ity.clone())?;
            while self.is_sym("|") {
                self.bump();
                let cname = self.ident()?;
                self.expect_sym(":")?;
                let cty = self.expr()?;
                ctors.push((cname, wrap_pis(&ptys, &cty)));
            }
            self.locals.truncate(self.locals.len() - np);
            self.env.truncate(placeholder as usize);
            return self.env.add_inductive(name.as_str(), lps, np, ity, ctors, true);
        }
        self.expect_sym(":")?;
        let ty = self.expr()?;
        if kw.as_str() == "axiom" {
            self.env.add_axiom(name.as_str(), lps, Vec::new(), ty, true)?;
            return Ok(());
        }
        self.expect_sym(":=")?;
        let val = self.expr()?;
        let is_thm = kw.as_str() == "theorem";
        if !is_thm && kw.as_str() != "def" {
            return self.fail(&format!("unknown declaration `{}`", kw));
        }
        self.env.add_defn(name.as_str(), lps, ty, val, is_thm, true)?;
        Ok(())
    }
}

fn is_decl_word(s: &str) -> bool {
    s == "def" || s == "theorem" || s == "axiom" || s == "inductive"
}

fn wrap_pis(tys: &[E], body: &E) -> E {
    let mut r = body.clone();
    let mut k = tys.len();
    while k > 0 {
        k -= 1;
        r = mk_pi(tys[k].clone(), r);
    }
    r
}

// Shifts the loose variables of `e` by `by` (the type of a group `(x y : A)` as seen by y).
fn lift(e: &E, by: u32) -> E {
    if by == 0 || e.lbr() == 0 {
        return e.clone();
    }
    lift_core(e, 0, by)
}

fn lift_core(e: &E, off: u32, by: u32) -> E {
    if e.lbr() <= off {
        return e.clone();
    }
    match &e.k {
        K::BVar(i) => mk_bvar(if *i >= off { *i + by } else { *i }),
        K::App(f, a) => mk_app(lift_core(f, off, by), lift_core(a, off, by)),
        K::Lam(t, b) => mk_lam(lift_core(t, off, by), lift_core(b, off + 1, by)),
        K::Pi(t, b) => mk_pi(lift_core(t, off, by), lift_core(b, off + 1, by)),
        K::Let(lx) => {
            let (t, v, b) = (&lx.0, &lx.1, &lx.2);
            mk_let(lift_core(t, off, by), lift_core(v, off, by), lift_core(b, off + 1, by))
        }
        K::Proj(st, i, x) => mk_proj(*st, *i, lift_core(x, off, by)),
        _ => e.clone(),
    }
}

pub fn load(env: &mut Env, src: &str) -> Result<(), String> {
    let toks = lex(src)?;
    let mut p = P { toks, pos: 0, env, lparams: Vec::new(), locals: Vec::new() };
    while *p.cur() != Tok::Eof {
        p.decl()?;
    }
    Ok(())
}
