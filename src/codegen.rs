// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// Native backend: generates C from the AST (the role of `lean -c`), to be compiled by `lllc` (the role of `leanc`).
//
// 1. Lowers each definition to an A-normal-form IR with decision trees (`match` becomes cascaded tests,
//    `&&`/`||` become branches, like Lean's `macro_inline`).
// 2. Infers which parameters are borrowed, like Lean's Borrow.lean: a parameter is owned if it is consumed
//    (stored in a constructor, returned, passed to an owned parameter, reused) or if that preserves a
//    tail call; the rest are borrowed and cost no increments.
// 3. Emits C with explicit reference counting: increments before consuming something that is still used later and
//    decrements as soon as a value dies. When destructuring a unique cell that dies, the fields are moved without
//    touching the counts and the cell is reused by the next `::` in the same branch (Lean's reset/reuse).
// 4. Recursive tail calls become loops.

use crate::nat::Nat;
use crate::syntax::*;
use std::collections::{HashMap, HashSet};

type V = u32;

#[derive(Clone)]
enum Atom {
    Var(V),
    Nat(u64), // scalar; big ones are `Rhs::BigLit`
    Bool(bool),
    Nil,
}

#[derive(Clone, Copy, PartialEq)]
enum Prim {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    NatEq,
    NatLe,
    NatLt,
    BoolEq,
    Not,
}

enum Rhs {
    Prim(Prim, Vec<Atom>),
    Call(usize, Vec<Atom>),
    Cons(Atom, Atom),
    BigLit(String),
    Join(Box<Body>), // an `if`/`match` outside tail position: the body's `Ret`s assign the variable
}

enum Body {
    Let(V, Rhs, Box<Body>),
    If(Atom, Box<Body>, Box<Body>),
    CaseNat(V, Box<Body>, V, Box<Body>),     // x = 0 ? z : (p := x - 1; s)
    CaseList(V, Box<Body>, V, V, Box<Body>), // x = [] ? n : (h :: t := x; c)
    Print(Atom, bool, Box<Body>),            // IO.println (toString a); bool: a is a Bool
    Ret(Atom),
    Unreachable,
}

struct Fun {
    name: String,
    params: Vec<V>,
    ret: Ty,
    body: Body,
    owned: Vec<bool>,
}

// ----------------------------------------------------------------------------------------- lowering to the IR

struct CRow<'p> {
    pats: Vec<MP>,
    binds: Vec<(String, V)>,
    body: &'p Expr,
}

struct Lower<'a> {
    sigs: &'a HashMap<String, (usize, Vec<Ty>, Ty)>,
    vtys: &'a mut Vec<Ty>,
    env: Vec<(String, V)>,
    lets: Vec<(V, Rhs)>,
    depth: usize,               // 1 at the body's top level; branches are deeper
    closed: HashMap<String, V>, // closed terms already computed at the top level, for reuse (CSE)
}

// Closed term: only literals and other closed terms. Lean extracts these terms and computes each one only once.
fn closed_key(rhs: &Rhs, closed: &HashMap<String, V>) -> Option<String> {
    let vals: HashSet<V> = closed.values().cloned().collect();
    let atom = |a: &Atom| -> Option<String> {
        match a {
            Atom::Var(v) => {
                if vals.contains(v) {
                    Some(format!("v{}", v))
                } else {
                    None
                }
            }
            Atom::Nat(n) => Some(format!("n{}", n)),
            Atom::Bool(b) => Some(format!("b{}", b)),
            Atom::Nil => Some("nil".to_string()),
        }
    };
    let mut k = String::new();
    let args: Vec<&Atom> = match rhs {
        Rhs::Call(g, a) => {
            k.push_str(format!("call{}", g).as_str());
            a.iter().collect()
        }
        Rhs::Cons(h, t) => {
            k.push_str("cons");
            vec![h, t]
        }
        Rhs::BigLit(d) => return Some(format!("big{}", d)),
        _ => return None,
    };
    for a in args {
        k.push(' ');
        k.push_str(atom(a)?.as_str());
    }
    Some(k)
}

fn is_obj(t: &Ty) -> bool {
    matches!(t, Ty::Nat | Ty::List(_))
}

impl Lower<'_> {
    fn fresh(&mut self, t: Ty) -> V {
        self.vtys.push(t);
        (self.vtys.len() - 1) as V
    }

    fn lookup(&self, n: &str) -> Option<V> {
        let mut i = self.env.len();
        while i > 0 {
            i -= 1;
            if self.env[i].0.as_str() == n {
                return Some(self.env[i].1);
            }
        }
        None
    }

    fn bind(&mut self, rhs: Rhs, t: Ty) -> Atom {
        let key = if self.depth == 1 { closed_key(&rhs, &self.closed) } else { None };
        if let Some(k) = &key {
            if let Some(v) = self.closed.get(k.as_str()) {
                return Atom::Var(*v);
            }
        }
        let x = self.fresh(t);
        self.lets.push((x, rhs));
        if let Some(k) = key {
            self.closed.insert(k, x);
        }
        Atom::Var(x)
    }

    // Body in tail position; also returns the result type.
    fn tail(&mut self, e: &Expr) -> Result<(Body, Ty), String> {
        let saved = std::mem::replace(&mut self.lets, Vec::new());
        self.depth += 1;
        let r = self.tail_core(e);
        self.depth -= 1;
        let mine = std::mem::replace(&mut self.lets, saved);
        let (mut body, t) = r?;
        let mut mine = mine;
        while let Some((x, rhs)) = mine.pop() {
            body = Body::Let(x, rhs, Box::new(body));
        }
        Ok((body, t))
    }

    fn tail_core(&mut self, e: &Expr) -> Result<(Body, Ty), String> {
        match e {
            Expr::If(c, a, b) => {
                let ca = self.val(c)?.0;
                let (t, ty) = self.tail(a)?;
                let (f, _) = self.tail(b)?;
                Ok((Body::If(ca, Box::new(t), Box::new(f)), ty))
            }
            Expr::Match(scruts, arms) => {
                let mut occs: Vec<(V, Ty)> = Vec::new();
                for s in scruts {
                    let (a, t) = self.val(s)?;
                    let v = match a {
                        Atom::Var(v) => v,
                        other => {
                            // matching on a literal: give it a name
                            let x = self.fresh(t.clone());
                            let rhs = match other {
                                Atom::Nat(n) => Rhs::Prim(Prim::Add, vec![Atom::Nat(n), Atom::Nat(0)]),
                                Atom::Bool(b) => Rhs::Prim(Prim::BoolEq, vec![Atom::Bool(b), Atom::Bool(true)]),
                                _ => Rhs::Cons(Atom::Nat(0), Atom::Nil), // does not happen: [] is never scrutinized this way
                            };
                            self.lets.push((x, rhs));
                            x
                        }
                    };
                    occs.push((v, t));
                }
                let mut rows: Vec<CRow> = Vec::new();
                for arm in arms {
                    let mut pats = Vec::new();
                    for p in &arm.pats {
                        pats.push(to_mp(p)?);
                    }
                    rows.push(CRow { pats, binds: Vec::new(), body: &arm.body });
                }
                let (b, t) = self.compile(occs, rows)?;
                Ok((b, t.unwrap_or(Ty::Nat)))
            }
            Expr::Bin(op, a, b) if *op == Op::And || *op == Op::Or => {
                let x = self.val(a)?.0;
                let (y, _) = self.tail(b)?;
                let body = if *op == Op::And {
                    Body::If(x, Box::new(y), Box::new(Body::Ret(Atom::Bool(false))))
                } else {
                    Body::If(x, Box::new(Body::Ret(Atom::Bool(true))), Box::new(y))
                };
                Ok((body, Ty::Bool))
            }
            Expr::Do(stmts) => self.io_block(stmts.iter().collect()),
            Expr::App(f, _) if f.as_str() == "IO.println" => self.io_block(vec![e]), // `main` without `do`
            _ => {
                let (a, t) = self.val(e)?;
                Ok((Body::Ret(a), t))
            }
        }
    }

    // A sequence of `IO.println (toString e)`, the only IO in the subset.
    fn io_block(&mut self, stmts: Vec<&Expr>) -> Result<(Body, Ty), String> {
        let mut items: Vec<(Atom, bool)> = Vec::new();
        for s in stmts {
            let arg = match s {
                Expr::App(f, a) if f.as_str() == "IO.println" && a.len() == 1 => match &a[0] {
                    Expr::App(g, b) if g.as_str() == "toString" && b.len() == 1 => &b[0],
                    _ => return Err("the C backend only accepts `IO.println (toString e)`".to_string()),
                },
                _ => return Err("the C backend only accepts `IO.println (toString e)` in `main`".to_string()),
            };
            let (a, t) = self.val(arg)?;
            items.push((a, t == Ty::Bool));
        }
        let mut body = Body::Ret(Atom::Nil);
        while let Some((a, b)) = items.pop() {
            body = Body::Print(a, b, Box::new(body));
        }
        Ok((body, Ty::Io))
    }

    fn val(&mut self, e: &Expr) -> Result<(Atom, Ty), String> {
        match e {
            Expr::Num(n) => {
                if *n < (1u64 << 63) {
                    Ok((Atom::Nat(*n), Ty::Nat))
                } else {
                    Ok((self.bind(Rhs::BigLit(format!("{}", n)), Ty::Nat), Ty::Nat))
                }
            }
            Expr::BigNum(d) => Ok((self.bind(Rhs::BigLit(d.clone()), Ty::Nat), Ty::Nat)),
            Expr::Bool(b) => Ok((Atom::Bool(*b), Ty::Bool)),
            Expr::Nil => Ok((Atom::Nil, Ty::List(Box::new(Ty::Nat)))),
            Expr::Cons(h, t) => {
                let (ha, ht) = self.val(h)?;
                let (ta, _) = self.val(t)?;
                let lt = Ty::List(Box::new(ht));
                Ok((self.bind(Rhs::Cons(ha, ta), lt.clone()), lt))
            }
            Expr::App(name, args) => {
                if args.is_empty() {
                    if let Some(v) = self.lookup(name.as_str()) {
                        return Ok((Atom::Var(v), self.vtys[v as usize].clone()));
                    }
                }
                let (idx, _, ret) = match self.sigs.get(name.as_str()) {
                    Some(s) => (s.0, s.1.clone(), s.2.clone()),
                    None => return Err(format!("the C backend cannot compile `{}` here", name)),
                };
                let mut atoms: Vec<Atom> = Vec::new();
                for a in args {
                    atoms.push(self.val(a)?.0);
                }
                Ok((self.bind(Rhs::Call(idx, atoms), ret.clone()), ret))
            }
            Expr::Bin(op, a, b) => self.bin(*op, a, b),
            Expr::Not(a) => {
                let (x, _) = self.val(a)?;
                Ok((self.bind(Rhs::Prim(Prim::Not, vec![x]), Ty::Bool), Ty::Bool))
            }
            Expr::If(_, _, _) | Expr::Match(_, _) => {
                let (body, t) = self.tail(e)?;
                Ok((self.bind(Rhs::Join(Box::new(body)), t.clone()), t))
            }
            Expr::Do(_) => Err("`do` can only appear as the body of `main`".to_string()),
        }
    }

    fn bin(&mut self, op: Op, a: &Expr, b: &Expr) -> Result<(Atom, Ty), String> {
        // `&&` and `||` evaluate the second operand only if needed (in Lean, `and`/`or` are macro_inline)
        if op == Op::And || op == Op::Or {
            let (x, _) = self.val(a)?;
            let (y, _) = self.tail(b)?;
            let body = if op == Op::And {
                Body::If(x, Box::new(y), Box::new(Body::Ret(Atom::Bool(false))))
            } else {
                Body::If(x, Box::new(Body::Ret(Atom::Bool(true))), Box::new(y))
            };
            return Ok((self.bind(Rhs::Join(Box::new(body)), Ty::Bool), Ty::Bool));
        }
        let (x, tx) = self.val(a)?;
        let (y, _) = self.val(b)?;
        let (p, args, t) = match op {
            Op::Add => (Prim::Add, vec![x, y], Ty::Nat),
            Op::Sub => (Prim::Sub, vec![x, y], Ty::Nat),
            Op::Mul => (Prim::Mul, vec![x, y], Ty::Nat),
            Op::Div => (Prim::Div, vec![x, y], Ty::Nat),
            Op::Mod => (Prim::Mod, vec![x, y], Ty::Nat),
            Op::Le => (Prim::NatLe, vec![x, y], Ty::Bool),
            Op::Lt => (Prim::NatLt, vec![x, y], Ty::Bool),
            Op::Ge => (Prim::NatLe, vec![y, x], Ty::Bool),
            Op::Gt => (Prim::NatLt, vec![y, x], Ty::Bool),
            Op::Eq | Op::Ne => {
                let p = if tx == Ty::Bool { Prim::BoolEq } else { Prim::NatEq };
                let r = self.bind(Rhs::Prim(p, vec![x, y]), Ty::Bool);
                if op == Op::Eq {
                    return Ok((r, Ty::Bool));
                }
                return Ok((self.bind(Rhs::Prim(Prim::Not, vec![r]), Ty::Bool), Ty::Bool));
            }
            _ => return Err("unexpected operator in the C backend".to_string()),
        };
        Ok((self.bind(Rhs::Prim(p, args), t.clone()), t))
    }

    fn compile(&mut self, occs: Vec<(V, Ty)>, rows: Vec<CRow>) -> Result<(Body, Option<Ty>), String> {
        if rows.is_empty() {
            return Ok((Body::Unreachable, None));
        }
        let col = rows[0].pats.iter().position(|p| !matches!(p, MP::Wild | MP::Var(_)));
        let c = match col {
            Some(c) => c,
            None => {
                let mark = self.env.len();
                for (n, v) in &rows[0].binds {
                    self.env.push((n.clone(), *v));
                }
                let mut k = 0;
                while k < occs.len() {
                    if let MP::Var(n) = &rows[0].pats[k] {
                        self.env.push((n.clone(), occs[k].0));
                    }
                    k += 1;
                }
                let r = self.tail(rows[0].body);
                self.env.truncate(mark);
                let (b, t) = r?;
                return Ok((b, Some(t)));
            }
        };
        let (x, xty) = occs[c].clone();
        let ctors: Vec<u8> = match &xty {
            Ty::Bool => vec![1, 0],
            Ty::Nat => vec![2, 3],
            _ => vec![4, 5],
        };
        let mut branches: Vec<Body> = Vec::new();
        let mut fields_of: Vec<Vec<V>> = Vec::new();
        let mut rty: Option<Ty> = None;
        for k in ctors {
            let mut fields: Vec<(V, Ty)> = Vec::new();
            if k == 3 {
                fields.push((self.fresh(Ty::Nat), Ty::Nat));
            } else if k == 5 {
                let et = match &xty {
                    Ty::List(e) => (**e).clone(),
                    _ => Ty::Nat,
                };
                fields.push((
                    self.fresh(et),
                    match &xty {
                        Ty::List(e) => (**e).clone(),
                        _ => Ty::Nat,
                    },
                ));
                fields.push((self.fresh(xty.clone()), xty.clone()));
            }
            let mut new_rows: Vec<CRow> = Vec::new();
            for row in &rows {
                if let Some(r) = spec(row, c, k, x)? {
                    new_rows.push(r);
                }
            }
            let mut new_occs: Vec<(V, Ty)> = Vec::new();
            let mut j = 0;
            while j < occs.len() {
                if j == c {
                    for f in &fields {
                        new_occs.push(f.clone());
                    }
                } else {
                    new_occs.push(occs[j].clone());
                }
                j += 1;
            }
            let (b, t) = self.compile(new_occs, new_rows)?;
            if rty.is_none() {
                rty = t;
            }
            branches.push(b);
            fields_of.push(fields.iter().map(|f| f.0).collect());
        }
        let second = branches.pop().unwrap();
        let first = branches.pop().unwrap();
        let body = match xty {
            Ty::Bool => Body::If(Atom::Var(x), Box::new(first), Box::new(second)),
            Ty::Nat => Body::CaseNat(x, Box::new(first), fields_of[1][0], Box::new(second)),
            _ => Body::CaseList(x, Box::new(first), fields_of[1][0], fields_of[1][1], Box::new(second)),
        };
        Ok((body, rty))
    }
}

// Constructors: 0 false, 1 true, 2 zero, 3 succ, 4 nil, 5 cons.
fn spec<'p>(row: &CRow<'p>, c: usize, k: u8, x: V) -> Result<Option<CRow<'p>>, String> {
    let arity = match k {
        3 => 1,
        5 => 2,
        _ => 0,
    };
    let mut pats = row.pats.clone();
    let mut binds = row.binds.clone();
    let p = pats.remove(c);
    let mut sub: Vec<MP> = Vec::new();
    match p {
        MP::Wild | MP::Var(_) => {
            if let MP::Var(v) = p {
                binds.push((v, x));
            }
            let mut i = 0;
            while i < arity {
                sub.push(MP::Wild);
                i += 1;
            }
        }
        MP::Bool(b) => {
            if b != (k == 1) {
                return Ok(None);
            }
        }
        MP::Zero => {
            if k != 2 {
                return Ok(None);
            }
        }
        MP::Succ(q) => {
            if k != 3 {
                return Ok(None);
            }
            sub.push(*q);
        }
        MP::Nil => {
            if k != 4 {
                return Ok(None);
            }
        }
        MP::Cons(h, t) => {
            if k != 5 {
                return Ok(None);
            }
            sub.push(*h);
            sub.push(*t);
        }
    }
    let mut i = sub.len();
    while i > 0 {
        i -= 1;
        pats.insert(c, sub.remove(i));
    }
    Ok(Some(CRow { pats, binds, body: row.body }))
}

// ----------------------------------------------------------------------------------------- analyses

fn atom_var(a: &Atom, out: &mut HashSet<V>) {
    if let Atom::Var(v) = a {
        out.insert(*v);
    }
}

// Free variables of a body.
fn fv(b: &Body, out: &mut HashSet<V>) {
    match b {
        Body::Let(x, rhs, rest) => {
            let mut inner = HashSet::new();
            fv(rest, &mut inner);
            inner.remove(x);
            for v in inner {
                out.insert(v);
            }
            match rhs {
                Rhs::Prim(_, args) | Rhs::Call(_, args) => {
                    for a in args {
                        atom_var(a, out);
                    }
                }
                Rhs::Cons(a, c) => {
                    atom_var(a, out);
                    atom_var(c, out);
                }
                Rhs::BigLit(_) => {}
                Rhs::Join(j) => fv(j, out),
            }
        }
        Body::If(a, t, f) => {
            atom_var(a, out);
            fv(t, out);
            fv(f, out);
        }
        Body::CaseNat(x, z, p, s) => {
            out.insert(*x);
            fv(z, out);
            let mut inner = HashSet::new();
            fv(s, &mut inner);
            inner.remove(p);
            for v in inner {
                out.insert(v);
            }
        }
        Body::CaseList(x, n, h, t, c) => {
            out.insert(*x);
            fv(n, out);
            let mut inner = HashSet::new();
            fv(c, &mut inner);
            inner.remove(h);
            inner.remove(t);
            for v in inner {
                out.insert(v);
            }
        }
        Body::Print(a, _, rest) => {
            atom_var(a, out);
            fv(rest, out);
        }
        Body::Ret(a) => atom_var(a, out),
        Body::Unreachable => {}
    }
}

fn fvs(b: &Body) -> HashSet<V> {
    let mut s = HashSet::new();
    fv(b, &mut s);
    s
}

// Is there a `::` in tail position (outside joins) that can reuse the cell?
fn reuse_site(b: &Body) -> bool {
    match b {
        Body::Let(_, Rhs::Cons(_, _), _) => true,
        Body::Let(_, _, rest) => reuse_site(rest),
        Body::If(_, t, f) | Body::CaseNat(_, t, _, f) | Body::CaseList(_, t, _, _, f) => reuse_site(t) || reuse_site(f),
        Body::Print(_, _, rest) => reuse_site(rest),
        _ => false,
    }
}

struct Borrow<'a> {
    owned: &'a [Vec<bool>],
    me: usize,
    req: HashSet<V>,
    parents: Vec<(V, V)>,
    fresh: HashSet<V>,
}

impl Borrow<'_> {
    fn walk(&mut self, b: &Body, in_join: bool) {
        match b {
            Body::Let(x, rhs, rest) => {
                self.fresh.insert(*x);
                match rhs {
                    Rhs::Cons(a, c) => {
                        atom_var(a, &mut self.req);
                        atom_var(c, &mut self.req);
                    }
                    Rhs::Call(g, args) => {
                        let tail_self =
                            *g == self.me && !in_join && matches!(&**rest, Body::Ret(Atom::Var(r)) if r == x);
                        let mut i = 0;
                        while i < args.len() {
                            if let Atom::Var(v) = &args[i] {
                                if self.owned[*g][i] {
                                    self.req.insert(*v);
                                } else if tail_self && (self.fresh.contains(v) || self.req.contains(v)) {
                                    // preserve the tail call: the parameter receives an owned value
                                    self.req.insert(PARAM_MARK + i as V);
                                }
                            }
                            i += 1;
                        }
                    }
                    Rhs::Join(j) => self.walk(j, true),
                    _ => {}
                }
                self.walk(rest, in_join);
            }
            Body::If(_, t, f) => {
                self.walk(t, in_join);
                self.walk(f, in_join);
            }
            Body::CaseNat(_, z, p, s) => {
                self.fresh.insert(*p);
                self.walk(z, in_join);
                self.walk(s, in_join);
            }
            Body::CaseList(x, n, h, t, c) => {
                self.parents.push((*h, *x));
                self.parents.push((*t, *x));
                if !fvs(c).contains(x) && reuse_site(c) {
                    self.req.insert(*x);
                }
                self.walk(n, in_join);
                self.walk(c, in_join);
            }
            Body::Print(_, _, rest) => self.walk(rest, in_join),
            Body::Ret(a) => atom_var(a, &mut self.req),
            Body::Unreachable => {}
        }
    }
}

const PARAM_MARK: V = 0x8000_0000;

fn infer_borrow(funs: &mut [Fun], vtys: &[Ty]) {
    let mut owned: Vec<Vec<bool>> = funs.iter().map(|f| f.params.iter().map(|_| false).collect()).collect();
    loop {
        let mut changed = false;
        let mut fi = 0;
        while fi < funs.len() {
            let mut bw =
                Borrow { owned: &owned, me: fi, req: HashSet::new(), parents: Vec::new(), fresh: HashSet::new() };
            // two passes: the second sees the first one's `req` (for the tail-call rule)
            bw.walk(&funs[fi].body, false);
            bw.walk(&funs[fi].body, false);
            let mut req = bw.req;
            let parents = bw.parents;
            loop {
                let mut grew = false;
                for (child, parent) in &parents {
                    if req.contains(child) && !req.contains(parent) {
                        req.insert(*parent);
                        grew = true;
                    }
                }
                if !grew {
                    break;
                }
            }
            let mut i = 0;
            let mut updates: Vec<usize> = Vec::new();
            while i < funs[fi].params.len() {
                let p = funs[fi].params[i];
                let want = is_obj(&vtys[p as usize]) && (req.contains(&p) || req.contains(&(PARAM_MARK + i as V)));
                if want && !owned[fi][i] {
                    updates.push(i);
                }
                i += 1;
            }
            for i in updates {
                owned[fi][i] = true;
                changed = true;
            }
            fi += 1;
        }
        if !changed {
            break;
        }
    }
    let mut fi = 0;
    while fi < funs.len() {
        funs[fi].owned = owned[fi].clone();
        fi += 1;
    }
}

// ----------------------------------------------------------------------------------------- emitting C

#[derive(Clone)]
struct St {
    owned: Vec<V>,    // sorted, so the output is deterministic
    token: Option<V>, // cell `ru{x}` available for the next `::` in this branch
}

impl St {
    fn has(&self, v: V) -> bool {
        self.owned.contains(&v)
    }
    fn take(&mut self, v: V) {
        self.owned.retain(|x| *x != v);
    }
    fn give(&mut self, v: V) {
        if !self.owned.contains(&v) {
            self.owned.push(v);
            self.owned.sort();
        }
    }
}

struct Emit<'a> {
    funs: &'a [Fun],
    vtys: &'a [Ty],
    me: usize,
    out: String,
    uses_tail_loop: bool,
}

fn cname(name: &str) -> String {
    let mut s = String::from("l_");
    for ch in name.chars() {
        if ch.is_ascii_alphanumeric() {
            s.push(ch);
        } else if ch == '.' {
            s.push_str("__");
        } else {
            s.push_str(format!("_x{:x}_", ch as u32).as_str());
        }
    }
    s
}

fn cty(t: &Ty) -> &'static str {
    match t {
        Ty::Bool => "uint8_t",
        _ => "obj",
    }
}

fn var(v: V) -> String {
    format!("x{}", v)
}

impl Emit<'_> {
    fn line(&mut self, ind: usize, s: &str) {
        let mut i = 0;
        while i < ind {
            self.out.push_str("    ");
            i += 1;
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    fn atom(&self, a: &Atom) -> String {
        match a {
            Atom::Var(v) => var(*v),
            Atom::Nat(n) => format!("((obj){}u)", (*n << 1) | 1),
            Atom::Bool(b) => (if *b { "1" } else { "0" }).to_string(),
            Atom::Nil => "LLL_NIL".to_string(),
        }
    }

    fn obj_var(&self, v: V) -> bool {
        is_obj(&self.vtys[v as usize])
    }

    fn release_dead(&mut self, st: &mut St, needed: &HashSet<V>, ind: usize) {
        let dead: Vec<V> = st.owned.iter().filter(|v| !needed.contains(v)).cloned().collect();
        for v in dead {
            self.line(ind, format!("lll_dec({});", var(v)).as_str());
            st.take(v);
        }
    }

    fn free_token(&mut self, st: &mut St, ind: usize) {
        if let Some(t) = st.token {
            self.line(ind, format!("if (ru{}) lll_free_cell(ru{});", t, t).as_str());
            st.token = None;
        }
    }

    // Consumes `a` (it goes into a constructor, an owned parameter or the result).
    fn consume(&mut self, a: &Atom, st: &mut St, keep: &HashSet<V>, ind: usize) {
        if let Atom::Var(v) = a {
            if !self.obj_var(*v) {
                return;
            }
            if st.has(*v) && !keep.contains(v) {
                st.take(*v); // move
            } else {
                self.line(ind, format!("lll_inc({});", var(*v)).as_str());
            }
        }
    }

    fn body(&mut self, b: &Body, st: &mut St, live: &HashSet<V>, dest: Option<V>, ind: usize) {
        match b {
            Body::Let(x, rhs, rest) => self.let_(*x, rhs, rest, st, live, dest, ind),
            Body::If(a, t, f) => {
                let c = self.atom(a);
                self.line(ind, format!("if ({}) {{", c).as_str());
                self.branch(t, st, live, dest, ind + 1, &[]);
                self.line(ind, "} else {");
                self.branch(f, st, live, dest, ind + 1, &[]);
                self.line(ind, "}");
            }
            Body::CaseNat(x, z, p, s) => {
                self.line(ind, format!("if (lll_nat_is_zero({})) {{", var(*x)).as_str());
                self.branch(z, st, live, dest, ind + 1, &[]);
                self.line(ind, "} else {");
                self.line(ind + 1, format!("obj {} = lll_nat_pred({});", var(*p), var(*x)).as_str());
                self.branch(s, st, live, dest, ind + 1, &[*p]);
                self.line(ind, "}");
            }
            Body::CaseList(x, n, h, t, c) => {
                self.line(ind, format!("if ({} == LLL_NIL) {{", var(*x)).as_str());
                self.branch(n, st, live, dest, ind + 1, &[]);
                self.line(ind, "} else {");
                let mut st2 = st.clone();
                let i2 = ind + 1;
                let mut needed = fvs(c);
                for v in live {
                    needed.insert(*v);
                }
                let hobj = self.obj_var(*h);
                if hobj {
                    self.line(i2, format!("obj {} = lll_head({});", var(*h), var(*x)).as_str());
                } else {
                    self.line(i2, format!("uint8_t {} = (uint8_t)lll_unbox(lll_head({}));", var(*h), var(*x)).as_str());
                }
                self.line(i2, format!("obj {} = lll_tail({});", var(*t), var(*x)).as_str());
                let inc_fields = if hobj {
                    format!("lll_inc({}); lll_inc({});", var(*h), var(*t))
                } else {
                    format!("lll_inc({});", var(*t))
                };
                if st2.has(*x) && !needed.contains(x) {
                    st2.take(*x);
                    if dest.is_none() && st2.token.is_none() && reuse_site(c) {
                        let ru = format!("ru{}", x);
                        self.line(i2, format!("obj {};", ru).as_str());
                        self.line(
                            i2,
                            format!(
                                "if (lll_unique({})) {{ {} = {}; }} else {{ {} lll_dec_shared({}); {} = 0; }}",
                                var(*x),
                                ru,
                                var(*x),
                                inc_fields,
                                var(*x),
                                ru
                            )
                            .as_str(),
                        );
                        st2.token = Some(*x);
                    } else {
                        self.line(
                            i2,
                            format!(
                                "if (lll_unique({})) {{ lll_free_cell({}); }} else {{ {} lll_dec_shared({}); }}",
                                var(*x),
                                var(*x),
                                inc_fields,
                                var(*x)
                            )
                            .as_str(),
                        );
                    }
                    if hobj {
                        st2.give(*h);
                    }
                    st2.give(*t);
                } else if st2.has(*x) {
                    self.line(i2, inc_fields.as_str());
                    if hobj {
                        st2.give(*h);
                    }
                    st2.give(*t);
                }
                self.release_dead(&mut st2, &needed, i2);
                self.body(c, &mut st2, live, dest, i2);
                self.line(ind, "}");
            }
            Body::Print(a, is_bool, rest) => {
                let s = self.atom(a);
                if *is_bool {
                    self.line(ind, format!("lll_println_bool({});", s).as_str());
                } else {
                    self.line(ind, format!("lll_println_nat({});", s).as_str());
                }
                let mut needed = fvs(rest);
                for v in live {
                    needed.insert(*v);
                }
                self.release_dead(st, &needed, ind);
                self.body(rest, st, live, dest, ind);
            }
            Body::Ret(a) => {
                let mut keep = live.clone();
                if dest.is_none() && self.funs[self.me].name.as_str() == "main" {
                    self.release_dead(st, &keep, ind);
                    self.line(ind, "return 0;");
                    return;
                }
                self.consume(a, st, &keep, ind);
                if let Atom::Var(v) = a {
                    keep.insert(*v);
                }
                self.release_dead(st, &keep, ind);
                self.free_token(st, ind);
                let s = self.atom(a);
                match dest {
                    Some(d) => self.line(ind, format!("{} = {};", var(d), s).as_str()),
                    None => self.line(ind, format!("return {};", s).as_str()),
                }
            }
            Body::Unreachable => {
                self.line(ind, "lll_unreachable();");
                match dest {
                    Some(d) => self.line(ind, format!("{} = 0;", var(d)).as_str()),
                    None => self.line(ind, "return 0;"),
                }
            }
        }
    }

    // A branch starts by releasing what died in it; `born` are owned variables created on entry to the branch.
    fn branch(&mut self, b: &Body, st: &St, live: &HashSet<V>, dest: Option<V>, ind: usize, born: &[V]) {
        let mut st2 = st.clone();
        for v in born {
            st2.give(*v);
        }
        let mut needed = fvs(b);
        for v in live {
            needed.insert(*v);
        }
        self.release_dead(&mut st2, &needed, ind);
        self.body(b, &mut st2, live, dest, ind);
    }

    #[allow(clippy::too_many_arguments)]
    fn let_(&mut self, x: V, rhs: &Rhs, rest: &Body, st: &mut St, live: &HashSet<V>, dest: Option<V>, ind: usize) {
        let mut needed = fvs(rest);
        for v in live {
            needed.insert(*v);
        }
        let used = needed.contains(&x);
        needed.remove(&x);
        if let Rhs::Join(j) = rhs {
            let t = &self.vtys[x as usize];
            self.line(ind, format!("{} {};", cty(t), var(x)).as_str());
            let saved_token = st.token;
            st.token = None;
            let mut st2 = st.clone();
            self.body(j, &mut st2, &needed, Some(x), ind);
            // after the join, only those still live stay owned (the branches released the others)
            st.owned.retain(|v| needed.contains(v));
            st.token = saved_token;
            if is_obj(&self.vtys[x as usize]) {
                st.give(x);
            }
        } else if let (Rhs::Call(g, args), None) = (rhs, dest) {
            let is_tail = *g == self.me && matches!(rest, Body::Ret(Atom::Var(r)) if *r == x);
            if is_tail && self.tail_ok(args, st) {
                self.tail_call(args, st, ind);
                return;
            }
            self.plain_let(x, rhs, st, &needed, ind);
        } else {
            self.plain_let(x, rhs, st, &needed, ind);
        }
        if !used && st.has(x) {
            // value never used (the computation stays, for its allocation effect and for fidelity)
            self.line(ind, format!("lll_dec({});", var(x)).as_str());
            st.take(x);
        }
        self.body(rest, st, live, dest, ind);
    }

    fn plain_let(&mut self, x: V, rhs: &Rhs, st: &mut St, needed: &HashSet<V>, ind: usize) {
        let t = self.vtys[x as usize].clone();
        let mut borrowed: HashSet<V> = HashSet::new();
        let expr = match rhs {
            Rhs::Prim(p, args) => {
                for a in args {
                    atom_var(a, &mut borrowed);
                }
                let a: Vec<String> = args.iter().map(|a| self.atom(a)).collect();
                match p {
                    Prim::Add => format!("lll_nat_add({}, {})", a[0], a[1]),
                    Prim::Sub => format!("lll_nat_sub({}, {})", a[0], a[1]),
                    Prim::Mul => format!("lll_nat_mul({}, {})", a[0], a[1]),
                    Prim::Div => format!("lll_nat_div({}, {})", a[0], a[1]),
                    Prim::Mod => format!("lll_nat_mod({}, {})", a[0], a[1]),
                    Prim::NatEq => format!("lll_nat_eq({}, {})", a[0], a[1]),
                    Prim::NatLe => format!("lll_nat_le({}, {})", a[0], a[1]),
                    Prim::NatLt => format!("lll_nat_lt({}, {})", a[0], a[1]),
                    Prim::BoolEq => format!("(uint8_t)({} == {})", a[0], a[1]),
                    Prim::Not => format!("(uint8_t)!{}", a[0]),
                }
            }
            Rhs::Call(g, args) => {
                let owned = self.funs[*g].owned.clone();
                let mut i = 0;
                while i < args.len() {
                    if !owned[i] {
                        atom_var(&args[i], &mut borrowed);
                    }
                    i += 1;
                }
                // consumes the owned ones; any that is also borrowed in this call or stays live gets an inc
                let mut keep = needed.clone();
                for v in &borrowed {
                    keep.insert(*v);
                }
                let mut i = 0;
                while i < args.len() {
                    if owned[i] {
                        let later = args[i + 1..]
                            .iter()
                            .any(|b| matches!((b, &args[i]), (Atom::Var(p), Atom::Var(q)) if p == q));
                        if later {
                            let mut k2 = keep.clone();
                            if let Atom::Var(v) = &args[i] {
                                k2.insert(*v);
                            }
                            self.consume(&args[i], st, &k2, ind);
                        } else {
                            self.consume(&args[i], st, &keep, ind);
                        }
                    }
                    i += 1;
                }
                let a: Vec<String> = args.iter().map(|a| self.atom(a)).collect();
                format!("{}({})", cname(self.funs[*g].name.as_str()), a.join(", "))
            }
            Rhs::Cons(h, tl) => {
                let mut keep = needed.clone();
                if let (Atom::Var(p), Atom::Var(q)) = (h, tl) {
                    if p == q {
                        keep.insert(*p);
                    }
                }
                self.consume(h, st, &keep, ind);
                self.consume(tl, st, needed, ind);
                let hs = match h {
                    Atom::Var(v) if !self.obj_var(*v) => format!("lll_box({})", var(*v)),
                    Atom::Bool(b) => format!("lll_box({})", if *b { 1 } else { 0 }),
                    _ => self.atom(h),
                };
                match st.token {
                    Some(tk) => {
                        st.token = None;
                        format!("lll_cons_reuse(ru{}, {}, {})", tk, hs, self.atom(tl))
                    }
                    None => format!("lll_cons_new({}, {})", hs, self.atom(tl)),
                }
            }
            Rhs::BigLit(d) => format!("lll_nat_lit(\"{}\")", d),
            Rhs::Join(_) => String::new(),
        };
        self.line(ind, format!("{} {} = {};", cty(&t), var(x), expr).as_str());
        if is_obj(&t) {
            st.give(x);
        }
        // borrowed values that died here
        let dead: Vec<V> = borrowed.iter().filter(|v| st.has(**v) && !needed.contains(v)).cloned().collect();
        let mut dead = dead;
        dead.sort();
        for v in dead {
            self.line(ind, format!("lll_dec({});", var(v)).as_str());
            st.take(v);
        }
    }

    fn tail_ok(&self, args: &[Atom], st: &St) -> bool {
        let owned = &self.funs[self.me].owned;
        let mut i = 0;
        while i < args.len() {
            if !owned[i] {
                if let Atom::Var(v) = &args[i] {
                    if st.has(*v) {
                        return false; // an owned temporary in a borrowed parameter would leak
                    }
                }
            }
            i += 1;
        }
        true
    }

    fn tail_call(&mut self, args: &[Atom], st: &mut St, ind: usize) {
        let me = self.me;
        let owned = self.funs[me].owned.clone();
        let params = self.funs[me].params.clone();
        let mut keep: HashSet<V> = HashSet::new();
        // an argument repeated in owned positions needs an extra inc
        let mut i = 0;
        while i < args.len() {
            if owned[i] {
                let later =
                    args[i + 1..].iter().any(|b| matches!((b, &args[i]), (Atom::Var(p), Atom::Var(q)) if p == q));
                let mut k2 = keep.clone();
                if later {
                    if let Atom::Var(v) = &args[i] {
                        k2.insert(*v);
                    }
                }
                self.consume(&args[i], st, &k2, ind);
            } else if let Atom::Var(v) = &args[i] {
                keep.insert(*v);
            }
            i += 1;
        }
        let mut tmps: Vec<String> = Vec::new();
        let mut i = 0;
        while i < args.len() {
            let t = cty(&self.vtys[params[i] as usize]);
            let s = format!("_a{}", i);
            let a = self.atom(&args[i]);
            self.line(ind, format!("{} {} = {};", t, s, a).as_str());
            tmps.push(s);
            i += 1;
        }
        let none: HashSet<V> = HashSet::new();
        self.release_dead(st, &none, ind);
        self.free_token(st, ind);
        let mut i = 0;
        while i < args.len() {
            self.line(ind, format!("{} = {};", var(params[i]), tmps[i]).as_str());
            i += 1;
        }
        self.line(ind, "goto _start;");
        self.uses_tail_loop = true;
    }

    fn function(&mut self, fi: usize) {
        self.me = fi;
        let f = &self.funs[fi];
        let is_main = f.name.as_str() == "main";
        let mut sig = String::new();
        if is_main {
            sig.push_str("int main(void)");
        } else {
            sig.push_str(format!("static {} {}(", cty(&f.ret), cname(f.name.as_str())).as_str());
            let ps: Vec<String> =
                f.params.iter().map(|p| format!("{} {}", cty(&self.vtys[*p as usize]), var(*p))).collect();
            if ps.is_empty() {
                sig.push_str("void");
            } else {
                sig.push_str(ps.join(", ").as_str());
            }
            sig.push(')');
        }
        let mut st = St { owned: Vec::new(), token: None };
        let mut i = 0;
        while i < f.params.len() {
            if f.owned[i] && is_obj(&self.vtys[f.params[i] as usize]) {
                st.give(f.params[i]);
            }
            i += 1;
        }
        let saved = std::mem::replace(&mut self.out, String::new());
        self.uses_tail_loop = false;
        let needed = fvs(&f.body);
        let none: HashSet<V> = HashSet::new();
        self.release_dead(&mut st, &needed, 1);
        let funs = self.funs;
        self.body(&funs[fi].body, &mut st, &none, None, 1);
        let body = std::mem::replace(&mut self.out, saved);
        self.out.push_str(sig.as_str());
        self.out.push_str(" {\n");
        if self.uses_tail_loop {
            self.out.push_str("_start:;\n");
        }
        self.out.push_str(body.as_str());
        self.out.push_str("}\n\n");
    }
}

// Generates the whole C file from the program already checked by the kernel.
pub fn emit(prog: &Program) -> Result<String, String> {
    let mut sigs: HashMap<String, (usize, Vec<Ty>, Ty)> = HashMap::new();
    let mut i = 0;
    while i < prog.funcs.len() {
        let f = &prog.funcs[i];
        let ptys: Vec<Ty> = f.params.iter().map(|p| p.1.clone()).collect();
        sigs.insert(f.name.clone(), (i, ptys, f.ret.clone()));
        i += 1;
    }
    let mut vtys: Vec<Ty> = Vec::new();
    let mut funs: Vec<Fun> = Vec::new();
    for f in &prog.funcs {
        if f.ret == Ty::Io && f.name.as_str() != "main" {
            return Err(format!("the C backend only accepts IO in `main` (`{}`)", f.name));
        }
        let mut lw =
            Lower { sigs: &sigs, vtys: &mut vtys, env: Vec::new(), lets: Vec::new(), depth: 0, closed: HashMap::new() };
        let mut params: Vec<V> = Vec::new();
        for (n, t) in &f.params {
            let v = lw.fresh(t.clone());
            lw.env.push((n.clone(), v));
            params.push(v);
        }
        let (body, _) = match lw.tail(&f.body) {
            Ok(b) => b,
            Err(e) => return Err(format!("in `{}`: {}", f.name, e)),
        };
        let owned = params.iter().map(|_| false).collect();
        funs.push(Fun { name: f.name.clone(), params, ret: f.ret.clone(), body, owned });
    }
    infer_borrow(&mut funs, &vtys);
    let mut out = String::from("/* generated by lll */\n#include \"lll.h\"\n\n");
    for f in &funs {
        if f.name.as_str() == "main" {
            continue;
        }
        let ps: Vec<String> = f.params.iter().map(|p| cty(&vtys[*p as usize]).to_string()).collect();
        let ps = if ps.is_empty() { "void".to_string() } else { ps.join(", ") };
        out.push_str(format!("static {} {}({});\n", cty(&f.ret), cname(f.name.as_str()), ps).as_str());
    }
    out.push('\n');
    let mut em = Emit { funs: &funs, vtys: &vtys, me: 0, out: String::new(), uses_tail_loop: false };
    let mut fi = 0;
    while fi < funs.len() {
        em.function(fi);
        fi += 1;
    }
    out.push_str(em.out.as_str());
    let _ = Nat::zero();
    Ok(out)
}
