// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// The lll kernel: a dependent type theory in the style of the Lean 4 kernel.
//
// Universe parameters, Π, λ, let, constants, inductive types with generated recursors, beta, delta, iota and
// zeta reduction, definitional equality with lazy delta, eta and proof irrelevance, and Nat literals with
// accelerated operations (like GMP in the Lean kernel). Every definition, including the prelude's, goes through here.

use crate::nat::Nat;
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

// ------------------------------------------------------------------------------------------- universes

#[derive(Clone, PartialEq)]
pub enum Level {
    Zero,
    Succ(Rc<Level>),
    Max(Rc<Level>, Rc<Level>),
    IMax(Rc<Level>, Rc<Level>),
    Param(u32),
}

pub fn lsucc(l: &Level) -> Level {
    Level::Succ(Rc::new(l.clone()))
}

pub fn lmax(a: &Level, b: &Level) -> Level {
    Level::Max(Rc::new(a.clone()), Rc::new(b.clone()))
}

pub fn limax(a: &Level, b: &Level) -> Level {
    Level::IMax(Rc::new(a.clone()), Rc::new(b.clone()))
}

pub fn lnum(n: u64) -> Level {
    let mut l = Level::Zero;
    let mut i = 0;
    while i < n {
        l = lsucc(&l);
        i += 1;
    }
    l
}

#[cfg(test)]
fn ldepth(l: &Level) -> u64 {
    match l {
        Level::Zero => 0,
        Level::Param(_) => 0,
        Level::Succ(a) => 1 + ldepth(a),
        Level::Max(a, b) => ldepth(a) + ldepth(b),
        Level::IMax(a, b) => ldepth(a) + ldepth(b),
    }
}

// One more than the largest parameter index in l (0 if none).
fn lnparams(l: &Level) -> u32 {
    match l {
        Level::Zero => 0,
        Level::Param(i) => *i + 1,
        Level::Succ(a) => lnparams(a),
        Level::Max(a, b) | Level::IMax(a, b) => {
            let (x, y) = (lnparams(a), lnparams(b));
            if x > y {
                x
            } else {
                y
            }
        }
    }
}

// The parameters occurring in l, each once.
#[cfg(test)]
fn lparams_of(l: &Level, out: &mut Vec<u32>) {
    match l {
        Level::Zero => {}
        Level::Param(i) => {
            if !out.contains(i) {
                out.push(*i);
            }
        }
        Level::Succ(a) => lparams_of(a, out),
        Level::Max(a, b) | Level::IMax(a, b) => {
            lparams_of(a, out);
            lparams_of(b, out);
        }
    }
}

// A universe without `imax` is the function max(c, max_p (p + k_p)). Flattens l (under k successors) into the constant c
// and the offsets k_p; false if an `imax` does not reduce to a `max` or to zero.
fn lflat(l: &Level, k: u64, c: &mut u64, ps: &mut Vec<(u32, u64)>) -> bool {
    match l {
        Level::Zero => {
            if k > *c {
                *c = k;
            }
            true
        }
        Level::Param(p) => {
            for e in ps.iter_mut() {
                if e.0 == *p {
                    if k > e.1 {
                        e.1 = k;
                    }
                    return true;
                }
            }
            ps.push((*p, k));
            true
        }
        Level::Succ(a) => lflat(a, k + 1, c, ps),
        Level::Max(a, b) => lflat(a, k, c, ps) && lflat(b, k, c, ps),
        Level::IMax(a, b) => {
            if level_is_zero(b) {
                lflat(&Level::Zero, k, c, ps)
            } else if level_never_zero(b) {
                lflat(a, k, c, ps) && lflat(b, k, c, ps)
            } else {
                false
            }
        }
    }
}

// Decides a == b (mode 0) or a >= b (mode 1) for universes without `imax`, exactly: with a = max(c, max_p (p + k_p)),
// the offset of p is read off by making p large, and the constant matters only above every offset (all parameters 0).
// None if some `imax` remains.
fn lcompare_flat(a: &Level, b: &Level, mode: u32) -> Option<bool> {
    let (mut ca, mut cb) = (0u64, 0u64);
    let mut pa: Vec<(u32, u64)> = Vec::new();
    let mut pb: Vec<(u32, u64)> = Vec::new();
    if !lflat(a, 0, &mut ca, &mut pa) || !lflat(b, 0, &mut cb, &mut pb) {
        return None;
    }
    let low = |c: u64, ps: &Vec<(u32, u64)>| ps.iter().fold(c, |m, e| if e.1 > m { e.1 } else { m });
    let off = |ps: &Vec<(u32, u64)>, p: u32| ps.iter().find(|e| e.0 == p).map(|e| e.1);
    for (p, kb) in pb.iter() {
        match off(&pa, *p) {
            Some(ka) if ka == *kb || (mode == 1 && ka > *kb) => {}
            _ => return Some(false),
        }
    }
    if mode == 0 {
        Some(pa.len() == pb.len() && low(ca, &pa) == low(cb, &pb))
    } else {
        Some(low(ca, &pa) >= low(cb, &pb))
    }
}

// The value of l with the parameters ps[i] set to assign[i].
#[cfg(test)]
fn leval(l: &Level, ps: &[u32], assign: &[u64]) -> u64 {
    match l {
        Level::Zero => 0,
        Level::Param(i) => ps.iter().position(|p| p == i).map_or(0, |k| assign[k]),
        Level::Succ(a) => leval(a, ps, assign) + 1,
        Level::Max(a, b) => {
            let x = leval(a, ps, assign);
            let y = leval(b, ps, assign);
            if x > y {
                x
            } else {
                y
            }
        }
        Level::IMax(a, b) => {
            let y = leval(b, ps, assign);
            if y == 0 {
                0
            } else {
                let x = leval(a, ps, assign);
                if x > y {
                    x
                } else {
                    y
                }
            }
        }
    }
}

// A level is a maximum of such terms: `p + k` (`k` without a parameter) where every clause of `conds` holds a nonzero
// parameter, and 0 elsewhere. That is all `imax u v` needs, since whether v is zero depends on one clause: v is nonzero
// where one of some parameters is.
struct LTerm {
    conds: Vec<Vec<u32>>,
    p: Option<u32>,
    k: u64,
}

// The parameters of which one must be nonzero for l to be, for l neither zero nor never zero.
fn nonzero_params(l: &Level, out: &mut Vec<u32>) {
    match l {
        Level::Zero | Level::Succ(_) => {}
        Level::Param(p) => {
            if !out.contains(p) {
                out.push(*p);
            }
        }
        Level::Max(a, b) => {
            nonzero_params(a, out);
            nonzero_params(b, out);
        }
        Level::IMax(_, b) => nonzero_params(b, out),
    }
}

fn subset(a: &[u32], b: &[u32]) -> bool {
    a.iter().all(|p| b.contains(p))
}

// Adds the terms of l under k successors, where `conds` hold.
fn lterms(l: &Level, k: u64, conds: &[Vec<u32>], out: &mut Vec<LTerm>) {
    match l {
        Level::Zero => out.push(LTerm { conds: conds.to_vec(), p: None, k }),
        Level::Param(p) => out.push(LTerm { conds: conds.to_vec(), p: Some(*p), k }),
        Level::Succ(a) => lterms(a, k + 1, conds, out),
        Level::Max(a, b) => {
            lterms(a, k, conds, out);
            lterms(b, k, conds, out);
        }
        Level::IMax(a, b) => {
            lterms(b, k, conds, out);
            if level_never_zero(b) {
                lterms(a, k, conds, out);
            } else if !level_is_zero(b) {
                let mut c = Vec::new();
                nonzero_params(b, &mut c);
                if conds.iter().any(|d| subset(d, &c)) {
                    return lterms(a, k, conds, out);
                }
                let mut cs: Vec<Vec<u32>> = conds.iter().filter(|d| !subset(&c, d)).cloned().collect();
                cs.push(c);
                lterms(a, k, &cs, out);
            }
        }
    }
}

fn holds(conds: &[Vec<u32>], nonzero: &[u32]) -> bool {
    conds.iter().all(|c| c.iter().any(|p| nonzero.contains(p)))
}

// t <= max(ls) for all values. Usually one term of ls is as large wherever t's conditions hold; otherwise every way
// to meet them is looked at.
fn lterm_le(t: &LTerm, ls: &[LTerm]) -> bool {
    ls.iter().any(|s| s.p == t.p && s.k >= t.k && s.conds.iter().all(|c| t.conds.iter().any(|d| subset(d, c))))
        || lterm_le_from(t, ls, 0, &mut Vec::new())
}

// The same where `nonzero`, which meets t's first i conditions, are nonzero. Levels are monotone, so the least values
// decide: 1 for the parameters in `nonzero` and 0 for the others, but for t's own parameter, which may be large (then
// only a term with that parameter is as large as t).
fn lterm_le_from(t: &LTerm, ls: &[LTerm], i: usize, nonzero: &mut Vec<u32>) -> bool {
    if i < t.conds.len() {
        if t.conds[i].iter().any(|p| nonzero.contains(p)) {
            return lterm_le_from(t, ls, i + 1, nonzero);
        }
        for p in &t.conds[i] {
            nonzero.push(*p);
            let r = lterm_le_from(t, ls, i + 1, nonzero);
            nonzero.pop();
            if !r {
                return false;
            }
        }
        return true;
    }
    let own = t.p.is_some_and(|p| nonzero.contains(&p));
    let least = |s: &LTerm| s.k + s.p.is_some_and(|p| nonzero.contains(&p)) as u64;
    if !own && !ls.iter().any(|s| least(s) >= t.k && holds(&s.conds, nonzero)) && t.k > 0 {
        return false;
    }
    if t.p.is_none() {
        return true;
    }
    nonzero.extend(t.p);
    let r = ls.iter().any(|s| s.p == t.p && s.k >= t.k && holds(&s.conds, nonzero));
    nonzero.pop();
    r
}

// Decides a == b (mode 0) or a >= b (mode 1) for all values of the parameters, exactly.
fn lcompare(a: &Level, b: &Level, mode: u32) -> bool {
    if let Some(r) = lcompare_flat(a, b, mode) {
        return r;
    }
    let (mut ta, mut tb) = (Vec::new(), Vec::new());
    lterms(a, 0, &[], &mut ta);
    lterms(b, 0, &[], &mut tb);
    tb.iter().all(|t| lterm_le(t, &ta)) && (mode == 1 || ta.iter().all(|t| lterm_le(t, &tb)))
}

// The reference procedure: every assignment of the n occurring parameters in 0..=n(K+1), where K bounds the
// successors. Both sides only compare parameters plus offsets at most K with each other and with constants at most K,
// and test parameters for zero (imax). Sorting any assignment's distinct values and shrinking every gap above K+1
// (the one from 0 included) to K+1 keeps all those comparisons, and the values then fit in 0..=n(K+1).
// (Values up to K+1 only, as before, miss cases: `v` and `imax u v` agree there but differ at u = 2, v = 1.)
#[cfg(test)]
fn lcompare_enum(a: &Level, b: &Level, mode: u32) -> bool {
    let mut ps: Vec<u32> = Vec::new();
    lparams_of(a, &mut ps);
    lparams_of(b, &mut ps);
    let np = ps.len();
    let k = (np as u64) * (ldepth(a) + ldepth(b) + 1);
    let mut assign: Vec<u64> = vec![0; np];
    loop {
        let x = leval(a, &ps, &assign);
        let y = leval(b, &ps, &assign);
        let ok = if mode == 0 { x == y } else { x >= y };
        if !ok {
            return false;
        }
        // next assignment
        let mut j = 0;
        loop {
            if j == np {
                return true;
            }
            if assign[j] < k {
                assign[j] += 1;
                break;
            }
            assign[j] = 0;
            j += 1;
        }
    }
}

pub fn level_eq(a: &Level, b: &Level) -> bool {
    if a == b {
        return true;
    }
    lcompare(a, b, 0)
}

pub fn level_geq(a: &Level, b: &Level) -> bool {
    lcompare(a, b, 1)
}

// Zero under every assignment of the parameters (the Lean kernel's `normalizes_to_zero`; exact, since `imax a b` is
// zero exactly when `b` is).
pub fn level_is_zero(l: &Level) -> bool {
    match l {
        Level::Zero => true,
        Level::Param(_) | Level::Succ(_) => false,
        Level::Max(a, b) => level_is_zero(a) && level_is_zero(b),
        Level::IMax(_, b) => level_is_zero(b),
    }
}

// Nonzero under every assignment (the Lean kernel's `is_not_zero`, also exact).
pub fn level_never_zero(l: &Level) -> bool {
    match l {
        Level::Zero | Level::Param(_) => false,
        Level::Succ(_) => true,
        Level::Max(a, b) => level_never_zero(a) || level_never_zero(b),
        Level::IMax(_, b) => level_never_zero(b),
    }
}

pub fn level_inst(l: &Level, s: &[Level]) -> Level {
    match l {
        Level::Zero => Level::Zero,
        Level::Param(i) => {
            if (*i as usize) < s.len() {
                s[*i as usize].clone()
            } else {
                l.clone()
            }
        }
        Level::Succ(a) => lsucc(&level_inst(a, s)),
        Level::Max(a, b) => lmax(&level_inst(a, s), &level_inst(b, s)),
        Level::IMax(a, b) => limax(&level_inst(a, s), &level_inst(b, s)),
    }
}

// A constant's universe parameters are either positions (`ps` empty: Param(i) is the i-th) or the ids in `ps`, in
// order (declarations read from an export keep the file's names: their terms are shared as read, not copied).
pub fn level_subst(l: &Level, ps: &[u32], s: &[Level]) -> Level {
    if ps.is_empty() {
        return level_inst(l, s);
    }
    match l {
        Level::Zero => Level::Zero,
        Level::Param(i) => match ps.iter().position(|p| p == i) {
            Some(k) if k < s.len() => s[k].clone(),
            _ => l.clone(),
        },
        Level::Succ(a) => lsucc(&level_subst(a, ps, s)),
        Level::Max(a, b) => lmax(&level_subst(a, ps, s), &level_subst(b, ps, s)),
        Level::IMax(a, b) => limax(&level_subst(a, ps, s), &level_subst(b, ps, s)),
    }
}

// Every parameter of l is one of ps.
fn params_in(l: &Level, ps: &[u32]) -> bool {
    match l {
        Level::Zero => true,
        Level::Param(i) => ps.contains(i),
        Level::Succ(a) => params_in(a, ps),
        Level::Max(a, b) | Level::IMax(a, b) => params_in(a, ps) && params_in(b, ps),
    }
}

fn lhash(l: &Level) -> u64 {
    match l {
        Level::Zero => 7,
        Level::Param(i) => mix(11, *i as u64),
        Level::Succ(a) => mix(13, lhash(a)),
        Level::Max(a, b) => mix(mix(17, lhash(a)), lhash(b)),
        Level::IMax(a, b) => mix(mix(19, lhash(a)), lhash(b)),
    }
}

pub fn show_level(l: &Level, names: &[String]) -> String {
    match l {
        Level::Zero => "0".to_string(),
        Level::Param(i) => {
            if (*i as usize) < names.len() {
                names[*i as usize].clone()
            } else {
                format!("u{}", i)
            }
        }
        Level::Succ(a) => format!("{}+1", show_level(a, names)),
        Level::Max(a, b) => format!("(max {} {})", show_level(a, names), show_level(b, names)),
        Level::IMax(a, b) => format!("(imax {} {})", show_level(a, names), show_level(b, names)),
    }
}

// ------------------------------------------------------------------------------------------- terms

// Combines a hash with a value; a bijection in each argument when the other is fixed (rotation, xor, multiplication
// by an odd constant, xorshift), so two terms that differ in one child never collide because of the combination.
fn mix(h: u64, x: u64) -> u64 {
    let v = (h.rotate_left(26) ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    v ^ (v >> 29)
}

pub type E = Rc<Expr>;

// 32 bytes, so a node with its reference counts takes 48 (Lean's take 32 to 48): the binder depth, two flags and the
// hash share one word, like Lean 4's `Expr.Data`, and the rare wide cases (`let`, `Sort`) live behind a pointer.
// The hash has 42 bits: hashes are structural, so a collision between two terms is inherited by every term built over
// them the same way, and with 32 bits the long chains of a computation (`acc + 1 + 1 ...`) collided and made each
// cache lookup walk the chain.
pub struct Expr {
    pub k: K,
    // bits 0..20: 1 + the largest loose de Bruijn index (20 bits, as in Lean); bit 20: has a free variable;
    // bit 21: has a universe parameter; bits 22..64: hash
    meta: u64,
}

const LBR_BITS: u32 = 20;
const LBR_MAX: u32 = (1 << LBR_BITS) - 1;
const FV_BIT: u64 = 1 << LBR_BITS;
const LP_BIT: u64 = 1 << (LBR_BITS + 1);
const HASH_SHIFT: u32 = LBR_BITS + 2;

impl Expr {
    #[inline]
    pub fn lbr(&self) -> u32 {
        (self.meta as u32) & LBR_MAX
    }
    #[inline]
    pub fn fv(&self) -> bool {
        self.meta & FV_BIT != 0
    }
    #[inline]
    pub fn lp(&self) -> bool {
        self.meta & LP_BIT != 0
    }
    // Spread over 64 bits: hash tables take their bucket and their tag from different ends.
    #[inline]
    pub fn hash(&self) -> u64 {
        (self.meta >> HASH_SHIFT).wrapping_mul(0x9E37_79B9_7F4A_7C15)
    }
}

fn node(k: K, lbr: u32, fv: bool, lp: bool, h: u64) -> E {
    if lbr > LBR_MAX {
        // a loose bound variable under more than a million binders: refuse rather than wrap around (as Lean does)
        eprintln!("error: term nested too deeply");
        std::process::exit(1);
    }
    let meta =
        lbr as u64 | (if fv { FV_BIT } else { 0 }) | (if lp { LP_BIT } else { 0 }) | ((h >> HASH_SHIFT) << HASH_SHIFT);
    Rc::new(Expr { k, meta })
}

pub enum K {
    BVar(u32),
    FVar(u32),
    Sort(Rc<Level>),
    Const(u32, Rc<Vec<Level>>),
    App(E, E),
    Lam(E, E),
    Pi(E, E),
    Let(Box<(E, E, E)>), // type, value, body
    Lit(Nat),
    Str(Rc<String>), // string literal: `String.ofList [Char.ofNat c, ...]` when it has to be taken apart
    Bytes(Rc<Vec<u8>>), // byte array literal (Lean 4.38): `ByteArray.mk (Array.mk [UInt8.ofNat b, ...])`
    Proj(u32, u32, E), // field i of a structure (single-constructor inductive, no indices)
}

fn level_has_param(l: &Level) -> bool {
    lnparams(l) > 0
}

pub fn mk_bvar(i: u32) -> E {
    node(K::BVar(i), i + 1, false, false, mix(23, i as u64))
}

pub fn mk_fvar(i: u32) -> E {
    node(K::FVar(i), 0, true, false, mix(29, i as u64))
}

pub fn mk_sort(l: Level) -> E {
    let h = mix(31, lhash(&l));
    let lp = level_has_param(&l);
    node(K::Sort(Rc::new(l)), 0, false, lp, h)
}

pub fn mk_const(c: u32, ls: Rc<Vec<Level>>) -> E {
    let mut h = mix(37, c as u64);
    let mut lp = false;
    for l in ls.iter() {
        h = mix(h, lhash(l));
        if level_has_param(l) {
            lp = true;
        }
    }
    node(K::Const(c, ls), 0, false, lp, h)
}

pub fn mk_const0(c: u32) -> E {
    mk_const(c, Rc::new(Vec::new()))
}

fn umax(a: u32, b: u32) -> u32 {
    if a > b {
        a
    } else {
        b
    }
}

fn under(b: u32) -> u32 {
    if b > 0 {
        b - 1
    } else {
        0
    }
}

pub fn mk_app(f: E, a: E) -> E {
    let lbr = umax(f.lbr(), a.lbr());
    let fv = f.fv() || a.fv();
    let lp = f.lp() || a.lp();
    let h = mix(mix(41, f.hash()), a.hash());
    node(K::App(f, a), lbr, fv, lp, h)
}

pub fn mk_lam(t: E, b: E) -> E {
    let lbr = umax(t.lbr(), under(b.lbr()));
    let fv = t.fv() || b.fv();
    let lp = t.lp() || b.lp();
    let h = mix(mix(43, t.hash()), b.hash());
    node(K::Lam(t, b), lbr, fv, lp, h)
}

pub fn mk_pi(t: E, b: E) -> E {
    let lbr = umax(t.lbr(), under(b.lbr()));
    let fv = t.fv() || b.fv();
    let lp = t.lp() || b.lp();
    let h = mix(mix(47, t.hash()), b.hash());
    node(K::Pi(t, b), lbr, fv, lp, h)
}

pub fn mk_let(t: E, v: E, b: E) -> E {
    let lbr = umax(umax(t.lbr(), v.lbr()), under(b.lbr()));
    let fv = t.fv() || v.fv() || b.fv();
    let lp = t.lp() || v.lp() || b.lp();
    let h = mix(mix(mix(53, t.hash()), v.hash()), b.hash());
    node(K::Let(Box::new((t, v, b))), lbr, fv, lp, h)
}

pub fn mk_lit(n: Nat) -> E {
    let h = match &n {
        Nat::Small(x) => mix(59, *x),
        Nat::Big(_) => mix(61, n.hash64()),
    };
    node(K::Lit(n), 0, false, false, h)
}

pub fn mk_str(s: Rc<String>) -> E {
    let mut h: u64 = 71;
    for b in s.bytes() {
        h = mix(h, b as u64);
    }
    node(K::Str(s), 0, false, false, h)
}

pub fn mk_bytes(b: Rc<Vec<u8>>) -> E {
    let mut h: u64 = 73;
    for x in b.iter() {
        h = mix(h, *x as u64);
    }
    node(K::Bytes(b), 0, false, false, h)
}

pub fn mk_proj(s: u32, i: u32, e: E) -> E {
    let h = mix(mix(mix(67, s as u64), i as u64), e.hash());
    let (lbr, fv, lp) = (e.lbr(), e.fv(), e.lp());
    node(K::Proj(s, i, e), lbr, fv, lp, h)
}

pub fn mk_app_n(f: &E, args: &[E]) -> E {
    let mut r = f.clone();
    for a in args {
        r = mk_app(r, a.clone());
    }
    r
}

// f a1 .. an  ->  (f, [a1, .., an])
pub fn spine(e: &E) -> (E, Vec<E>) {
    let mut n = 0;
    let mut p = e;
    while let K::App(f, _) = &p.k {
        n += 1;
        p = f;
    }
    let mut args: Vec<E> = Vec::with_capacity(n);
    let mut cur = e.clone();
    loop {
        let next = match &cur.k {
            K::App(f, a) => {
                args.push(a.clone());
                f.clone()
            }
            _ => break,
        };
        cur = next;
    }
    args.reverse();
    (cur, args)
}

pub fn head_const(e: &E) -> Option<u32> {
    let mut cur = e;
    loop {
        match &cur.k {
            K::App(f, _) => cur = f,
            K::Const(c, _) => return Some(*c),
            _ => return None,
        }
    }
}

// Structural equality. Terms are graphs, and two copies of one (equal, at different addresses) can be huge as trees, so
// the pairs of shared nodes found equal are remembered, as in the Lean kernel's `expr_eq_fn`: each pair is compared
// once. Only equal pairs are kept; a difference ends the comparison, and nearly always shows in the hashes.
pub fn expr_eq(a: &E, b: &E) -> bool {
    let mut seen = None;
    eq_core(a, b, &mut seen)
}

fn eq_core(a: &E, b: &E, seen: &mut Option<HashSet<(usize, usize)>>) -> bool {
    if Rc::ptr_eq(a, b) {
        return true;
    }
    if a.hash() != b.hash() {
        return false;
    }
    let pair = if shared(a) && shared(b) { Some((Rc::as_ptr(a) as usize, Rc::as_ptr(b) as usize)) } else { None };
    if let (Some(p), Some(s)) = (pair, seen.as_ref()) {
        if s.contains(&p) {
            return true;
        }
    }
    let r = match (&a.k, &b.k) {
        (K::BVar(x), K::BVar(y)) => x == y,
        (K::FVar(x), K::FVar(y)) => x == y,
        (K::Sort(x), K::Sort(y)) => x == y,
        (K::Const(x, xs), K::Const(y, ys)) => x == y && xs[..] == ys[..],
        (K::App(f, x), K::App(g, y)) => eq_core(f, g, seen) && eq_core(x, y, seen),
        (K::Lam(t, x), K::Lam(u, y)) => eq_core(t, u, seen) && eq_core(x, y, seen),
        (K::Pi(t, x), K::Pi(u, y)) => eq_core(t, u, seen) && eq_core(x, y, seen),
        (K::Let(p), K::Let(q)) => eq_core(&p.0, &q.0, seen) && eq_core(&p.1, &q.1, seen) && eq_core(&p.2, &q.2, seen),
        (K::Lit(x), K::Lit(y)) => x.eq(y),
        (K::Str(x), K::Str(y)) => x == y,
        (K::Bytes(x), K::Bytes(y)) => x == y,
        (K::Proj(s, i, x), K::Proj(t, j, y)) => s == t && i == j && eq_core(x, y, seen),
        _ => false,
    };
    if r {
        if let Some(p) = pair {
            seen.get_or_insert_with(HashSet::new).insert(p);
        }
    }
    r
}

// Substitutions keep sharing: a node with more than one reference is rewritten once per binder depth (like the
// Lean kernel's `replace_rec_fn` cache). Without this, terms that are small as graphs but huge as trees (proofs
// produced by tactics) blow up.
// Substitution caches, by node address (and binder offset): SipHash, the default, cost more than the lookups saved.
pub type SCache = HashMap<(usize, u32), E, std::hash::BuildHasherDefault<AddrHasher>>;

#[derive(Default)]
pub struct AddrHasher(u64);

impl std::hash::Hasher for AddrHasher {
    // the table takes its bucket from the low bits and its tag from the top ones: spread both
    fn finish(&self) -> u64 {
        let x = self.0.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        x ^ (x >> 32)
    }
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.0 = self.0.rotate_left(8) ^ (*b as u64);
        }
    }
    fn write_usize(&mut self, x: usize) {
        self.0 = self.0.rotate_left(17) ^ (x as u64);
    }
    fn write_u32(&mut self, x: u32) {
        self.0 = self.0.rotate_left(17) ^ (x as u64);
    }
}

pub fn shared(e: &E) -> bool {
    Rc::strong_count(e) > 1 && matches!(e.k, K::App(_, _) | K::Lam(_, _) | K::Pi(_, _) | K::Let(_) | K::Proj(_, _, _))
}

// Replaces bound variables 0..n-1 (above `off`) with vals; vals[n-1] is the one with index 0. vals are closed.
fn inst_core(e: &E, off: u32, vals: &[E], cache: &mut SCache) -> E {
    if e.lbr() <= off {
        return e.clone();
    }
    let n = vals.len() as u32;
    if let K::BVar(i) = &e.k {
        let i = *i;
        return if i < off {
            e.clone()
        } else if i - off < n {
            vals[(n - 1 - (i - off)) as usize].clone()
        } else {
            mk_bvar(i - n)
        };
    }
    let key = (Rc::as_ptr(e) as usize, off);
    let sh = shared(e);
    if sh {
        if let Some(r) = cache.get(&key) {
            return r.clone();
        }
    }
    let r = match &e.k {
        K::App(f, a) => mk_app(inst_core(f, off, vals, cache), inst_core(a, off, vals, cache)),
        K::Lam(t, b) => mk_lam(inst_core(t, off, vals, cache), inst_core(b, off + 1, vals, cache)),
        K::Pi(t, b) => mk_pi(inst_core(t, off, vals, cache), inst_core(b, off + 1, vals, cache)),
        K::Let(lx) => {
            let (t, v, b) = (&lx.0, &lx.1, &lx.2);
            mk_let(inst_core(t, off, vals, cache), inst_core(v, off, vals, cache), inst_core(b, off + 1, vals, cache))
        }
        K::Proj(s, i, x) => mk_proj(*s, *i, inst_core(x, off, vals, cache)),
        _ => e.clone(),
    };
    if sh {
        cache.insert(key, r.clone());
    }
    r
}

pub fn instantiate(e: &E, vals: &[E]) -> E {
    if vals.is_empty() || e.lbr() == 0 {
        return e.clone();
    }
    let mut cache: SCache = HashMap::default();
    inst_core(e, 0, vals, &mut cache)
}

pub fn instantiate1(e: &E, v: &E) -> E {
    if e.lbr() == 0 {
        return e.clone();
    }
    let vals = vec![v.clone()];
    let mut cache: SCache = HashMap::default();
    inst_core(e, 0, &vals, &mut cache)
}

// Replaces the FVars fvs[j] with BVar(off + n - 1 - j).
fn abst_core(e: &E, off: u32, fvs: &[u32], cache: &mut SCache) -> E {
    if !e.fv() {
        return e.clone();
    }
    if let K::FVar(id) = &e.k {
        let n = fvs.len();
        let mut j = n;
        while j > 0 {
            j -= 1;
            if fvs[j] == *id {
                return mk_bvar(off + (n - 1 - j) as u32);
            }
        }
        return e.clone();
    }
    let key = (Rc::as_ptr(e) as usize, off);
    let sh = shared(e);
    if sh {
        if let Some(r) = cache.get(&key) {
            return r.clone();
        }
    }
    let r = match &e.k {
        K::App(f, a) => mk_app(abst_core(f, off, fvs, cache), abst_core(a, off, fvs, cache)),
        K::Lam(t, b) => mk_lam(abst_core(t, off, fvs, cache), abst_core(b, off + 1, fvs, cache)),
        K::Pi(t, b) => mk_pi(abst_core(t, off, fvs, cache), abst_core(b, off + 1, fvs, cache)),
        K::Let(lx) => {
            let (t, v, b) = (&lx.0, &lx.1, &lx.2);
            mk_let(abst_core(t, off, fvs, cache), abst_core(v, off, fvs, cache), abst_core(b, off + 1, fvs, cache))
        }
        K::Proj(s, i, x) => mk_proj(*s, *i, abst_core(x, off, fvs, cache)),
        _ => e.clone(),
    };
    if sh {
        cache.insert(key, r.clone());
    }
    r
}

pub fn abstract_fvars(e: &E, fvs: &[u32]) -> E {
    if !e.fv() || fvs.is_empty() {
        return e.clone();
    }
    let mut cache: SCache = HashMap::default();
    abst_core(e, 0, fvs, &mut cache)
}

fn inst_lp_core(e: &E, ps: &[u32], s: &[Level], cache: &mut SCache) -> E {
    if !e.lp() {
        return e.clone();
    }
    let key = (Rc::as_ptr(e) as usize, 0);
    let sh = shared(e);
    if sh {
        if let Some(r) = cache.get(&key) {
            return r.clone();
        }
    }
    let r = match &e.k {
        K::Sort(l) => mk_sort(level_subst(l, ps, s)),
        K::Const(c, ls) => {
            let mut v = Vec::with_capacity(ls.len());
            for l in ls.iter() {
                v.push(level_subst(l, ps, s));
            }
            mk_const(*c, Rc::new(v))
        }
        K::App(f, a) => mk_app(inst_lp_core(f, ps, s, cache), inst_lp_core(a, ps, s, cache)),
        K::Lam(t, b) => mk_lam(inst_lp_core(t, ps, s, cache), inst_lp_core(b, ps, s, cache)),
        K::Pi(t, b) => mk_pi(inst_lp_core(t, ps, s, cache), inst_lp_core(b, ps, s, cache)),
        K::Let(lx) => {
            let (t, v, b) = (&lx.0, &lx.1, &lx.2);
            mk_let(inst_lp_core(t, ps, s, cache), inst_lp_core(v, ps, s, cache), inst_lp_core(b, ps, s, cache))
        }
        K::Proj(st, i, x) => mk_proj(*st, *i, inst_lp_core(x, ps, s, cache)),
        _ => e.clone(),
    };
    if sh {
        cache.insert(key, r.clone());
    }
    r
}

// e with the universe parameters `ps` (positions if empty, see `level_subst`) replaced by `s`.
pub fn inst_lparams(e: &E, ps: &[u32], s: &[Level]) -> E {
    if !e.lp() || s.is_empty() {
        return e.clone();
    }
    let mut cache: SCache = HashMap::default();
    inst_lp_core(e, ps, s, &mut cache)
}

// ------------------------------------------------------------------------------------------- environment

pub struct RecRule {
    pub ctor: u32,
    pub nfields: usize,
    pub rhs: E, // λ params motives minors fields, ...
}

pub struct IndVal {
    pub nparams: usize,
    pub nindices: usize,
    pub ctors: Vec<u32>,
    pub all: Vec<u32>, // the inductives declared together (the mutual block)
    pub is_rec: bool,
    pub nnested: usize,
    pub flags: IndFlags,
}

// What the kernel may do with an inductive type. Lean 4.38 (export format 3.2.0) takes them as inputs and checks that
// each is allowed; before, the kernel derived them, and so does `inductive.rs` for blocks without them.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct IndFlags {
    pub impredicative: bool, // fields may live in any universe: the type always lives in Prop
    pub k: bool,             // K-like reduction: one constructor without fields, in Prop
    pub projs: bool,         // projections are allowed
    pub eta: bool,           // eta for structures (and unit-like types)
    pub large_elim: bool,    // the recursor eliminates into any universe
}

pub struct RecVal {
    pub ind: u32, // inductive of the major premise
    pub all: Vec<u32>,
    pub nparams: usize,
    pub nindices: usize,
    pub nmotives: usize,
    pub nminors: usize,
    pub rules: Vec<RecRule>,
    pub k: bool, // K-like reduction (an inductive predicate with one constructor without fields)
}

impl RecVal {
    pub fn major_idx(&self) -> usize {
        self.nparams + self.nmotives + self.nminors + self.nindices
    }
}

// Reducibility hints, as one number ordered like the Lean kernel's `compare`: the higher one is unfolded first.
pub const HINT_OPAQUE: u32 = 0;
pub const HINT_ABBREV: u32 = u32::MAX;

pub fn hint_regular(height: u32) -> u32 {
    if height >= u32::MAX - 2 {
        u32::MAX - 1
    } else {
        height + 1
    }
}

pub fn hint_is_regular(h: u32) -> bool {
    h != HINT_OPAQUE && h != HINT_ABBREV
}

pub const QUOT_TYPE: u8 = 0;
pub const QUOT_MK: u8 = 1;
pub const QUOT_LIFT: u8 = 2;
pub const QUOT_IND: u8 = 3;

pub enum Kind {
    Axiom,        // also `extern` constants (IO, String primitives)
    Defn(E, u32), // value and reducibility hint
    Thm(E),       // never unfolded (as in Lean 4.37: proofs are irrelevant)
    Opaque(E),    // checked, never unfolded
    Quot(u8),     // Quot, Quot.mk, Quot.lift, Quot.ind
    Ind(IndVal),
    Ctor(u32, usize, usize, usize), // inductive, index, nparams, nfields
    Rec(RecVal),
}

pub struct Const {
    pub name: String,
    pub lparams: Vec<String>,
    pub ps: Vec<u32>, // the ids of the universe parameters, or empty for positions (`level_subst`)
    pub ty: E,
    pub kind: Kind,
}

pub struct Env {
    pub consts: Vec<Const>,
    pub names: HashMap<String, u32>,
    pub nat: u32,
    pub nat_zero: u32,
    pub nat_succ: u32,
    pub nat_ops: Vec<(u32, u32)>, // (constant, operation), see `Tc::reduce_nat`
    pub bool_true: u32,
    pub bool_false: u32,
    pub string: u32,
    pub string_of_list: u32,
    pub char_: u32,
    pub char_of_nat: u32,
    pub list_nil: u32,
    pub list_cons: u32,
    pub eq: u32,
    pub quot_lift: u32,
    pub quot_ind: u32,
    pub quot_mk: u32,
    pub eager_reduce: u32,
    pub byte_array: u32,
    pub array_mk: u32,
    pub uint8: u32,
    pub uint8_of_nat: u32,
    // Lean 4.38 semantics (export format 3.2.0): inductive flags, `Quot` in `Sort (max 1 u)`, unit-like types with
    // fields, eta for partial recursor applications, recursors of small eliminators that do not compute, strings
    // taken apart into bytes. Off: Lean 4.37, which lll's own frontend follows too.
    pub renovated: bool,
    // While lll's own prelude loads: its well-founded `Nat` operations are taken as computed natively (`primitive.rs`)
    pub trusted: bool,
    // The constants that are not safe, and the safety of the declaration being checked: safe declarations may use
    // neither unsafe nor partial ones, partial ones may not use unsafe ones (`Tc::infer`, as Lean's `infer_constant`).
    pub safety: HashMap<u32, Safety>,
    pub mode: Safety,
    // Whether to keep notes to itself: all but one of the threads of `lll export -j` do, as they print the same ones.
    pub quiet: bool,
    // The literal kinds (`LIT_*` bits) whose constants were found to have their standard shapes (`literal_shape`).
    pub lits_ok: Cell<u8>,
}

pub const LIT_NAT: u8 = 1;
pub const LIT_BYTES: u8 = 2;
pub const LIT_STR: u8 = 4;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Safety {
    Safe,
    Unsafe,
    Partial,
}

pub const NONE: u32 = u32::MAX;

// The operations the kernel computes natively on literals (`Tc::reduce_nat`), as Lean 4.38's does: binary on `Nat`
// literals but for the last two, on a byte array literal (Lean 4.38).
pub const NAT_OPS: [&str; 16] = [
    "Nat.add",
    "Nat.sub",
    "Nat.mul",
    "Nat.div",
    "Nat.mod",
    "Nat.beq",
    "Nat.ble",
    "Nat.pow",
    "Nat.gcd",
    "Nat.land",
    "Nat.lor",
    "Nat.xor",
    "Nat.shiftLeft",
    "Nat.shiftRight",
    "ByteArray.size",
    "ByteArray.getAsNat!",
];
pub const OP_BYTES_SIZE: u32 = 14;

impl Env {
    pub fn new() -> Env {
        Env {
            consts: Vec::new(),
            names: HashMap::new(),
            nat: NONE,
            nat_zero: NONE,
            nat_succ: NONE,
            nat_ops: Vec::new(),
            bool_true: NONE,
            bool_false: NONE,
            string: NONE,
            string_of_list: NONE,
            char_: NONE,
            char_of_nat: NONE,
            list_nil: NONE,
            list_cons: NONE,
            eq: NONE,
            quot_lift: NONE,
            quot_ind: NONE,
            quot_mk: NONE,
            eager_reduce: NONE,
            byte_array: NONE,
            array_mk: NONE,
            uint8: NONE,
            uint8_of_nat: NONE,
            renovated: false,
            safety: HashMap::new(),
            mode: Safety::Safe,
            quiet: false,
            trusted: false,
            lits_ok: Cell::new(0),
        }
    }

    // Literals are notation for terms of the prelude: `2` for `Nat.succ (Nat.succ Nat.zero)`, `"a"` for
    // `String.ofList [Char.ofNat 97]`, taken apart (Lean 4.38) into the bytes `ByteArray.mk (Array.mk [UInt8.ofNat 97])`.
    // Lean trusts the prelude to give these constants their usual shapes. lll checks them before the first literal of
    // each kind is typed, so that a forged prelude cannot make a literal inhabit an empty or wrong type (the arena's
    // `bad-prelude/*-lit`). The shapes are those of Lean 4.33 to 4.38.
    pub fn literal_shape(&self, kind: u8) -> Result<(), String> {
        if self.lits_ok.get() & kind != 0 {
            return Ok(());
        }
        let ok =
            self.nat_shape() && (kind == LIT_NAT || self.bytes_shape() && (kind == LIT_BYTES || self.string_shape()));
        if !ok {
            let what = match kind {
                LIT_NAT => "a numeral needs `Nat` with its standard shape",
                LIT_BYTES => "a byte array literal needs `ByteArray`, `Array`, `List`, `UInt8` and `Nat` with their standard shapes",
                _ => "a string literal needs `String`, `String.ofList`, `Char.ofNat`, `ByteArray`, `List` and `Nat` with their standard shapes",
            };
            return Err(what.to_string());
        }
        self.lits_ok.set(self.lits_ok.get() | kind);
        Ok(())
    }

    // A safe constant with `nlp` universe parameters: its id, its type at universe 0, and its kind.
    fn std_const(&self, name: &str, nlp: usize) -> Option<(u32, E, &Kind)> {
        let c = self.find(name)?;
        let k = &self.consts[c as usize];
        if self.safety.contains_key(&c) || k.lparams.len() != nlp {
            return None;
        }
        Some((c, inst_lparams(&k.ty, &k.ps, &vec![Level::Zero; nlp]), &k.kind))
    }

    // An inductive type alone in its block, with no indices, the type `ty` and the constructors `ctors`, in this order.
    fn std_ind(&self, name: &str, nlp: usize, ty: &E, ctors: &[&str]) -> Option<u32> {
        match self.std_const(name, nlp)? {
            (c, t, Kind::Ind(iv))
                if iv.nindices == 0
                    && iv.all[..] == [c]
                    && expr_eq(&t, ty)
                    && iv.ctors.len() == ctors.len()
                    && iv.ctors.iter().zip(ctors).all(|(k, n)| self.consts[*k as usize].name == *n) =>
            {
                Some(c)
            }
            _ => None,
        }
    }

    // A safe constant of type `ty` (at universe 0); a definition if `defn`, so its value proves `ty` inhabited.
    fn std_typed(&self, name: &str, nlp: usize, ty: &E, defn: bool) -> bool {
        match self.std_const(name, nlp) {
            Some((_, t, k)) => expr_eq(&t, ty) && (!defn || matches!(k, Kind::Defn(_, _))),
            None => false,
        }
    }

    fn nat_shape(&self) -> bool {
        let ty = mk_sort(lsucc(&Level::Zero));
        match self.std_ind("Nat", 0, &ty, &["Nat.zero", "Nat.succ"]) {
            Some(nat) => {
                let n = mk_const0(nat);
                self.std_typed("Nat.zero", 0, &n, false) && self.std_typed("Nat.succ", 0, &mk_pi(n.clone(), n), false)
            }
            None => false,
        }
    }

    fn bytes_shape(&self) -> bool {
        let ty = mk_sort(lsucc(&Level::Zero));
        let family = mk_pi(ty.clone(), ty.clone());
        let (Some(list), Some(array), Some(ba)) = (
            self.std_ind("List", 1, &family, &["List.nil", "List.cons"]),
            self.std_ind("Array", 1, &family, &["Array.mk"]),
            self.std_ind("ByteArray", 0, &ty, &["ByteArray.mk"]),
        ) else {
            return false;
        };
        let (Some(u8t), true) = (self.find("UInt8"), self.std_typed("UInt8", 0, &ty, false)) else {
            return false;
        };
        let z = Rc::new(vec![Level::Zero]);
        let list_of = |i| mk_app(mk_const(list, z.clone()), mk_bvar(i));
        let array_of = |a| mk_app(mk_const(array, z.clone()), a);
        self.std_typed("List.nil", 1, &mk_pi(ty.clone(), list_of(0)), false)
            && self.std_typed(
                "List.cons",
                1,
                &mk_pi(ty.clone(), mk_pi(mk_bvar(0), mk_pi(list_of(1), list_of(2)))),
                false,
            )
            && self.std_typed("Array.mk", 1, &mk_pi(ty.clone(), mk_pi(list_of(0), array_of(mk_bvar(1)))), false)
            && self.std_typed("ByteArray.mk", 0, &mk_pi(array_of(mk_const0(u8t)), mk_const0(ba)), false)
            && self.std_typed("UInt8.ofNat", 0, &mk_pi(mk_const0(self.nat), mk_const0(u8t)), true)
    }

    fn string_shape(&self) -> bool {
        let ty = mk_sort(lsucc(&Level::Zero));
        let (Some(s), Some(ch), Some(valid), Some(list)) = (
            self.std_ind("String", 0, &ty, &["String.ofByteArray"]),
            self.find("Char"),
            self.find("ByteArray.IsValidUTF8"),
            self.find("List"),
        ) else {
            return false;
        };
        let st = mk_const0(s);
        let list_ch = mk_app(mk_const(list, Rc::new(vec![Level::Zero])), mk_const0(ch));
        let of_bytes = mk_pi(mk_const0(self.byte_array), mk_pi(mk_app(mk_const0(valid), mk_bvar(0)), st.clone()));
        self.std_typed("Char", 0, &ty, false)
            && self.std_typed("String.ofByteArray", 0, &of_bytes, false)
            && self.std_typed("Char.ofNat", 0, &mk_pi(mk_const0(self.nat), mk_const0(ch)), true)
            && self.std_typed("String.ofList", 0, &mk_pi(list_ch, st), true)
    }

    pub fn find(&self, name: &str) -> Option<u32> {
        self.names.get(name).copied()
    }

    // Registers a provisional name so that declarations of a block can refer to each other before they are checked;
    // `set` fills it in.
    pub fn reserve(&mut self, name: &str, lparams: Vec<String>, ty: E) -> Result<u32, String> {
        if self.names.contains_key(name) {
            return Err(format!("`{}` is already declared", name));
        }
        let id = self.consts.len() as u32;
        self.names.insert(name.to_string(), id);
        self.consts.push(Const { name: name.to_string(), lparams, ps: Vec::new(), ty, kind: Kind::Axiom });
        Ok(id)
    }

    pub fn set(&mut self, id: u32, c: Const) {
        let name = c.name.clone();
        self.consts[id as usize] = c;
        self.register_special(name.as_str(), id);
    }

    // Removes every constant from `len` on (the provisional ones of a block that failed or was temporary).
    pub fn truncate(&mut self, len: usize) {
        while self.consts.len() > len {
            if let Some(c) = self.consts.pop() {
                self.names.remove(c.name.as_str());
                self.safety.remove(&(self.consts.len() as u32));
            }
        }
    }

    pub fn push(&mut self, c: Const) -> Result<u32, String> {
        if self.names.contains_key(c.name.as_str()) {
            return Err(format!("`{}` is already declared", c.name));
        }
        let id = self.consts.len() as u32;
        self.names.insert(c.name.clone(), id);
        let name = c.name.clone();
        self.consts.push(c);
        self.register_special(name.as_str(), id);
        Ok(id)
    }

    // "abc" ~> String.ofList [Char.ofNat 97, Char.ofNat 98, Char.ofNat 99]
    pub fn str_lit_to_ctor(&self, s: &str) -> Option<E> {
        let env = self;
        if env.string_of_list == NONE
            || env.list_nil == NONE
            || env.list_cons == NONE
            || env.char_ == NONE
            || env.char_of_nat == NONE
        {
            return None;
        }
        let zero = Rc::new(vec![Level::Zero]);
        let ch = mk_const0(env.char_);
        let cons = mk_app(mk_const(env.list_cons, zero.clone()), ch.clone());
        let mut r = mk_app(mk_const(env.list_nil, zero), ch);
        let cs: Vec<char> = s.chars().collect();
        let mut i = cs.len();
        while i > 0 {
            i -= 1;
            let c = mk_app(mk_const0(env.char_of_nat), mk_lit(Nat::Small(cs[i] as u64)));
            r = mk_app(mk_app(cons.clone(), c), r);
        }
        Some(mk_app(mk_const0(env.string_of_list), r))
    }

    // `Array.mk UInt8 [UInt8.ofNat b, ...]`: the data of a byte array literal (Lean 4.38).
    pub fn bytes_data(&self, b: &[u8]) -> Option<E> {
        let env = self;
        if env.array_mk == NONE
            || env.list_nil == NONE
            || env.list_cons == NONE
            || env.uint8 == NONE
            || env.uint8_of_nat == NONE
        {
            return None;
        }
        let zero = Rc::new(vec![Level::Zero]);
        let u8t = mk_const0(env.uint8);
        let cons = mk_app(mk_const(env.list_cons, zero.clone()), u8t.clone());
        let mut r = mk_app(mk_const(env.list_nil, zero.clone()), u8t.clone());
        let mut i = b.len();
        while i > 0 {
            i -= 1;
            let x = mk_app(mk_const0(env.uint8_of_nat), mk_lit(Nat::Small(b[i] as u64)));
            r = mk_app(mk_app(cons.clone(), x), r);
        }
        Some(mk_app(mk_app(mk_const(env.array_mk, zero), u8t), r))
    }

    fn register_special(&mut self, name: &str, id: u32) {
        if NAT_OPS.contains(&name) {
            // computed natively only if it is the operation (`primitive.rs`)
            let c = &self.consts[id as usize];
            let op = match &c.kind {
                Kind::Defn(v, _) => self.certify_nat_op(name, c.lparams.len(), &c.ty, v),
                _ => None,
            };
            if let Some(op) = op {
                self.nat_ops.push((id, op));
            }
            return;
        }
        match name {
            "Nat" => self.nat = id,
            "Nat.zero" => self.nat_zero = id,
            "Nat.succ" => self.nat_succ = id,
            "Bool.true" => self.bool_true = id,
            "Bool.false" => self.bool_false = id,
            "String" => self.string = id,
            "String.ofList" => self.string_of_list = id,
            "Char" => self.char_ = id,
            "Char.ofNat" => self.char_of_nat = id,
            "List.nil" => self.list_nil = id,
            "List.cons" => self.list_cons = id,
            "Eq" => self.eq = id,
            "Quot.lift" => self.quot_lift = id,
            "Quot.ind" => self.quot_ind = id,
            "Quot.mk" => self.quot_mk = id,
            "eagerReduce" => self.eager_reduce = id,
            "ByteArray" => self.byte_array = id,
            "Array.mk" => self.array_mk = id,
            "UInt8" => self.uint8 = id,
            "UInt8.ofNat" => self.uint8_of_nat = id,
            _ => {}
        }
    }

    pub fn height_of(&self, e: &E) -> u32 {
        match &e.k {
            K::Const(c, _) => match &self.consts[*c as usize].kind {
                Kind::Defn(_, h) if hint_is_regular(*h) => *h,
                _ => 0,
            },
            K::App(f, a) => umax(self.height_of(f), self.height_of(a)),
            K::Lam(t, b) => umax(self.height_of(t), self.height_of(b)),
            K::Pi(t, b) => umax(self.height_of(t), self.height_of(b)),
            K::Let(lx) => {
                let (t, v, b) = (&lx.0, &lx.1, &lx.2);
                umax(umax(self.height_of(t), self.height_of(v)), self.height_of(b))
            }
            K::Proj(_, _, x) => self.height_of(x),
            _ => 0,
        }
    }

    // The header every declaration shares: distinct universe names and a type that is a type.
    pub fn check_header(&self, name: &str, lparams: &[String], ps: &[u32], ty: &E) -> Result<(), String> {
        let mut i = 0;
        while i < lparams.len() {
            let mut j = i + 1;
            while j < lparams.len() {
                if lparams[i] == lparams[j] {
                    return Err(format!("`{}`: duplicate universe parameter `{}`", name, lparams[i]));
                }
                j += 1;
            }
            i += 1;
        }
        if ty.lbr() != 0 || ty.fv() {
            return Err(format!("`{}`: the type has free variables", name));
        }
        let mut tc = Tc::new(self, lparams.len() as u32).univs(ps);
        tc.ensure_type(ty)?;
        Ok(())
    }

    pub fn add_axiom(
        &mut self,
        name: &str,
        lparams: Vec<String>,
        ps: Vec<u32>,
        ty: E,
        check: bool,
    ) -> Result<u32, String> {
        if check {
            self.check_header(name, &lparams, &ps, &ty)?;
        }
        self.push(Const { name: name.to_string(), lparams, ps, ty, kind: Kind::Axiom })
    }

    // `def` (with the height computed here), `theorem` and `opaque` from core syntax and the elaborator.
    pub fn add_defn(
        &mut self,
        name: &str,
        lparams: Vec<String>,
        ty: E,
        val: E,
        is_thm: bool,
        check: bool,
    ) -> Result<u32, String> {
        let kind = if is_thm {
            Kind::Thm(val)
        } else {
            let h = hint_regular(self.height_of(&val));
            Kind::Defn(val, h)
        };
        self.add_value(name, lparams, Vec::new(), ty, kind, check)
    }

    // Checks a declaration with a value (definition, theorem or opaque) and adds it. The value is checked without the
    // constant itself in the environment, so it cannot refer to itself.
    pub fn add_value(
        &mut self,
        name: &str,
        lparams: Vec<String>,
        ps: Vec<u32>,
        ty: E,
        kind: Kind,
        check: bool,
    ) -> Result<u32, String> {
        if check {
            self.check_header(name, &lparams, &ps, &ty)?;
            self.check_value(name, lparams.len(), &ps, &ty, &kind)?;
        }
        self.push(Const { name: name.to_string(), lparams, ps, ty, kind })
    }

    // The value of a definition, theorem or opaque has its type.
    pub fn check_value(&self, name: &str, nlparams: usize, ps: &[u32], ty: &E, kind: &Kind) -> Result<(), String> {
        let val = match kind {
            Kind::Defn(v, _) | Kind::Thm(v) | Kind::Opaque(v) => v.clone(),
            _ => return Err(format!("`{}` has no value", name)),
        };
        if val.lbr() != 0 || val.fv() {
            return Err(format!("`{}`: the value has free variables", name));
        }
        let mut tc = Tc::new(self, nlparams as u32).univs(ps);
        if let Kind::Thm(_) = kind {
            if !tc.is_prop(ty)? {
                return Err(format!("the type of theorem `{}` is not a proposition", name));
            }
        }
        let vt = match tc.infer(&val, false) {
            Ok(t) => t,
            Err(e) => return Err(tc.fatal.take().unwrap_or(e)),
        };
        if !tc.is_def_eq(&vt, ty) {
            if let Some(m) = tc.fatal.take() {
                return Err(m);
            }
            return Err(format!(
                "the value of `{}` has type\n  {}\nbut is expected to have type\n  {}",
                name,
                self.show(&vt),
                self.show(ty)
            ));
        }
        Ok(())
    }

    // The quotient package (Quot, Quot.mk, Quot.lift, Quot.ind), with the types the Lean kernel builds itself. It
    // needs `Eq` with the expected shape, since `Quot.lift`'s type mentions it.
    pub fn add_quot(&mut self) -> Result<(), String> {
        if self.find("Quot").is_some() {
            return Ok(());
        }
        let eq = match self.find("Eq") {
            Some(e) => e,
            None => return Err("the quotient needs `Eq`".to_string()),
        };
        let u = Level::Param(0);
        let v = Level::Param(1);
        let sort_u = mk_sort(u.clone());
        let prop = mk_sort(Level::Zero);
        {
            // Eq.{u} : {α : Sort u} → α → α → Prop, with Eq.refl.{u} : {α : Sort u} → (a : α) → Eq a a
            let c = &self.consts[eq as usize];
            let want = mk_pi(sort_u.clone(), mk_pi(mk_bvar(0), mk_pi(mk_bvar(1), prop.clone())));
            let ok_ty = c.lparams.len() == 1 && expr_eq(&c.ty, &want);
            let refl = match &c.kind {
                Kind::Ind(iv) if iv.ctors.len() == 1 => iv.ctors[0],
                _ => return Err("`Eq` is not the expected inductive".to_string()),
            };
            let eq_u = mk_const(eq, Rc::new(vec![u.clone()]));
            let want_refl =
                mk_pi(sort_u.clone(), mk_pi(mk_bvar(0), mk_app_n(&eq_u, &[mk_bvar(1), mk_bvar(0), mk_bvar(0)])));
            if !ok_ty || !expr_eq(&self.consts[refl as usize].ty, &want_refl) {
                return Err("`Eq` does not have the expected type".to_string());
            }
        }
        let us = vec!["u".to_string()];
        let uv = vec!["u".to_string(), "v".to_string()];
        let lu = Rc::new(vec![u.clone()]);
        // r : α → α → Prop, under α at index 0
        let rel = |a: u32| mk_pi(mk_bvar(a), mk_pi(mk_bvar(a + 1), prop.clone()));
        let quot_id = self.consts.len() as u32;
        // Quot.{u} : {α : Sort u} → (α → α → Prop) → Sort u; from Lean 4.38 on `Sort (max 1 u)`, so that quotients of
        // propositions are types
        let quot_sort = if self.renovated {
            mk_sort(Level::Max(Rc::new(Level::Succ(Rc::new(Level::Zero))), Rc::new(u.clone())))
        } else {
            sort_u.clone()
        };
        let quot_ty = mk_pi(sort_u.clone(), mk_pi(rel(0), quot_sort));
        self.push(Const {
            name: "Quot".to_string(),
            lparams: us.clone(),
            ps: Vec::new(),
            ty: quot_ty,
            kind: Kind::Quot(QUOT_TYPE),
        })?;
        let quot = |a: u32, r: u32| mk_app_n(&mk_const(quot_id, lu.clone()), &[mk_bvar(a), mk_bvar(r)]);
        // Quot.mk.{u} : {α : Sort u} → (r : α → α → Prop) → α → Quot r
        let mk_ty = mk_pi(sort_u.clone(), mk_pi(rel(0), mk_pi(mk_bvar(1), quot(2, 1))));
        let mk_id = self.push(Const {
            name: "Quot.mk".to_string(),
            lparams: us.clone(),
            ps: Vec::new(),
            ty: mk_ty,
            kind: Kind::Quot(QUOT_MK),
        })?;
        // Quot.lift.{u,v} : {α : Sort u} → {r} → {β : Sort v} → (f : α → β) → (∀ a b, r a b → f a = f b) → Quot r → β
        let eq_v = mk_const(eq, Rc::new(vec![v.clone()]));
        // under α r β f a b (indices: b0 a1 f2 β3 r4 α5), r a b → f a = f b
        let sanity = mk_pi(
            mk_bvar(3),
            mk_pi(
                mk_bvar(4),
                mk_pi(
                    mk_app_n(&mk_bvar(4), &[mk_bvar(1), mk_bvar(0)]),
                    mk_app_n(&eq_v, &[mk_bvar(4), mk_app(mk_bvar(3), mk_bvar(2)), mk_app(mk_bvar(3), mk_bvar(1))]),
                ),
            ),
        );
        let lift_ty = mk_pi(
            sort_u.clone(),
            mk_pi(
                rel(0),
                mk_pi(
                    mk_sort(v.clone()),
                    mk_pi(mk_pi(mk_bvar(2), mk_bvar(1)), mk_pi(sanity, mk_pi(quot(4, 3), mk_bvar(3)))),
                ),
            ),
        );
        self.push(Const {
            name: "Quot.lift".to_string(),
            lparams: uv,
            ps: Vec::new(),
            ty: lift_ty,
            kind: Kind::Quot(QUOT_LIFT),
        })?;
        // Quot.ind.{u} : {α : Sort u} → {r} → {β : Quot r → Prop} → (∀ a, β (Quot.mk r a)) → ∀ q, β q
        let mk_a = mk_app_n(&mk_const(mk_id, lu.clone()), &[mk_bvar(3), mk_bvar(2), mk_bvar(0)]);
        let ind_ty = mk_pi(
            sort_u.clone(),
            mk_pi(
                rel(0),
                mk_pi(
                    mk_pi(quot(1, 0), prop.clone()),
                    mk_pi(
                        mk_pi(mk_bvar(2), mk_app(mk_bvar(1), mk_a)),
                        mk_pi(quot(3, 2), mk_app(mk_bvar(2), mk_bvar(0))),
                    ),
                ),
            ),
        );
        self.push(Const {
            name: "Quot.ind".to_string(),
            lparams: us,
            ps: Vec::new(),
            ty: ind_ty,
            kind: Kind::Quot(QUOT_IND),
        })?;
        Ok(())
    }

    // An inductive type from core syntax (not mutual, not nested): I, its constructors, I.rec (generated by the general
    // procedure in inductive.rs) and I.casesOn.
    pub fn add_inductive(
        &mut self,
        name: &str,
        lparams: Vec<String>,
        nparams: usize,
        ty: E,
        ctors: Vec<(String, E)>,
        check: bool,
    ) -> Result<(), String> {
        let _ = check; // inductive types are always checked
        let base = self.consts.len();
        let ind_id = base as u32;
        if ind_id != self.reserve(name, lparams.clone(), ty.clone())? {
            return Err("internal error: reservation out of order".to_string());
        }
        let mut cnames = Vec::new();
        for (cname, _) in &ctors {
            cnames.push(format!("{}.{}", name, cname));
        }
        let r = self.reserve_ctors_and_rec(&cnames, name).and_then(|_| {
            let mut ctys = Vec::new();
            for (_, cty) in &ctors {
                ctys.push(cty.clone());
            }
            self.add_inductive_block(base, lparams.clone(), nparams, vec![ty.clone()], vec![ctys], None)
        });
        if let Err(e) = r {
            self.truncate(base);
            return Err(e);
        }
        let rec_id = ind_id + 1 + ctors.len() as u32;
        let rec_lparams = self.consts[rec_id as usize].lparams.clone();
        let rec_ty = self.consts[rec_id as usize].ty.clone();
        let mut infos: Vec<(usize, usize)> = Vec::new();
        if let Kind::Rec(rv) = &self.consts[rec_id as usize].kind {
            for rule in &rv.rules {
                infos.push((rule.nfields, 0));
            }
        }
        // the number of induction hypotheses of each minor premise, from its type
        {
            let mut cur = rec_ty.clone();
            let mut i = 0;
            while i < nparams + 1 {
                cur = match &cur.k {
                    K::Pi(_, b) => b.clone(),
                    _ => return Err("malformed recursor".to_string()),
                };
                i += 1;
            }
            let mut m = 0;
            while m < infos.len() {
                let (d, b) = match &cur.k {
                    K::Pi(d, b) => (d.clone(), b.clone()),
                    _ => return Err("malformed recursor".to_string()),
                };
                let mut n = 0;
                let mut t = d;
                loop {
                    t = match &t.k {
                        K::Pi(_, b2) => b2.clone(),
                        _ => break,
                    };
                    n += 1;
                }
                infos[m].1 = n - infos[m].0;
                cur = b;
                m += 1;
            }
        }
        let nindices = match &self.consts[ind_id as usize].kind {
            Kind::Ind(iv) => iv.nindices,
            _ => 0,
        };
        let (cty, cval) = self.build_cases_on(rec_id, nparams, nindices, &infos, &rec_ty);
        self.add_defn(&format!("{}.casesOn", name), rec_lparams, cty, cval, false, true)?;
        Ok(())
    }

    // Reserves the constructors (in order) and the recursor of a one-type block whose type was just reserved.
    fn reserve_ctors_and_rec(&mut self, cnames: &[String], name: &str) -> Result<(), String> {
        let placeholder = mk_sort(Level::Zero);
        for c in cnames {
            self.reserve(c.as_str(), Vec::new(), placeholder.clone())?;
        }
        self.reserve(&format!("{}.rec", name), Vec::new(), placeholder)?;
        Ok(())
    }

    // casesOn params motive indices major minors := rec params motive (λ fields ihs, minor fields) indices major
    fn build_cases_on(
        &self,
        rec_id: u32,
        nparams: usize,
        nindices: usize,
        infos: &[(usize, usize)],
        rec_ty: &E,
    ) -> (E, E) {
        let nminors = infos.len();
        let mut tc = Tc::new(self, 64);
        // open the recursor's type
        let mut fvs: Vec<u32> = Vec::new();
        let mut cur = rec_ty.clone();
        loop {
            let (d, b) = match &cur.k {
                K::Pi(d, b) => (d.clone(), b.clone()),
                _ => break,
            };
            let d = instantiate(&d, &tc.fvar_exprs(&fvs));
            let f = tc.new_fvar(d);
            fvs.push(f);
            cur = b;
        }
        let concl = instantiate(&cur, &tc.fvar_exprs(&fvs));
        let params: Vec<u32> = fvs[..nparams].to_vec();
        let motive = fvs[nparams];
        let rec_minors: Vec<u32> = fvs[nparams + 1..nparams + 1 + nminors].to_vec();
        let idx_major: Vec<u32> = fvs[nparams + 1 + nminors..].to_vec();
        let _ = nindices;
        // casesOn minors: the type of the rec minor without the induction hypotheses
        let mut cminors: Vec<u32> = Vec::new();
        let mut lam_minors: Vec<E> = Vec::new();
        let mut ci = 0;
        while ci < nminors {
            let mty = tc.lctx[rec_minors[ci] as usize].clone();
            let (nf, nih) = infos[ci];
            let mut ffs: Vec<u32> = Vec::new();
            let mut cur = mty.clone();
            let mut j = 0;
            while j < nf + nih {
                let (d, b) = match &cur.k {
                    K::Pi(d, b) => (d.clone(), b.clone()),
                    _ => break,
                };
                let d = instantiate(&d, &tc.fvar_exprs(&ffs));
                let f = tc.new_fvar(d);
                ffs.push(f);
                cur = b;
                j += 1;
            }
            let concl_m = instantiate(&cur, &tc.fvar_exprs(&ffs));
            let fields: Vec<u32> = ffs[..nf].to_vec();
            let cm_ty = tc.mk_pi_fvars(&fields, &concl_m);
            let cm = tc.new_fvar(cm_ty);
            cminors.push(cm);
            // λ fields ihs, cm fields
            let body = mk_app_n(&mk_fvar(cm), &tc.fvar_exprs(&fields));
            lam_minors.push(tc.mk_lam_fvars(&ffs, &body));
            ci += 1;
        }
        let mut rec_levels: Vec<Level> = Vec::new();
        let mut i = 0;
        while i < self.consts[rec_id as usize].lparams.len() {
            rec_levels.push(Level::Param(i as u32));
            i += 1;
        }
        let rec_c = mk_const(rec_id, Rc::new(rec_levels));
        let mut args = tc.fvar_exprs(&params);
        args.push(mk_fvar(motive));
        for m in &lam_minors {
            args.push(m.clone());
        }
        for x in &idx_major {
            args.push(mk_fvar(*x));
        }
        let body = mk_app_n(&rec_c, &args);
        let mut binders: Vec<u32> = params.clone();
        binders.push(motive);
        for x in &idx_major {
            binders.push(*x);
        }
        for m in &cminors {
            binders.push(*m);
        }
        let ty = tc.mk_pi_fvars(&binders, &concl);
        let val = tc.mk_lam_fvars(&binders, &body);
        (ty, val)
    }

    // A term for a message, cut after a few thousand nodes: a shared term (a DAG) can be exponentially large as text.
    pub fn show(&self, e: &E) -> String {
        let mut names: Vec<String> = Vec::new();
        self.show_core(e, &mut names, 0, &mut 4000)
    }

    fn show_core(&self, e: &E, names: &mut Vec<String>, prec: u32, budget: &mut u32) -> String {
        if *budget == 0 {
            return "…".to_string();
        }
        *budget -= 1;
        let s = match &e.k {
            K::BVar(i) => {
                let i = *i as usize;
                if i < names.len() {
                    names[names.len() - 1 - i].clone()
                } else {
                    format!("#{}", i)
                }
            }
            K::FVar(i) => format!("_x{}", i),
            K::Sort(l) => {
                if **l == Level::Zero {
                    "Prop".to_string()
                } else {
                    format!("Sort {}", show_level(l, &[]))
                }
            }
            K::Const(c, ls) => {
                let mut s = self.consts[*c as usize].name.clone();
                if !ls.is_empty() {
                    s.push_str(".{");
                    let mut first = true;
                    for l in ls.iter() {
                        if !first {
                            s.push_str(", ");
                        }
                        s.push_str(show_level(l, &[]).as_str());
                        first = false;
                    }
                    s.push('}');
                }
                return s;
            }
            K::App(_, _) => {
                let (f, args) = spine(e);
                let mut s = self.show_core(&f, names, 2, budget);
                for a in &args {
                    s.push(' ');
                    s.push_str(self.show_core(a, names, 2, budget).as_str());
                }
                if prec >= 2 {
                    return format!("({})", s);
                }
                return s;
            }
            K::Lam(t, b) => {
                let n = format!("x{}", names.len());
                let ts = self.show_core(t, names, 0, budget);
                names.push(n.clone());
                let bs = self.show_core(b, names, 0, budget);
                names.pop();
                format!("fun ({} : {}) => {}", n, ts, bs)
            }
            K::Pi(t, b) => {
                let n = format!("x{}", names.len());
                let ts = self.show_core(t, names, 1, budget);
                names.push(n.clone());
                let bs = self.show_core(b, names, 0, budget);
                names.pop();
                if b.lbr() == 0 {
                    format!("{} → {}", ts, bs)
                } else {
                    format!("({} : {}) → {}", n, ts, bs)
                }
            }
            K::Let(lx) => {
                let (t, v, b) = (&lx.0, &lx.1, &lx.2);
                let n = format!("x{}", names.len());
                let ts = self.show_core(t, names, 0, budget);
                let vs = self.show_core(v, names, 0, budget);
                names.push(n.clone());
                let bs = self.show_core(b, names, 0, budget);
                names.pop();
                format!("let {} : {} := {}; {}", n, ts, vs, bs)
            }
            K::Lit(n) => return n.to_decimal(),
            K::Str(t) => return format!("{:?}", t.as_str()),
            K::Bytes(b) => {
                let mut x = String::from("b\"");
                for c in b.iter() {
                    x.push_str(&format!("\\x{:02x}", c));
                }
                x.push('"');
                return x;
            }
            K::Proj(_, i, x) => return format!("{}.{}", self.show_core(x, names, 2, budget), i + 1),
        };
        if prec >= 1 {
            format!("({})", s)
        } else {
            s
        }
    }
}

// ----------------------------------------------------------------------------------- type checker
//
// A port of the Lean 4.37.1 kernel's type_checker.cpp: the same reduction rules (beta, delta guided by reducibility
// hints, iota with K-like and structure-eta majors, quotients, zeta, projections, Nat and String literals) and the same
// definitional equality (lazy delta, proof irrelevance, eta, structure eta, unit-like types).

pub struct Tc<'a> {
    pub env: &'a Env,
    pub lctx: Vec<E>,
    lets: HashMap<u32, E>, // the free variables bound by a `let`, with their values
    nlparams: u32,
    ps: Vec<u32>, // the declaration's universe parameters by id, if it has them so (`level_subst`)
    whnf_cache: KMap<E>,
    whnf_core_cache: KMap<E>,
    infer_cache: KMap<E>,
    infer_only_cache: KMap<E>,
    unit_like_cache: KMap<bool>,
    eq_cache: HashMap<(EKey, EKey), (), std::hash::BuildHasherDefault<KeyHasher>>,
    fail_cache: HashMap<(EKey, EKey), (), std::hash::BuildHasherDefault<KeyHasher>>,
    // Pairs found not definitionally equal (outside eager mode, which reduces differently): a comparison repeated
    // under different contexts, like the arguments of each step of an unfolding chain, is decided once.
    neq_cache: HashMap<(EKey, EKey), (), std::hash::BuildHasherDefault<KeyHasher>>,
    // Inside a comparison the machine could not decide: it evaluated both sides already, and trying it again on each
    // nested pair (the fields of two long constructor chains) would walk the values once per level.
    machine_gave_up: u32,
    lp_cache: HashMap<(u32, u32), Vec<(Rc<Vec<Level>>, E)>>,
    eager: bool,
    machine: Option<crate::machine::Machine<'a>>, // closed terms keep their values for the whole check
    // The kernel refused a computation (a `Nat` too large): as in Lean, the declaration is rejected with this message
    pub fatal: Option<String>,
}

// Structural cache key (like the Lean kernel's `expr_map`): equal terms share the result even when they
// were built separately, which memoizes the evaluation of `brecOn`s.
#[derive(Clone)]
pub struct EKey(pub E);

impl PartialEq for EKey {
    fn eq(&self, other: &EKey) -> bool {
        expr_eq(&self.0, &other.0)
    }
}

impl Eq for EKey {}

impl std::hash::Hash for EKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(self.0.hash());
    }
}

// Terms already carry a good hash; the map only needs to pass it through (the default SipHash is expensive here).
#[derive(Default)]
pub struct KeyHasher(u64);

impl std::hash::Hasher for KeyHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.0 = self.0.rotate_left(8) ^ (*b as u64);
        }
    }
    fn write_u64(&mut self, x: u64) {
        self.0 = self.0.rotate_left(29) ^ x;
    }
}

type KMap<V> = HashMap<EKey, V, std::hash::BuildHasherDefault<KeyHasher>>;

fn key(e: &E) -> EKey {
    EKey(e.clone())
}

// Ordered pair key for the symmetric success and failure caches.
fn pair_key(a: &E, b: &E) -> (EKey, EKey) {
    if a.hash() <= b.hash() {
        (key(a), key(b))
    } else {
        (key(b), key(a))
    }
}

// The bound on numerals the kernel computes (LEAN_NAT_MAX_SIZE in the Lean kernel, 128 MB).
const NAT_MAX_SIZE: usize = 128 * 1024 * 1024;

// Is there a subterm of e with `p`? Looks at each shared node once: terms small as graphs can be huge as trees.
pub fn any_subterm(e: &E, p: &impl Fn(&K) -> bool) -> bool {
    any_core(e, p, &mut HashSet::new())
}

fn any_core(e: &E, p: &impl Fn(&K) -> bool, seen: &mut HashSet<usize>) -> bool {
    if shared(e) && !seen.insert(Rc::as_ptr(e) as usize) {
        return false;
    }
    p(&e.k)
        || match &e.k {
            K::App(a, b) | K::Lam(a, b) | K::Pi(a, b) => any_core(a, p, seen) || any_core(b, p, seen),
            K::Let(lx) => any_core(&lx.0, p, seen) || any_core(&lx.1, p, seen) || any_core(&lx.2, p, seen),
            K::Proj(_, _, x) => any_core(x, p, seen),
            _ => false,
        }
}

// Does `e` mention a constant with id >= `from` (one not yet in the environment)?
pub fn mentions_from(e: &E, from: u32) -> bool {
    any_subterm(e, &|k| matches!(k, K::Const(c, _) | K::Proj(c, _, _) if *c >= from))
}

impl<'a> Tc<'a> {
    pub fn new(env: &'a Env, nlparams: u32) -> Tc<'a> {
        Tc {
            env,
            lctx: Vec::new(),
            lets: HashMap::new(),
            nlparams,
            ps: Vec::new(),
            whnf_cache: HashMap::default(),
            whnf_core_cache: HashMap::default(),
            infer_cache: HashMap::default(),
            infer_only_cache: HashMap::default(),
            unit_like_cache: HashMap::default(),
            eq_cache: HashMap::default(),
            fail_cache: HashMap::default(),
            neq_cache: HashMap::default(),
            machine_gave_up: 0,
            lp_cache: HashMap::new(),
            eager: false,
            machine: None,
            fatal: None,
        }
    }

    // For a declaration whose universe parameters are the ids `ps` (positions if empty).
    pub fn univs(mut self, ps: &[u32]) -> Tc<'a> {
        self.ps = ps.to_vec();
        self
    }

    pub fn with_lctx(env: &'a Env, nlparams: u32, lctx: Vec<E>) -> Tc<'a> {
        let mut tc = Tc::new(env, nlparams);
        tc.lctx = lctx;
        tc
    }

    pub fn new_fvar(&mut self, ty: E) -> u32 {
        let id = self.lctx.len() as u32;
        self.lctx.push(ty);
        id
    }

    pub fn fvar_exprs(&self, fvs: &[u32]) -> Vec<E> {
        let mut v = Vec::with_capacity(fvs.len());
        for f in fvs {
            v.push(mk_fvar(*f));
        }
        v
    }

    pub fn mk_pi_fvars(&self, fvs: &[u32], body: &E) -> E {
        let mut r = abstract_fvars(body, fvs);
        let mut k = fvs.len();
        while k > 0 {
            k -= 1;
            let d = abstract_fvars(&self.lctx[fvs[k] as usize], &fvs[..k]);
            r = mk_pi(d, r);
        }
        r
    }

    pub fn mk_lam_fvars(&self, fvs: &[u32], body: &E) -> E {
        let mut r = abstract_fvars(body, fvs);
        let mut k = fvs.len();
        while k > 0 {
            k -= 1;
            let d = abstract_fvars(&self.lctx[fvs[k] as usize], &fvs[..k]);
            r = mk_lam(d, r);
        }
        r
    }

    fn nat_lit_to_ctor(&self, n: &Nat) -> E {
        if n.is_zero() {
            mk_const0(self.env.nat_zero)
        } else {
            mk_app(mk_const0(self.env.nat_succ), mk_lit(n.pred()))
        }
    }

    // ----------------------------------------------------------------------------------- whnf

    fn beta(&self, f: &E, args: &[E]) -> E {
        let mut body = f.clone();
        let mut n = 0;
        while n < args.len() {
            let next = match &body.k {
                K::Lam(_, b) => b.clone(),
                _ => break,
            };
            body = next;
            n += 1;
        }
        let r = instantiate(&body, &args[..n]);
        mk_app_n(&r, &args[n..])
    }

    fn is_ctor_app(&self, e: &E) -> Option<u32> {
        match head_const(e) {
            Some(c) => match &self.env.consts[c as usize].kind {
                Kind::Ctor(_, _, _, _) => Some(c),
                _ => None,
            },
            None => None,
        }
    }

    // A type with eta for structures: one constructor, no indices, not recursive (the `hasEta` flag).
    fn has_eta(&self, ind: u32) -> Option<&'a IndVal> {
        let env = self.env;
        match &env.consts[ind as usize].kind {
            Kind::Ind(iv) if iv.flags.eta => Some(iv),
            _ => None,
        }
    }

    fn ind_val(&self, ind: u32) -> Option<&'a IndVal> {
        let env = self.env;
        match &env.consts[ind as usize].kind {
            Kind::Ind(iv) => Some(iv),
            _ => None,
        }
    }

    // field `idx` of `c` if it is a constructor of `st` (string literals are expanded first)
    fn reduce_proj_core(&mut self, c: &E, st: u32, idx: usize) -> Option<E> {
        if self.env.renovated {
            // `String` and `ByteArray` have eta, so recursors on their literals only need these projections; the
            // second field of a string, a proof, does not reduce
            match &c.k {
                K::Str(s) => {
                    return if st == self.env.string && idx == 0 {
                        Some(mk_bytes(Rc::new(s.as_bytes().to_vec())))
                    } else {
                        None
                    };
                }
                K::Bytes(b) => {
                    return if st == self.env.byte_array && idx == 0 { self.env.bytes_data(b) } else { None };
                }
                _ => {}
            }
        }
        let c = match &c.k {
            K::Str(s) => {
                let x = self.env.str_lit_to_ctor(s.as_str())?;
                self.whnf(&x)
            }
            _ => c.clone(),
        };
        let (f, args) = spine(&c);
        match &f.k {
            K::Const(k, _) => match &self.env.consts[*k as usize].kind {
                Kind::Ctor(ind, _, np, _) if *ind == st && np + idx < args.len() => Some(args[np + idx].clone()),
                _ => None,
            },
            _ => None,
        }
    }

    fn reduce_proj(&mut self, e: &E, cheap_proj: bool) -> Option<E> {
        let (st, i, x) = match &e.k {
            K::Proj(st, i, x) => (*st, *i as usize, x.clone()),
            _ => return None,
        };
        let c = if cheap_proj { self.whnf_core(&x, true) } else { self.whnf(&x) };
        self.reduce_proj_core(&c, st, i)
    }

    pub fn whnf_core(&mut self, e: &E, cheap_proj: bool) -> E {
        match &e.k {
            K::App(_, _) | K::Proj(_, _, _) | K::Let(_) => {}
            K::FVar(i) => {
                // ζ: a `let` variable stands for its value
                return match self.lets.get(i) {
                    Some(v) => {
                        let v = v.clone();
                        self.whnf_core(&v, cheap_proj)
                    }
                    None => e.clone(),
                };
            }
            _ => return e.clone(),
        }
        if !cheap_proj {
            if let Some(r) = self.whnf_core_cache.get(&key(e)) {
                return r.clone();
            }
        }
        let r = match &e.k {
            K::Proj(_, _, _) => match self.reduce_proj(e, cheap_proj) {
                Some(m) => self.whnf_core(&m, cheap_proj),
                None => e.clone(),
            },
            K::Let(lx) => {
                let (_, v, b) = (&lx.0, &lx.1, &lx.2);
                let r = instantiate1(b, v);
                self.whnf_core(&r, cheap_proj)
            }
            _ => {
                let (f0, args) = spine(e);
                let f = self.whnf_core(&f0, cheap_proj);
                if let K::Lam(_, _) = &f.k {
                    let b = self.beta(&f, &args);
                    self.whnf_core(&b, cheap_proj)
                } else if Rc::ptr_eq(&f, &f0) {
                    match self.reduce_recursor(&f, &args) {
                        Some(x) => self.whnf_core(&x, cheap_proj),
                        None => e.clone(),
                    }
                } else {
                    let x = mk_app_n(&f, &args);
                    self.whnf_core(&x, cheap_proj)
                }
            }
        };
        if !cheap_proj {
            self.whnf_core_cache.insert(key(e), r.clone());
        }
        r
    }

    fn reduce_recursor(&mut self, f: &E, args: &[E]) -> Option<E> {
        let (c, ls) = match &f.k {
            K::Const(c, ls) => (*c, ls.clone()),
            _ => return None,
        };
        let env = self.env;
        match &env.consts[c as usize].kind {
            Kind::Rec(rv) => self.iota(c, rv, &ls, args),
            Kind::Quot(q) if *q == QUOT_LIFT || *q == QUOT_IND => {
                // Quot.lift f h (Quot.mk r a) ~> f a ;  Quot.ind h (Quot.mk r a) ~> h a
                let (mk_pos, arg_pos) = if *q == QUOT_LIFT { (5, 3) } else { (4, 3) };
                if args.len() <= mk_pos {
                    return None;
                }
                let mk = self.whnf(&args[mk_pos]);
                let (mf, margs) = spine(&mk);
                match &mf.k {
                    K::Const(m, _) if *m == env.quot_mk && margs.len() == 3 => {}
                    _ => return None,
                }
                let r = mk_app(args[arg_pos].clone(), margs[2].clone());
                Some(mk_app_n(&r, &args[mk_pos + 1..]))
            }
            _ => None,
        }
    }

    // For K-like recursors (Eq.rec and friends), any major premise whose type is the right instance can be replaced by
    // the single constructor.
    fn to_ctor_when_k(&mut self, rv: &RecVal, major: &E) -> E {
        let t = match self.infer(major, true) {
            Ok(t) => t,
            Err(_) => return major.clone(),
        };
        let app_type = self.whnf(&t);
        let (hf, hargs) = spine(&app_type);
        let ind = match &hf.k {
            K::Const(i, _) if *i == rv.ind => *i,
            _ => return major.clone(),
        };
        let ls = match &hf.k {
            K::Const(_, ls) => ls.clone(),
            _ => return major.clone(),
        };
        let ctor = match &self.env.consts[ind as usize].kind {
            Kind::Ind(iv) if !iv.ctors.is_empty() => iv.ctors[0],
            _ => return major.clone(),
        };
        if hargs.len() < rv.nparams {
            return major.clone();
        }
        let new_ctor = mk_app_n(&mk_const(ctor, ls), &hargs[..rv.nparams]);
        let nt = match self.infer(&new_ctor, true) {
            Ok(t) => t,
            Err(_) => return major.clone(),
        };
        if !self.is_def_eq(&app_type, &nt) {
            return major.clone();
        }
        new_ctor
    }

    // `mk e.1 ... e.n` for a major of a (non-recursive) structure type, so that its recursor computes: eta for
    // structures. Not for structures that are propositions without large elimination.
    fn to_ctor_when_struct(&mut self, rv: &RecVal, rec_c: u32, major: &E) -> E {
        let env = self.env;
        let iv = match self.has_eta(rv.ind) {
            Some(iv) => iv,
            None => return major.clone(),
        };
        if self.is_ctor_app(major).is_some() {
            return major.clone();
        }
        let t = match self.infer(major, true) {
            Ok(t) => t,
            Err(_) => return major.clone(),
        };
        let et = self.whnf(&t);
        let (hf, hargs) = spine(&et);
        let ls = match &hf.k {
            K::Const(i, ls) if *i == rv.ind => ls.clone(),
            _ => return major.clone(),
        };
        // Lean 4.37: large-eliminating iff the recursor has one universe more than the first type of its block (4.38
        // checks the flag of the major premise's type before)
        if !env.renovated
            && (rv.all.is_empty()
                || env.consts[rec_c as usize].lparams.len() == env.consts[rv.all[0] as usize].lparams.len())
        {
            return major.clone();
        }
        let ctor = iv.ctors[0];
        let nf = match &env.consts[ctor as usize].kind {
            Kind::Ctor(_, _, _, nf) => *nf,
            _ => return major.clone(),
        };
        if hargs.len() < iv.nparams {
            return major.clone();
        }
        let mut r = mk_app_n(&mk_const(ctor, ls), &hargs[..iv.nparams]);
        let mut i = 0;
        while i < nf {
            r = mk_app(r, mk_proj(rv.ind, i as u32, major.clone()));
            i += 1;
        }
        r
    }

    fn iota(&mut self, c: u32, rv: &'a RecVal, ls: &Rc<Vec<Level>>, args: &[E]) -> Option<E> {
        let env = self.env;
        if env.renovated {
            // only recursors of large eliminators compute (the others have no rules)
            if rv.rules.is_empty() || !self.ind_val(rv.ind).map(|iv| iv.flags.large_elim).unwrap_or(false) {
                return None;
            }
        }
        let major_idx = rv.major_idx();
        if args.len() <= major_idx {
            return None;
        }
        let mut major = args[major_idx].clone();
        if rv.k {
            major = self.to_ctor_when_k(rv, &major);
        }
        let mt = self.infer(&major, true).ok()?;
        if !self.is_prop(&mt).unwrap_or(false) {
            major = self.whnf(&major);
        }
        let expanded = match &major.k {
            K::Lit(n) => Some(self.nat_lit_to_ctor(n)),
            K::Str(s) if !env.renovated => {
                let x = self.env.str_lit_to_ctor(s.as_str())?;
                Some(self.whnf(&x))
            }
            _ => None,
        };
        major = match expanded {
            Some(x) => x,
            None => self.to_ctor_when_struct(rv, c, &major),
        };
        let (cf, cargs) = spine(&major);
        let ctor = match &cf.k {
            K::Const(k, _) => *k,
            _ => return None,
        };
        let mut rule: Option<&'a RecRule> = None;
        for r in &rv.rules {
            if r.ctor == ctor {
                rule = Some(r);
            }
        }
        let rule = rule?;
        if rule.nfields > cargs.len() || ls.len() != env.consts[c as usize].lparams.len() {
            return None;
        }
        let rhs = self.inst_val(c, ctor, ls, &rule.rhs);
        let npre = rv.nparams + rv.nmotives + rv.nminors;
        let mut new_args: Vec<E> = Vec::with_capacity(npre + rule.nfields + args.len() - major_idx);
        new_args.extend_from_slice(&args[..npre]);
        // the constructor's own parameters may differ from the recursor's (nested inductives)
        new_args.extend_from_slice(&cargs[cargs.len() - rule.nfields..]);
        new_args.extend_from_slice(&args[major_idx + 1..]);
        Some(self.beta(&rhs, &new_args))
    }

    // Operations on Nat literals, like the ones the Lean kernel does with GMP.
    fn reduce_nat_e(&mut self, e: &E) -> Result<Option<E>, String> {
        if !matches!(e.k, K::App(_, _)) {
            return Ok(None);
        }
        let (f, args) = spine(e);
        self.reduce_nat(&f, &args)
    }

    fn reduce_nat(&mut self, f: &E, args: &[E]) -> Result<Option<E>, String> {
        let c = match &f.k {
            K::Const(c, ls) if ls.is_empty() => *c,
            _ => return Ok(None),
        };
        if c == self.env.nat_succ && args.len() == 1 {
            return match self.whnf_lit(&args[0]) {
                Some(n) => Ok(Some(mk_lit(n.succ()))),
                None => Ok(None),
            };
        }
        let mut op = NONE;
        for (cc, o) in &self.env.nat_ops {
            if *cc == c {
                op = *o;
            }
        }
        if op == NONE {
            return Ok(None);
        }
        if op >= OP_BYTES_SIZE {
            // `ByteArray.size b` and `ByteArray.getAsNat! b i`, on a literal `b` (0 out of bounds, as in Lean)
            if args.len() != (op - OP_BYTES_SIZE + 1) as usize {
                return Ok(None);
            }
            let b = self.whnf(&args[0]);
            let bytes = match &b.k {
                K::Bytes(v) => v.clone(),
                _ => return Ok(None),
            };
            if op == OP_BYTES_SIZE {
                return Ok(Some(mk_lit(Nat::Small(bytes.len() as u64))));
            }
            let i = match self.whnf_lit(&args[1]) {
                Some(i) => i,
                None => return Ok(None),
            };
            let v = match i.small() {
                Some(k) if (k as usize as u64) == k && (k as usize) < bytes.len() => bytes[k as usize] as u64,
                _ => 0,
            };
            return Ok(Some(mk_lit(Nat::Small(v))));
        }
        if args.len() != 2 {
            return Ok(None);
        }
        let x = match self.whnf_lit(&args[0]) {
            Some(x) => x,
            None => return Ok(None),
        };
        let y = match self.whnf_lit(&args[1]) {
            Some(y) => y,
            None => return Ok(None),
        };
        let r = match op {
            0 => x.add(&y),
            1 => x.sub(&y),
            2 => x.mul(&y),
            3 => x.div(&y),
            4 => x.rem(&y),
            5 => return Ok(Some(self.mk_bool(x.eq(&y)))),
            6 => return Ok(Some(self.mk_bool(x.le(&y)))),
            7 => {
                let k =
                    match y.small() {
                        Some(k) if k <= u32::MAX as u64 => k,
                        _ => return Err(
                            "the kernel refused to evaluate `Nat.pow` with an exponent that does not fit in 32 bits"
                                .to_string(),
                        ),
                    };
                let big = match x.small() {
                    Some(b) => b > 1,
                    None => true,
                };
                if big && k != 0 && x.size_bytes() > NAT_MAX_SIZE / (k as usize) {
                    return Err("the kernel refused to evaluate `Nat.pow`: the result would be too large".to_string());
                }
                x.pow(k)
            }
            8 => x.gcd(&y),
            9 => x.land(&y),
            10 => x.lor(&y),
            11 => x.xor(&y),
            12 => {
                if x.is_zero() {
                    Nat::zero()
                } else {
                    let k = match y.small() {
                        Some(k) if k <= u32::MAX as u64 => k,
                        _ => return Err(
                            "the kernel refused to evaluate `Nat.shiftLeft` with a shift that does not fit in 32 bits"
                                .to_string(),
                        ),
                    };
                    if x.size_bytes() + (k as usize) / 8 + 1 > NAT_MAX_SIZE {
                        return Err("the kernel refused a `Nat` numeral larger than the maximum size".to_string());
                    }
                    x.shl(k)
                }
            }
            _ => x.shr(&y),
        };
        if op <= 2 && r.size_bytes() > NAT_MAX_SIZE {
            return Err("the kernel refused a `Nat` numeral larger than the maximum size".to_string());
        }
        Ok(Some(mk_lit(r)))
    }

    // The value of `e` as a literal, if its weak head normal form is a literal or `Nat.zero` (like `is_nat_lit_ext`).
    fn whnf_lit(&mut self, e: &E) -> Option<Nat> {
        let w = self.whnf(e);
        match &w.k {
            K::Lit(n) => Some(n.clone()),
            K::Const(c, _) if *c == self.env.nat_zero => Some(Nat::zero()),
            _ => None,
        }
    }

    fn mk_bool(&self, b: bool) -> E {
        mk_const0(if b { self.env.bool_true } else { self.env.bool_false })
    }

    // A constant's body with its universes instantiated, memoized: polymorphic ones (HAdd.hAdd.{0,0,0},
    // ite.{1}, List.rec...) are unfolded millions of times with the same levels.
    fn inst_val(&mut self, c: u32, slot: u32, ls: &Rc<Vec<Level>>, v: &E) -> E {
        if ls.is_empty() || !v.lp() {
            return v.clone();
        }
        if let Some(list) = self.lp_cache.get(&(c, slot)) {
            for (k, r) in list {
                if Rc::ptr_eq(k, ls) || **k == **ls {
                    return r.clone();
                }
            }
        }
        let r = inst_lparams(v, &self.env.consts[c as usize].ps, ls);
        match self.lp_cache.get_mut(&(c, slot)) {
            Some(list) => list.push((ls.clone(), r.clone())),
            None => {
                self.lp_cache.insert((c, slot), vec![(ls.clone(), r.clone())]);
            }
        }
        r
    }

    // The hint of the head constant if it is a definition that can be unfolded (`is_delta`).
    fn delta_hint(&self, e: &E) -> Option<u32> {
        let mut cur = e;
        while let K::App(f, _) = &cur.k {
            cur = f;
        }
        match &cur.k {
            K::Const(c, ls) => {
                let info = &self.env.consts[*c as usize];
                match &info.kind {
                    Kind::Defn(_, h) if ls.len() == info.lparams.len() => Some(*h),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn unfold(&mut self, e: &E) -> Option<E> {
        let (f, args) = spine(e);
        self.unfold_spine(&f, &args)
    }

    fn unfold_spine(&mut self, f: &E, args: &[E]) -> Option<E> {
        let env = self.env;
        match &f.k {
            K::Const(c, ls) => match &env.consts[*c as usize].kind {
                Kind::Defn(v, _) if ls.len() == env.consts[*c as usize].lparams.len() => {
                    let v = self.inst_val(*c, u32::MAX, ls, v);
                    Some(self.beta(&v, args))
                }
                _ => None,
            },
            _ => None,
        }
    }

    pub fn whnf(&mut self, e: &E) -> E {
        match &e.k {
            K::Sort(_) | K::Pi(_, _) | K::Lam(_, _) | K::Lit(_) | K::Str(_) | K::Bytes(_) | K::BVar(_) => {
                return e.clone()
            }
            K::FVar(i) if !self.lets.contains_key(i) => return e.clone(),
            _ => {}
        }
        if let Some(r) = self.whnf_cache.get(&key(e)) {
            return r.clone();
        }
        let mut t = e.clone();
        let r = loop {
            let t1 = self.whnf_core(&t, false);
            if !matches!(t1.k, K::App(_, _) | K::Const(_, _)) {
                break t1; // neither a Nat operation nor a constant to unfold
            }
            let (f, args) = spine(&t1);
            match self.reduce_nat(&f, &args) {
                Ok(Some(v)) => break v,
                Ok(None) => {}
                Err(m) => {
                    // too large: Lean rejects the declaration
                    self.fatal = Some(m);
                    break t1;
                }
            }
            match self.unfold_spine(&f, &args) {
                Some(t2) => t = t2,
                None => break t1,
            }
        };
        self.whnf_cache.insert(key(e), r.clone());
        r
    }

    // ----------------------------------------------------------------------------------- inference

    // Lean's `infer_constant`: safe declarations may use neither unsafe nor partial constants, partial ones no unsafe ones.
    fn may_use(&self, c: u32) -> Result<(), String> {
        if self.env.safety.is_empty() {
            return Ok(());
        }
        match self.env.safety.get(&c) {
            Some(Safety::Unsafe) if self.env.mode != Safety::Unsafe => {
                Err(format!("invalid declaration, it uses unsafe declaration `{}`", self.env.consts[c as usize].name))
            }
            Some(Safety::Partial) if self.env.mode == Safety::Safe => Err(format!(
                "invalid declaration, safe declaration must not contain partial declaration `{}`",
                self.env.consts[c as usize].name
            )),
            _ => Ok(()),
        }
    }

    pub fn ensure_sort_of(&mut self, t: &E) -> Result<Level, String> {
        if let K::Sort(l) = &t.k {
            return Ok((**l).clone());
        }
        let w = self.whnf(t);
        match &w.k {
            K::Sort(l) => Ok((**l).clone()),
            _ => Err(format!("expected a type, but got `{}`", self.env.show(t))),
        }
    }

    // Checks that `t` is a type and returns its universe.
    pub fn ensure_type(&mut self, t: &E) -> Result<Level, String> {
        let s = self.infer(t, false)?;
        self.ensure_sort_of(&s)
    }

    pub fn is_prop(&mut self, t: &E) -> Result<bool, String> {
        let s = self.infer(t, true)?;
        let l = self.ensure_sort_of(&s)?;
        Ok(level_is_zero(&l))
    }

    fn check_level(&self, l: &Level) -> Result<(), String> {
        if if self.ps.is_empty() { lnparams(l) > self.nlparams } else { !params_in(l, &self.ps) } {
            return Err("universe parameter out of scope".to_string());
        }
        Ok(())
    }

    pub fn infer(&mut self, e: &E, only: bool) -> Result<E, String> {
        {
            let cache = if only { &self.infer_only_cache } else { &self.infer_cache };
            if let Some(r) = cache.get(&key(e)) {
                return Ok(r.clone());
            }
        }
        let r = match &e.k {
            K::BVar(_) => return Err("loose bound variable".to_string()),
            K::FVar(i) => self.lctx[*i as usize].clone(),
            K::Sort(l) => {
                if !only {
                    self.check_level(l)?;
                }
                mk_sort(lsucc(l))
            }
            K::Const(c, ls) => {
                let info = &self.env.consts[*c as usize];
                if info.lparams.len() != ls.len() {
                    return Err(format!(
                        "`{}` expects {} universes but got {}",
                        info.name,
                        info.lparams.len(),
                        ls.len()
                    ));
                }
                if !only {
                    self.may_use(*c)?;
                    for l in ls.iter() {
                        self.check_level(l)?;
                    }
                }
                inst_lparams(&info.ty, &info.ps, ls)
            }
            K::Lit(_) | K::Str(_) | K::Bytes(_) => {
                // the type of a literal is a constant: used like one (an unsafe `def String : Prop := False` must not
                // make `"x"` a proof of `False`)
                let (c, what) = match &e.k {
                    K::Lit(_) => (self.env.nat, "numeral without `Nat`"),
                    K::Str(_) => (self.env.string, "string literal without `String`"),
                    _ => (self.env.byte_array, "byte array literal without `ByteArray`"),
                };
                if c == NONE {
                    return Err(what.to_string());
                }
                self.env.literal_shape(match &e.k {
                    K::Lit(_) => LIT_NAT,
                    K::Str(_) => LIT_STR,
                    _ => LIT_BYTES,
                })?;
                if !only {
                    self.may_use(c)?;
                }
                mk_const0(c)
            }
            K::App(_, _) => self.infer_app(e, only)?,
            K::Proj(st, i, x) => self.infer_proj(*st, *i, x, only)?,
            K::Lam(_, _) => self.infer_lam(e, only)?,
            K::Pi(_, _) => self.infer_pi(e, only)?,
            K::Let(lx) => {
                let (t, v, b) = (&lx.0, &lx.1, &lx.2);
                if !only {
                    self.ensure_type(t)?;
                    let vt = self.infer(v, false)?;
                    if !self.is_def_eq(&vt, t) {
                        return Err("the `let` value does not have the declared type".to_string());
                    }
                }
                // As Lean's `infer_let`: the body is checked with the variable bound to its value in the local
                // context, not with the value substituted, so arithmetic on it is not folded (`lazy_delta` folds
                // closed terms only), and an expensive value is computed only if the body needs it.
                let x = self.new_fvar(t.clone());
                self.lets.insert(x, v.clone());
                let r = self.infer(&instantiate1(b, &mk_fvar(x)), only)?;
                let a = abstract_fvars(&r, &[x]);
                if a.lbr() > 0 {
                    mk_let(t.clone(), v.clone(), a)
                } else {
                    r
                }
            }
        };
        if only {
            self.infer_only_cache.insert(key(e), r.clone());
        } else {
            self.infer_cache.insert(key(e), r.clone());
        }
        Ok(r)
    }

    fn infer_proj(&mut self, st: u32, i: u32, x: &E, only: bool) -> Result<E, String> {
        let env = self.env;
        let xt0 = self.infer(x, only)?;
        let xt = self.whnf(&xt0);
        let (f, args) = spine(&xt);
        let ls = match &f.k {
            K::Const(c, ls) if *c == st => ls.clone(),
            _ => return Err(format!("projection of something that is not `{}`", env.consts[st as usize].name)),
        };
        // Lean 4.38: the type has the `hasProjections` flag (one constructor, no indices, not impredicative), and any
        // field can be projected. Lean 4.37: one constructor, and only proofs out of a proof.
        let (np, ctor) = match &env.consts[st as usize].kind {
            Kind::Ind(iv) if env.renovated && iv.flags.projs && iv.ctors.len() == 1 && args.len() == iv.nparams => {
                (iv.nparams, iv.ctors[0])
            }
            Kind::Ind(iv) if !env.renovated && iv.ctors.len() == 1 && args.len() == iv.nparams + iv.nindices => {
                (iv.nparams, iv.ctors[0])
            }
            _ => return Err(format!("invalid projection of `{}`", env.consts[st as usize].name)),
        };
        let mut t = inst_lparams(&env.consts[ctor as usize].ty, &env.consts[ctor as usize].ps, &ls);
        let mut k = 0;
        while k < np {
            t = self.whnf(&t);
            t = match &t.k {
                K::Pi(_, b) => instantiate1(b, &args[k]),
                _ => return Err("malformed constructor".to_string()),
            };
            k += 1;
        }
        let is_prop_type = !env.renovated && self.is_prop(&xt)?;
        let mut j = 0;
        while j < i {
            t = self.whnf(&t);
            let (d, b) = match &t.k {
                K::Pi(d, b) => (d.clone(), b.clone()),
                _ => return Err("projection index too large".to_string()),
            };
            if b.lbr() > 0 {
                // a later field depends on this one: from a proof, only proofs can be projected
                if is_prop_type && !self.is_prop(&d)? {
                    return Err("projection of data out of a proof".to_string());
                }
                t = instantiate1(&b, &mk_proj(st, j, x.clone()));
            } else {
                t = b;
            }
            j += 1;
        }
        t = self.whnf(&t);
        let ft = match &t.k {
            K::Pi(d, _) => d.clone(),
            _ => return Err("projection index too large".to_string()),
        };
        if is_prop_type && !self.is_prop(&ft)? {
            return Err("projection of data out of a proof".to_string());
        }
        Ok(ft)
    }

    fn infer_app(&mut self, e: &E, only: bool) -> Result<E, String> {
        let (f, args) = spine(e);
        let mut ft = self.infer(&f, only)?;
        for a in &args {
            let pi = match &ft.k {
                K::Pi(_, _) => ft.clone(),
                _ => self.whnf(&ft),
            };
            let (d, b) = match &pi.k {
                K::Pi(d, b) => (d.clone(), b.clone()),
                _ => {
                    return Err(format!(
                        "application of a non-function: `{}` has type `{}`",
                        self.env.show(&f),
                        self.env.show(&ft)
                    ))
                }
            };
            if !only {
                let at = self.infer(a, false)?;
                // `eagerReduce _ _` arguments are checked with eager Nat reduction (open terms included)
                let eager = self.env.eager_reduce != NONE && head_const(a) == Some(self.env.eager_reduce) && {
                    let (_, xs) = spine(a);
                    xs.len() == 2
                };
                let saved = self.eager;
                if eager {
                    self.eager = true;
                }
                let ok = self.is_def_eq(&at, &d);
                self.eager = saved;
                if !ok {
                    return Err(format!(
                        "argument with wrong type in `{}`:\n  `{}` has type\n  {}\nbut is expected to have type\n  {}",
                        self.env.show(&f),
                        self.env.show(a),
                        self.env.show(&at),
                        self.env.show(&d)
                    ));
                }
            }
            ft = instantiate1(&b, a);
        }
        Ok(ft)
    }

    fn infer_lam(&mut self, e: &E, only: bool) -> Result<E, String> {
        let mut fvs: Vec<u32> = Vec::new();
        let mut cur = e.clone();
        loop {
            let (d, b) = match &cur.k {
                K::Lam(d, b) => (d.clone(), b.clone()),
                _ => break,
            };
            let d = instantiate(&d, &self.fvar_exprs(&fvs));
            if !only {
                self.ensure_type(&d)?;
            }
            let f = self.new_fvar(d);
            fvs.push(f);
            cur = b;
        }
        let body = instantiate(&cur, &self.fvar_exprs(&fvs));
        let bt = self.infer(&body, only)?;
        Ok(self.mk_pi_fvars(&fvs, &bt))
    }

    fn infer_pi(&mut self, e: &E, only: bool) -> Result<E, String> {
        let mut fvs: Vec<u32> = Vec::new();
        let mut levels: Vec<Level> = Vec::new();
        let mut cur = e.clone();
        loop {
            let (d, b) = match &cur.k {
                K::Pi(d, b) => (d.clone(), b.clone()),
                _ => break,
            };
            let d = instantiate(&d, &self.fvar_exprs(&fvs));
            let s = self.infer(&d, only)?;
            levels.push(self.ensure_sort_of(&s)?);
            let f = self.new_fvar(d);
            fvs.push(f);
            cur = b;
        }
        let body = instantiate(&cur, &self.fvar_exprs(&fvs));
        let s = self.infer(&body, only)?;
        let mut l = self.ensure_sort_of(&s)?;
        let mut k = levels.len();
        while k > 0 {
            k -= 1;
            l = limax(&levels[k], &l);
        }
        Ok(mk_sort(l))
    }

    // ----------------------------------------------------------------------------- definitional equality

    pub fn is_def_eq(&mut self, a: &E, b: &E) -> bool {
        if expr_eq(a, b) {
            return true;
        }
        if self.fatal.is_some() {
            return false;
        }
        let k = pair_key(a, b);
        if self.eq_cache.contains_key(&k) {
            return true;
        }
        if self.neq_cache.contains_key(&k) {
            return false;
        }
        let mut undecided = false;
        if self.machine_gave_up == 0 && self.closed_data(a, b) {
            let env = self.env;
            let m = self.machine.get_or_insert_with(|| crate::machine::Machine::new(env));
            match m.closed_def_eq(a, b) {
                Some(true) => {
                    self.eq_cache.insert(k, ());
                    return true;
                }
                Some(false) => return false,
                None => undecided = true,
            }
        }
        self.machine_gave_up += undecided as u32;
        let r = self.def_eq_core(a, b);
        self.machine_gave_up -= undecided as u32;
        if r {
            self.eq_cache.insert(k, ());
        } else if !self.eager {
            self.neq_cache.insert(k, ());
        }
        r
    }

    // Is it worth trying the call-by-need machine (machine.rs)? Both sides closed, and one of them looking like data (a
    // literal or an applied constructor), as in `decide p =?= true`.
    fn closed_data(&self, a: &E, b: &E) -> bool {
        let closed = |e: &E| e.lbr() == 0 && !e.fv() && !e.lp();
        let data = |e: &E| match &e.k {
            K::Lit(_) => true,
            _ => match head_const(e) {
                Some(c) => matches!(self.env.consts[c as usize].kind, Kind::Ctor(_, _, _, _)),
                None => false,
            },
        };
        closed(a) && closed(b) && (data(a) || data(b))
    }

    fn levels_eq(ls: &[Level], ms: &[Level]) -> bool {
        if ls.len() != ms.len() {
            return false;
        }
        let mut i = 0;
        while i < ls.len() {
            if !level_eq(&ls[i], &ms[i]) {
                return false;
            }
            i += 1;
        }
        true
    }

    fn quick(&mut self, a: &E, b: &E) -> Option<bool> {
        if expr_eq(a, b) || self.eq_cache.contains_key(&pair_key(a, b)) {
            return Some(true);
        }
        match (&a.k, &b.k) {
            (K::Sort(x), K::Sort(y)) => Some(level_eq(x, y)),
            (K::Lam(_, _), K::Lam(_, _)) => Some(self.def_eq_binding(a, b)),
            (K::Pi(_, _), K::Pi(_, _)) => Some(self.def_eq_binding(a, b)),
            (K::Lit(x), K::Lit(y)) => Some(x.eq(y)),
            (K::Str(x), K::Str(y)) => Some(x == y),
            (K::Bytes(x), K::Bytes(y)) => Some(x == y),
            _ => None,
        }
    }

    fn def_eq_binding(&mut self, a: &E, b: &E) -> bool {
        let mut fvs: Vec<u32> = Vec::new();
        let mut x = a.clone();
        let mut y = b.clone();
        loop {
            let (dx, bx, dy, by) = match (&x.k, &y.k) {
                (K::Lam(dx, bx), K::Lam(dy, by)) => (dx.clone(), bx.clone(), dy.clone(), by.clone()),
                (K::Pi(dx, bx), K::Pi(dy, by)) => (dx.clone(), bx.clone(), dy.clone(), by.clone()),
                _ => break,
            };
            let vals = self.fvar_exprs(&fvs);
            let same = expr_eq(&dx, &dy);
            let dy = instantiate(&dy, &vals);
            if !same {
                let dx = instantiate(&dx, &vals);
                if !self.is_def_eq(&dx, &dy) {
                    return false;
                }
            }
            let f = self.new_fvar(dy);
            fvs.push(f);
            x = bx;
            y = by;
        }
        let vals = self.fvar_exprs(&fvs);
        let x = instantiate(&x, &vals);
        let y = instantiate(&y, &vals);
        self.is_def_eq(&x, &y)
    }

    fn def_eq_proof_irrel(&mut self, a: &E, b: &E) -> Option<bool> {
        let ta = self.infer(a, true).ok()?;
        if !self.is_prop(&ta).ok()? {
            return None;
        }
        let tb = self.infer(b, true).ok()?;
        Some(self.is_def_eq(&ta, &tb))
    }

    fn def_eq_core(&mut self, a: &E, b: &E) -> bool {
        if let Some(r) = self.quick(a, b) {
            return r;
        }
        // proofs by reflection: a closed `t =?= true` is decided by evaluating `t`
        if self.env.bool_true != NONE && (!a.fv() || self.eager) {
            if let K::Const(c, _) = &b.k {
                if *c == self.env.bool_true {
                    let w = self.whnf(a);
                    if matches!(&w.k, K::Const(d, _) if *d == self.env.bool_true) {
                        return true;
                    }
                }
            }
        }
        if let Some(r) = self.def_eq_proof_irrel(a, b) {
            return r;
        }
        let mut a1 = self.whnf_core(a, true);
        let mut b1 = self.whnf_core(b, true);
        if !Rc::ptr_eq(&a1, a) || !Rc::ptr_eq(&b1, b) {
            if let Some(r) = self.quick(&a1, &b1) {
                return r;
            }
        }
        if let Some(r) = self.lazy_delta(&mut a1, &mut b1) {
            return r;
        }
        match (&a1.k, &b1.k) {
            (K::Const(c, ls), K::Const(d, ms)) if c == d && Tc::levels_eq(ls, ms) => return true,
            (K::FVar(x), K::FVar(y)) if x == y => return true,
            (K::Proj(s, i, x), K::Proj(t, j, y)) if s == t && i == j => {
                let (s, i) = (*s, *i as usize);
                if self.lazy_delta_proj(x.clone(), y.clone(), s, i) {
                    return true;
                }
            }
            _ => {}
        }
        // whnf_core again, now reducing projections with whnf
        let a2 = self.whnf_core(&a1, false);
        let b2 = self.whnf_core(&b1, false);
        if !Rc::ptr_eq(&a2, &a1) || !Rc::ptr_eq(&b2, &b1) {
            return self.def_eq_core(&a2, &b2);
        }
        if self.def_eq_app(&a1, &b1) {
            return true;
        }
        if self.try_eta(&a1, &b1) || self.try_eta(&b1, &a1) {
            return true;
        }
        if self.try_eta_struct(&a1, &b1) || self.try_eta_struct(&b1, &a1) {
            return true;
        }
        if !self.env.renovated {
            if let Some(r) = self.try_str_lit(&a1, &b1) {
                return r;
            }
            if let Some(r) = self.try_str_lit(&b1, &a1) {
                return r;
            }
        }
        self.def_eq_unit_like(&a1, &b1)
    }

    fn def_eq_app(&mut self, a: &E, b: &E) -> bool {
        if !matches!(a.k, K::App(_, _)) || !matches!(b.k, K::App(_, _)) {
            return false;
        }
        let (fa, xa) = spine(a);
        let (fb, xb) = spine(b);
        if xa.len() != xb.len() || !self.is_def_eq(&fa, &fb) {
            return false;
        }
        let mut i = 0;
        while i < xa.len() {
            if !self.is_def_eq(&xa[i], &xb[i]) {
                return false;
            }
            i += 1;
        }
        true
    }

    fn def_eq_args(&mut self, a: &E, b: &E) -> bool {
        let (_, xa) = spine(a);
        let (_, xb) = spine(b);
        if xa.len() != xb.len() {
            return false;
        }
        let mut i = 0;
        while i < xa.len() {
            if !self.is_def_eq(&xa[i], &xb[i]) {
                return false;
            }
            i += 1;
        }
        true
    }

    // (fun x => t) =?= s  by eta-expanding s. Lean 4.38 also eta-expands a partial application of a recursor of a K-like
    // or eta type and reduces it on the fresh major premise (lean4#12520).
    fn try_eta(&mut self, a: &E, b: &E) -> bool {
        if !matches!(a.k, K::Lam(_, _)) || matches!(b.k, K::Lam(_, _)) {
            if self.env.renovated {
                if let Some(nb) = self.eta_expand_iota_rec(b) {
                    return self.is_def_eq(a, &nb);
                }
            }
            return false;
        }
        let bt = match self.infer(b, true) {
            Ok(t) => t,
            Err(_) => return false,
        };
        let bt = self.whnf(&bt);
        let d = match &bt.k {
            K::Pi(d, _) => d.clone(),
            _ => return false,
        };
        let eb = mk_lam(d, mk_app(b.clone(), mk_bvar(0)));
        self.is_def_eq(a, &eb)
    }

    // `rec ps ms` with fewer arguments than the major premise, for a K-like or eta type: `fun xs => rec ps ms xs` with the
    // fresh major reduced, if it reduces.
    fn eta_expand_iota_rec(&mut self, s: &E) -> Option<E> {
        let (f, args) = spine(s);
        let (c, ls) = match &f.k {
            K::Const(c, ls) => (*c, ls.clone()),
            _ => return None,
        };
        let env = self.env;
        let rv = match &env.consts[c as usize].kind {
            Kind::Rec(rv) => rv,
            _ => return None,
        };
        if args.len() > rv.major_idx() || (!rv.k && self.has_eta(rv.ind).is_none()) {
            return None;
        }
        let n = rv.major_idx() + 1 - args.len();
        let st = self.infer(s, true).ok()?;
        let mut st = self.whnf(&st);
        let mut fvs: Vec<u32> = Vec::with_capacity(n);
        let mut app = s.clone();
        while fvs.len() < n {
            let (d, b) = match &st.k {
                K::Pi(d, b) => (d.clone(), b.clone()),
                _ => return None,
            };
            let x = self.new_fvar(d);
            fvs.push(x);
            app = mk_app(app, mk_fvar(x));
            let nt = instantiate1(&b, &mk_fvar(x));
            st = self.whnf(&nt);
        }
        let (_, all) = spine(&app);
        let r = self.iota(c, rv, &ls, &all)?;
        Some(self.mk_lam_fvars(&fvs, &r))
    }

    // t =?= mk s1 ... sn  where mk is a structure's constructor: compare t.i with si
    fn try_eta_struct(&mut self, t: &E, s: &E) -> bool {
        let ctor = match self.is_ctor_app(s) {
            Some(c) => c,
            None => return false,
        };
        let (ind, np, nf) = match &self.env.consts[ctor as usize].kind {
            Kind::Ctor(ind, _, np, nf) => (*ind, *np, *nf),
            _ => return false,
        };
        if self.has_eta(ind).is_none() {
            return false;
        }
        let (_, sargs0) = spine(s);
        if sargs0.len() > np + nf {
            return false;
        }
        let tt = match self.infer(t, true) {
            Ok(x) => x,
            Err(_) => return false,
        };
        let mut st = match self.infer(s, true) {
            Ok(x) => x,
            Err(_) => return false,
        };
        if !self.is_def_eq(&tt, &st) {
            return false;
        }
        // a partially applied constructor: compare both sides applied to fresh variables
        let mut t = t.clone();
        let mut s = s.clone();
        while let K::Pi(d, b) = &st.k {
            let x = self.new_fvar(d.clone());
            let b = b.clone();
            t = mk_app(t, mk_fvar(x));
            s = mk_app(s, mk_fvar(x));
            st = instantiate1(&b, &mk_fvar(x));
        }
        let (_, sargs) = spine(&s);
        if sargs.len() != np + nf {
            return false;
        }
        let mut i = np;
        while i < sargs.len() {
            let p = mk_proj(ind, (i - np) as u32, t.clone());
            if !self.is_def_eq(&p, &sargs[i]) {
                return false;
            }
            i += 1;
        }
        true
    }

    fn try_str_lit(&mut self, t: &E, s: &E) -> Option<bool> {
        let lit = match &t.k {
            K::Str(x) => x.clone(),
            _ => return None,
        };
        match &s.k {
            K::App(f, _) if matches!(&f.k, K::Const(c, _) if *c == self.env.string_of_list) => {}
            _ => return None,
        }
        let x = self.env.str_lit_to_ctor(lit.as_str())?;
        let w = self.whnf(&x);
        Some(self.def_eq_core(&w, s))
    }

    // Lean 4.38's unit-like types: after the arrows, a type with eta whose fields (instantiated) are all propositions or
    // unit-like themselves.
    fn is_unit_like(&mut self, t: &E) -> bool {
        if let Some(r) = self.unit_like_cache.get(&key(t)) {
            return *r;
        }
        let r = self.is_unit_like_core(t);
        self.unit_like_cache.insert(key(t), r);
        r
    }

    fn is_unit_like_core(&mut self, t: &E) -> bool {
        let mut i = self.whnf(t);
        while let K::Pi(d, b) = &i.k {
            let x = self.new_fvar(d.clone());
            let n = instantiate1(b, &mk_fvar(x));
            i = self.whnf(&n);
        }
        let (f, args) = spine(&i);
        let (ind, ls) = match &f.k {
            K::Const(c, ls) => (*c, ls.clone()),
            _ => return false,
        };
        let ctor = match self.has_eta(ind) {
            Some(iv) => iv.ctors[0],
            None => return false,
        };
        let mut ct = inst_lparams(&self.env.consts[ctor as usize].ty, &self.env.consts[ctor as usize].ps, &ls);
        for _ in 0..args.len() {
            ct = match &ct.k {
                K::Pi(_, b) => b.clone(),
                _ => return false,
            };
        }
        ct = instantiate(&ct, &args);
        while let K::Pi(d, b) = &ct.k {
            let (d, b) = (d.clone(), b.clone());
            if !self.is_prop(&d).unwrap_or(false) && !self.is_unit_like(&d) {
                return false;
            }
            let x = self.new_fvar(d);
            let n = instantiate1(&b, &mk_fvar(x));
            ct = self.whnf(&n);
        }
        true
    }

    // Two elements of a unit-like type are equal. Lean 4.37: a structure whose constructor has no fields. Lean 4.38: a
    // structure whose fields are all proofs or unit-like, or a function type into one.
    fn def_eq_unit_like(&mut self, a: &E, b: &E) -> bool {
        let at = match self.infer(a, true) {
            Ok(t) => t,
            Err(_) => return false,
        };
        let at = self.whnf(&at);
        if self.env.renovated {
            if !self.is_unit_like(&at) {
                return false;
            }
        } else {
            let ind = match head_const(&at) {
                Some(i) => i,
                None => return false,
            };
            let ctor = match self.has_eta(ind) {
                Some(iv) => iv.ctors[0],
                None => return false,
            };
            if !matches!(self.env.consts[ctor as usize].kind, Kind::Ctor(_, _, _, 0)) {
                return false;
            }
        }
        let bt = match self.infer(b, true) {
            Ok(t) => t,
            Err(_) => return false,
        };
        self.def_eq_core(&at, &bt)
    }

    fn is_nat_zero(&self, e: &E) -> bool {
        match &e.k {
            K::Lit(n) => n.is_zero(),
            K::Const(c, _) => *c == self.env.nat_zero,
            _ => false,
        }
    }

    fn nat_pred(&self, e: &E) -> Option<E> {
        match &e.k {
            K::Lit(n) if !n.is_zero() => Some(mk_lit(n.pred())),
            K::App(f, a) if matches!(&f.k, K::Const(c, _) if *c == self.env.nat_succ) => Some(a.clone()),
            _ => None,
        }
    }

    fn def_eq_offset(&mut self, a: &E, b: &E) -> Option<bool> {
        if self.is_nat_zero(a) && self.is_nat_zero(b) {
            return Some(true);
        }
        let pa = self.nat_pred(a)?;
        let pb = self.nat_pred(b)?;
        Some(self.def_eq_core(&pa, &pb))
    }

    // `s.i args` that whnf_core can reduce (a projection out of a structure instance)
    fn try_unfold_proj_app(&mut self, e: &E) -> Option<E> {
        let mut cur = e;
        while let K::App(f, _) = &cur.k {
            cur = f;
        }
        if !matches!(cur.k, K::Proj(_, _, _)) {
            return None;
        }
        let r = self.whnf_core(e, false);
        if expr_eq(&r, e) {
            None
        } else {
            Some(r)
        }
    }

    // One lazy delta step: unfolds the side with the larger hint (both when equal), first trying the arguments when the
    // heads are the same regular definition. Some(r) is a verdict; None means continue.
    fn lazy_delta_step(&mut self, a: &mut E, b: &mut E) -> Option<Option<bool>> {
        let ha = self.delta_hint(a);
        let hb = self.delta_hint(b);
        match (ha, hb) {
            (None, None) => return Some(None),
            (Some(_), None) => {
                if let Some(nb) = self.try_unfold_proj_app(b) {
                    *b = nb;
                } else {
                    let u = self.unfold(a)?;
                    *a = self.whnf_core(&u, true);
                }
            }
            (None, Some(_)) => {
                if let Some(na) = self.try_unfold_proj_app(a) {
                    *a = na;
                } else {
                    let u = self.unfold(b)?;
                    *b = self.whnf_core(&u, true);
                }
            }
            (Some(x), Some(y)) => {
                if x > y {
                    let u = self.unfold(a)?;
                    *a = self.whnf_core(&u, true);
                } else if y > x {
                    let u = self.unfold(b)?;
                    *b = self.whnf_core(&u, true);
                } else {
                    if matches!(a.k, K::App(_, _)) && matches!(b.k, K::App(_, _)) && hint_is_regular(x) {
                        let same = match (head_const(a), head_const(b)) {
                            (Some(c), Some(d)) => c == d,
                            _ => false,
                        };
                        if same {
                            let k = pair_key(a, b);
                            if !self.fail_cache.contains_key(&k) {
                                let (fa, _) = spine(a);
                                let (fb, _) = spine(b);
                                let lv = match (&fa.k, &fb.k) {
                                    (K::Const(_, ls), K::Const(_, ms)) => Tc::levels_eq(ls, ms),
                                    _ => false,
                                };
                                if lv && self.def_eq_args(a, b) {
                                    return Some(Some(true));
                                }
                                self.fail_cache.insert(k, ());
                            }
                        }
                    }
                    let u = self.unfold(a)?;
                    *a = self.whnf_core(&u, true);
                    let v = self.unfold(b)?;
                    *b = self.whnf_core(&v, true);
                }
            }
        }
        self.quick(a, b).map(Some)
    }

    fn lazy_delta(&mut self, a: &mut E, b: &mut E) -> Option<bool> {
        loop {
            if let Some(r) = self.def_eq_offset(a, b) {
                return Some(r);
            }
            if (!a.fv() && !b.fv()) || self.eager {
                match self.reduce_nat_e(a) {
                    Ok(Some(x)) => return Some(self.def_eq_core(&x, b)),
                    Ok(None) => {}
                    Err(m) => {
                        self.fatal = Some(m);
                        return Some(false);
                    }
                }
                match self.reduce_nat_e(b) {
                    Ok(Some(y)) => return Some(self.def_eq_core(a, &y)),
                    Ok(None) => {}
                    Err(m) => {
                        self.fatal = Some(m);
                        return Some(false);
                    }
                }
            }
            if self.fatal.is_some() {
                return Some(false);
            }
            if let Some(v) = self.lazy_delta_step(a, b) {
                return v;
            }
        }
    }

    // t.i =?= s.i : lazily unfold t and s, then compare the projections or the structures
    fn lazy_delta_proj(&mut self, mut a: E, mut b: E, st: u32, i: usize) -> bool {
        loop {
            match self.lazy_delta_step(&mut a, &mut b) {
                None => {}
                Some(Some(true)) => return true,
                Some(_) => {
                    if let Some(x) = self.reduce_proj_core(&a, st, i) {
                        if let Some(y) = self.reduce_proj_core(&b, st, i) {
                            return self.def_eq_core(&x, &y);
                        }
                    }
                    return self.def_eq_core(&a, &b);
                }
            }
        }
    }
}

#[cfg(test)]
mod level_tests {
    // `imax u0 (imax u1 (… u15))`, as the types of Mathlib's category theory have: comparing it took a split per
    // assignment of 16 parameters, or worse an enumeration, before parameters were split only as needed.
    #[test]
    fn level_compare_many_params() {
        let mut a = Level::Param(15);
        for i in (0..15).rev() {
            a = Level::IMax(Rc::new(Level::Param(i)), Rc::new(a));
        }
        let b = Level::Max(Rc::new(a.clone()), Rc::new(Level::Param(15)));
        assert!(level_eq(&a, &b));
        assert!(level_geq(&a, &Level::Param(0)) == false);
        assert!(level_geq(&lsucc(&a), &a));
    }

    // `max over i of imax (max u_i u_(i+1)) (max v_i v_(i+1))` against itself in the opposite order: 2^50 cases if each
    // v_i is split into zero and nonzero.
    #[test]
    fn level_compare_max_of_imax() {
        let n = 50;
        let max = |a: u32, b: u32| lmax(&Level::Param(a), &Level::Param(b));
        let (mut a, mut b) = (Level::Zero, Level::Zero);
        for i in 0..n {
            let j = (i + 1) % n;
            a = lmax(&a, &limax(&max(i, j), &max(n + i, n + j)));
            b = lmax(&limax(&max(j, i), &max(n + j, n + i)), &b);
        }
        assert!(level_eq(&a, &b));
        assert!(!level_geq(&a, &lsucc(&b)));
        assert!(!level_geq(&a, &Level::Param(0)));
    }

    // Two copies of `x64` where `x(k+1) = x(k) x(k)`: 2^64 nodes as trees, 64 as graphs (Mathlib's
    // `colimitLimitToLimitColimit_surjective` made lll compare such copies, at different addresses, for hours).
    #[test]
    fn expr_eq_on_graphs() {
        let copy = |leaf: u32| {
            let mut x = mk_bvar(leaf);
            for _ in 0..64 {
                x = mk_app(x.clone(), x);
            }
            x
        };
        assert!(expr_eq(&copy(0), &copy(0)));
        assert!(!expr_eq(&copy(0), &copy(1)));
    }

    use super::*;

    // Small deterministic generator (xorshift), so a failure reproduces.
    fn next(seed: &mut u64) -> u64 {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        *seed
    }

    fn gen(seed: &mut u64, depth: u32) -> Level {
        let k = next(seed) % if depth == 0 { 2 } else { 5 };
        match k {
            0 => lnum(next(seed) % 3),
            1 => Level::Param((next(seed) % 3) as u32),
            2 => lsucc(&gen(seed, depth - 1)),
            3 => lmax(&gen(seed, depth - 1), &gen(seed, depth - 1)),
            _ => limax(&gen(seed, depth - 1), &gen(seed, depth - 1)),
        }
    }

    // The fast paths (flattening, imax case split) agree with exhaustive enumeration.
    #[test]
    fn fast_comparison_matches_enumeration() {
        let mut seed: u64 = 0x9e3779b97f4a7c15;
        let mut n = 0;
        while n < 100000 {
            let a = gen(&mut seed, 3);
            let b = if next(&mut seed) % 4 == 0 { a.clone() } else { gen(&mut seed, 3) };
            let names = vec!["u".to_string(), "v".to_string(), "w".to_string()];
            for mode in [0u32, 1] {
                assert!(
                    lcompare(&a, &b, mode) == lcompare_enum(&a, &b, mode),
                    "{} vs {} mode {}",
                    show_level(&a, &names),
                    show_level(&b, &names),
                    mode
                );
            }
            n += 1;
        }
    }
}
