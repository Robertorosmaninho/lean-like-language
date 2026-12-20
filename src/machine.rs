// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// Kernel fast path for equality of closed terms: a lazy (call-by-need) Krivine machine.
//
// The kernel reduces by substitution: each β instantiates the body, rebuilding the term, and the whnf cache acts as
// memoization, storing every intermediate term. For closed terms (proofs by `decide`), this machine evaluates with
// environments and memoized thunks, without substituting anything, like Coq's lazy reduction (CClosure) and NbE
// checkers (smalltt). An argument is evaluated at most once, and the `below` tables of `brecOn` are shared for
// free. The continuation lives on an explicit stack on the heap, so recursion depth is bounded by memory, not by
// the native stack.
//
// It performs the same reductions as the kernel: δ (definitions), β, ι (recursors, including over Nat literals),
// projection, ζ (let) and the Nat operations on literals (the same extensions as the kernel). Each definition is
// compiled once to `C`, with constants resolved and every closed subterm turned into a shared thunk: a closed term
// always has the same value, so it is evaluated at most once per check.
//
// Soundness: the machine answers "equal" only when both sides reduce to the same literal, or to the same
// parameterless constructor with recursively equal arguments: congruence over valid reductions. It answers
// "different" only when they reduce to different literals, or to different constructors of a type that is not
// `Prop` (in `Prop`, proof irrelevance makes any two equal). In every other case it gives up (`Err`), and the
// regular kernel decides: types, λ as data, constructors with parameters, axioms, theorems, stuck terms.

use crate::kernel::*;
use crate::nat::Nat;
use std::cell::Cell;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::rc::Rc;

// Compiled code: a kernel term with the arguments split out and the closed subterms already shared.
enum C {
    Var(u32),
    Shared(Th),
    Lam(Rc<C>),
    Let(Rc<C>, Rc<C>),
    App(Rc<C>, Vec<Rc<C>>),
    Proj(u32, u32, Rc<C>), // structure, field, value
    Stuck, // Sort, Pi, FVar: not data
}

#[derive(Clone)]
enum Val {
    Lit(Nat),
    Ctor(u32, Rc<Vec<Level>>, Rc<Vec<Th>>), // constructor, its universes, all its arguments (parameters and fields)
    Clo(Rc<C>, Env),                       // body of a λ and its environment
    Pap(u32, Rc<Vec<Level>>, Rc<Vec<Th>>), // constructor, recursor or Nat operation awaiting arguments
}

enum Ts {
    Todo(Rc<C>, Env),
    Const(u32, Rc<Vec<Level>>), // the value of a constant, compiled on demand
    Busy,                       // being evaluated: reentering would be a cycle
    Done(Val),
}

type Th = Rc<Cell<Ts>>;

// An environment frame: the arguments of an application; the last one is variable 0.
struct Node {
    ths: Vec<Th>,
    next: Env,
}

type Env = Option<Rc<Node>>;

type R<T> = Result<T, ()>;

fn push(env: &Env, ths: Vec<Th>) -> Env {
    Some(Rc::new(Node { ths, next: env.clone() }))
}

fn lookup(env: &Env, i: u32) -> R<Th> {
    let mut cur = env;
    let mut k = i as usize;
    loop {
        match cur {
            Some(n) => {
                let len = n.ths.len();
                if k < len {
                    return Ok(n.ths[len - 1 - k].clone());
                }
                k -= len;
                cur = &n.next;
            }
            None => return Err(()),
        }
    }
}

fn thunk(t: Ts) -> Th {
    Rc::new(Cell::new(t))
}

type Env0 = crate::kernel::Env;

// Keys here are constant ids and addresses, looked up on every unfolding and ι step: a multiplicative hash, not the
// default SipHash.
#[derive(Default)]
struct IntHasher(u64);

impl Hasher for IntHasher {
    fn finish(&self) -> u64 {
        // addresses end in zero bits: fold the well-mixed high half into the low bits that pick the bucket
        let h = self.0.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        h ^ (h >> 32)
    }
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.0 = self.0.rotate_left(8) ^ (*b as u64);
        }
    }
    fn write_u32(&mut self, n: u32) {
        self.0 = n as u64;
    }
    fn write_usize(&mut self, n: usize) {
        self.0 = n as u64;
    }
}

type IntMap<K, V> = HashMap<K, V, BuildHasherDefault<IntHasher>>;

pub struct Machine<'a> {
    env: &'a Env0,
    consts: IntMap<u32, Vec<(Rc<Vec<Level>>, Th)>>, // per constant and universes: the thunk of the value
    closed: IntMap<usize, (E, Rc<C>)>, // per closed subterm (by address; the term is kept alive): its shared thunk
    rules: IntMap<u32, Vec<(u32, Rc<Vec<Level>>, Rc<C>)>>, // per recursor: (constructor, universes, compiled rule)
    no_levels: Rc<Vec<Level>>, // shared empty lists: `Bool.true` and partial applications are built very often
    no_args: Rc<Vec<Th>>,
    stack: Vec<Frame>,
}

// What to do with the value just computed.
enum Frame {
    Update(Th),                          // store it in the thunk (call-by-need)
    Args(Vec<Th>),                       // apply it to these arguments
    Proj(u32, u32),                      // project the field (structure, field)
    Succ,                                // Nat.succ of the literal
    Rec(u32, Rc<Vec<Level>>, Vec<Th>),   // ι of the recursor, with this value as major premise
    NatX(u32, Th),                       // first operand of a Nat operation; the second comes next
    NatY(u32, Nat),                      // second operand
}

enum St {
    Eval(Rc<C>, Env),
    Force(Th),
    Ret(Val),
}

impl<'a> Machine<'a> {
    fn compile(&mut self, e: &E) -> Rc<C> {
        Rc::new(match &e.k {
            K::BVar(i) => C::Var(*i),
            K::Lam(_, b) => C::Lam(self.compile(b)),
            K::Let(lx) => {
                let (_, v, b) = (&lx.0, &lx.1, &lx.2);
                C::Let(self.compile_arg(v), self.compile(b))
            }
            K::App(_, _) => {
                let mut args: Vec<Rc<C>> = Vec::new();
                let mut h = e;
                while let K::App(f, a) = &h.k {
                    args.push(self.compile_arg(a));
                    h = f;
                }
                args.reverse();
                C::App(self.compile_arg(h), args)
            }
            K::Proj(st, i, x) => C::Proj(*st, *i, self.compile(x)),
            K::Lit(n) => C::Shared(thunk(Ts::Done(Val::Lit(n.clone())))),
            K::Const(c, ls) => C::Shared(self.const_thunk(*c, ls)),
            _ => C::Stuck,
        })
    }

    // A closed subterm becomes a thunk shared by all evaluations of this code.
    fn compile_arg(&mut self, e: &E) -> Rc<C> {
        let shareable = e.lbr() == 0 && matches!(e.k, K::App(_, _) | K::Let(_) | K::Proj(_, _, _) | K::Lam(_, _));
        if !shareable {
            return self.compile(e);
        }
        let key = Rc::as_ptr(e) as usize;
        if let Some((_, c)) = self.closed.get(&key) {
            return c.clone();
        }
        let c = self.compile(e);
        let r = Rc::new(C::Shared(match &*c {
            C::Lam(b) => thunk(Ts::Done(Val::Clo(b.clone(), None))),
            _ => thunk(Ts::Todo(c, None)),
        }));
        self.closed.insert(key, (e.clone(), r.clone()));
        r
    }

    fn const_thunk(&mut self, c: u32, ls: &Rc<Vec<Level>>) -> Th {
        let list = match self.consts.get_mut(&c) {
            Some(list) => list,
            None => {
                self.consts.insert(c, Vec::new());
                match self.consts.get_mut(&c) {
                    Some(list) => list,
                    None => return thunk(Ts::Const(c, ls.clone())),
                }
            }
        };
        for (l, th) in list.iter() {
            if Rc::ptr_eq(l, ls) || **l == **ls {
                return th.clone();
            }
        }
        let th = thunk(Ts::Const(c, ls.clone()));
        list.push((ls.clone(), th.clone()));
        th
    }

    fn delay(&mut self, a: &Rc<C>, env: &Env) -> R<Th> {
        match &**a {
            C::Var(i) => lookup(env, *i),
            C::Shared(th) => Ok(th.clone()),
            _ => Ok(thunk(Ts::Todo(a.clone(), env.clone()))),
        }
    }

    // The machine loop: the continuation lives in `self.stack` (on the heap), so evaluation depth does not
    // depend on the native stack. Returns when the stack is back at the height where it started.
    fn run(&mut self, start: St) -> R<Val> {
        let base = self.stack.len();
        let mut st = start;
        loop {
            st = match st {
                St::Eval(t, env) => self.step(&t, &env)?,
                St::Force(th) => match th.replace(Ts::Busy) {
                    Ts::Done(v) => {
                        let _ = th.replace(Ts::Done(v.clone()));
                        St::Ret(v)
                    }
                    Ts::Todo(t, env) => {
                        self.stack.push(Frame::Update(th));
                        St::Eval(t, env)
                    }
                    Ts::Const(c, ls) => {
                        self.stack.push(Frame::Update(th));
                        self.constant(c, &ls)?
                    }
                    Ts::Busy => return Err(()), // reentering would be a cycle
                },
                St::Ret(v) => {
                    if self.stack.len() == base {
                        return Ok(v);
                    }
                    let fr = match self.stack.pop() {
                        Some(fr) => fr,
                        None => return Err(()),
                    };
                    match fr {
                        Frame::Update(th) => {
                            let _ = th.replace(Ts::Done(v.clone()));
                            St::Ret(v)
                        }
                        Frame::Args(args) => self.apply(v, args)?,
                        Frame::Proj(sid, i) => self.proj(sid, i, v)?,
                        Frame::Succ => match v {
                            Val::Lit(n) => St::Ret(Val::Lit(n.succ())),
                            _ => return Err(()),
                        },
                        Frame::Rec(c, ls, args) => self.iota(c, &ls, args, v)?,
                        Frame::NatX(op, y) => match v {
                            Val::Lit(x) => {
                                self.stack.push(Frame::NatY(op, x));
                                St::Force(y)
                            }
                            _ => return Err(()),
                        },
                        Frame::NatY(op, x) => match v {
                            Val::Lit(y) => St::Ret(self.nat(op, &x, &y)?),
                            _ => return Err(()),
                        },
                    }
                }
            };
        }
    }

    fn step(&mut self, t: &Rc<C>, env: &Env) -> R<St> {
        Ok(match &**t {
            C::Var(i) => St::Force(lookup(env, *i)?),
            C::Shared(th) => St::Force(th.clone()),
            C::Lam(b) => St::Ret(Val::Clo(b.clone(), env.clone())),
            C::Let(v, b) => {
                let th = self.delay(v, env)?;
                St::Eval(b.clone(), push(env, vec![th]))
            }
            C::App(h, args) => {
                let mut ths: Vec<Th> = Vec::with_capacity(args.len());
                for a in args.iter() {
                    ths.push(self.delay(a, env)?);
                }
                self.stack.push(Frame::Args(ths));
                St::Eval(h.clone(), env.clone())
            }
            C::Proj(sid, i, x) => {
                self.stack.push(Frame::Proj(*sid, *i));
                St::Eval(x.clone(), env.clone())
            }
            C::Stuck => return Err(()),
        })
    }

    fn proj(&mut self, sid: u32, i: u32, v: Val) -> R<St> {
        match v {
            Val::Ctor(c, _, args) => {
                let np = match &self.env.consts[c as usize].kind {
                    Kind::Ctor(ind, _, np, _) => {
                        if *ind != sid {
                            return Err(());
                        }
                        *np
                    }
                    _ => return Err(()),
                };
                match args.get(np + i as usize) {
                    Some(th) => Ok(St::Force(th.clone())),
                    None => Err(()),
                }
            }
            _ => Err(()),
        }
    }

    // Applies `f` to `args`: consecutive λs become a single environment frame, and a constructor, recursor or Nat
    // operation fires as soon as it has all its arguments. Whatever is left over is applied to the result.
    fn apply(&mut self, f: Val, mut args: Vec<Th>) -> R<St> {
        let n = args.len();
        match f {
            Val::Clo(b0, env0) => {
                let mut k = 1;
                let mut b = &b0;
                while k < n {
                    match &**b {
                        C::Lam(b2) => {
                            k += 1;
                            b = b2;
                        }
                        _ => break,
                    }
                }
                if k < n {
                    let rest = args.split_off(k);
                    self.stack.push(Frame::Args(rest));
                }
                Ok(St::Eval(b.clone(), push(&env0, args)))
            }
            Val::Pap(c, ls, pargs) => {
                let arity = self.arity(c);
                let mut full: Vec<Th> = if pargs.is_empty() {
                    args
                } else {
                    let mut v: Vec<Th> = Vec::with_capacity(pargs.len() + n);
                    v.extend(pargs.iter().cloned());
                    v.extend(args.into_iter());
                    v
                };
                if full.len() < arity {
                    return Ok(St::Ret(Val::Pap(c, ls, Rc::new(full))));
                }
                if full.len() > arity {
                    let rest = full.split_off(arity);
                    self.stack.push(Frame::Args(rest));
                }
                self.fire(c, &ls, full)
            }
            _ => Err(()),
        }
    }

    fn nat_op(&self, c: u32) -> Option<u32> {
        for (cc, o) in self.env.nat_ops.iter() {
            if *cc == c {
                return Some(*o);
            }
        }
        None
    }

    fn constant(&mut self, c: u32, ls: &Rc<Vec<Level>>) -> R<St> {
        let env = self.env;
        Ok(match &env.consts[c as usize].kind {
            Kind::Defn(v, _) => {
                if self.nat_op(c).is_some() {
                    return Ok(St::Ret(Val::Pap(c, ls.clone(), self.no_args.clone())));
                }
                let body = if ls.is_empty() || !v.lp() { v.clone() } else { inst_lparams(v, ls) };
                St::Eval(self.compile(&body), None)
            }
            Kind::Ctor(_, _, np, nf) => {
                if c == env.nat_zero {
                    St::Ret(Val::Lit(Nat::zero()))
                } else if np + nf == 0 {
                    St::Ret(Val::Ctor(c, ls.clone(), self.no_args.clone()))
                } else {
                    St::Ret(Val::Pap(c, ls.clone(), self.no_args.clone()))
                }
            }
            Kind::Rec(_) => St::Ret(Val::Pap(c, ls.clone(), self.no_args.clone())),
            _ => return Err(()), // axioms, theorems and types: the regular kernel handles them
        })
    }

    fn arity(&self, c: u32) -> usize {
        match &self.env.consts[c as usize].kind {
            Kind::Ctor(_, _, np, nf) => np + nf,
            Kind::Rec(rv) => rv.major_idx() + 1,
            _ => 2, // binary Nat operations
        }
    }

    fn fire(&mut self, c: u32, ls: &Rc<Vec<Level>>, args: Vec<Th>) -> R<St> {
        let env = self.env;
        match &env.consts[c as usize].kind {
            Kind::Ctor(_, _, _, _) => {
                if c == env.nat_succ {
                    self.stack.push(Frame::Succ);
                    return Ok(St::Force(args[0].clone()));
                }
                Ok(St::Ret(Val::Ctor(c, ls.clone(), Rc::new(args))))
            }
            Kind::Rec(rv) => {
                let major = args[rv.major_idx()].clone();
                self.stack.push(Frame::Rec(c, ls.clone(), args));
                Ok(St::Force(major))
            }
            _ => match self.nat_op(c) {
                Some(op) => {
                    self.stack.push(Frame::NatX(op, args[1].clone()));
                    Ok(St::Force(args[0].clone()))
                }
                None => Err(()),
            },
        }
    }

    // The kernel's Nat extensions (`Tc::reduce_nat`); results too large for it make the machine give up. Not inlined:
    // inside `run` its fourteen cases cost the whole machine loop a few percent.
    #[inline(never)]
    fn nat(&self, op: u32, x: &Nat, y: &Nat) -> R<Val> {
        let env = self.env;
        let b = |t: bool| Val::Ctor(if t { env.bool_true } else { env.bool_false }, self.no_levels.clone(), self.no_args.clone());
        const MAX: usize = 128 * 1024 * 1024;
        let r = match op {
            0 => x.add(y),
            1 => x.sub(y),
            2 => x.mul(y),
            3 => x.div(y),
            4 => x.rem(y),
            5 => return Ok(b(x.eq(y))),
            6 => return Ok(b(x.le(y))),
            7 => {
                let k = match y.small() {
                    Some(k) if k <= u32::MAX as u64 => k,
                    _ => return Err(()),
                };
                if k != 0 && x.size_bytes() > MAX / (k as usize) {
                    return Err(());
                }
                x.pow(k)
            }
            8 => x.gcd(y),
            9 => x.land(y),
            10 => x.lor(y),
            11 => x.xor(y),
            12 => {
                let k = match y.small() {
                    Some(k) if k <= u32::MAX as u64 => k,
                    _ => return Err(()),
                };
                if !x.is_zero() && x.size_bytes() + (k as usize) / 8 + 1 > MAX {
                    return Err(());
                }
                x.shl(k)
            }
            13 => x.shr(y),
            _ => return Err(()),
        };
        if r.size_bytes() > MAX {
            return Err(());
        }
        Ok(Val::Lit(r))
    }

    // ι: the recursor `c` with the major premise already evaluated to `major`.
    fn iota(&mut self, c: u32, ls: &Rc<Vec<Level>>, args: Vec<Th>, major: Val) -> R<St> {
        let env = self.env;
        let (ind, npre, rules) = match &env.consts[c as usize].kind {
            Kind::Rec(rv) => (rv.ind, rv.nparams + rv.nmotives + rv.nminors, &rv.rules),
            _ => return Err(()),
        };
        // the rule's arguments: parameters, motives, minor premises and the constructor fields
        let mut all: Vec<Th> = Vec::with_capacity(npre + 2);
        all.extend(args[..npre].iter().cloned());
        // the constructor of the major premise, and its index
        let (ctor, cidx): (u32, usize) = match major {
            Val::Lit(n) => {
                if ind != env.nat {
                    return Err(());
                }
                if n.is_zero() {
                    (env.nat_zero, 0)
                } else {
                    all.push(thunk(Ts::Done(Val::Lit(n.pred()))));
                    (env.nat_succ, 1)
                }
            }
            Val::Ctor(cc, _, cargs) => match &env.consts[cc as usize].kind {
                Kind::Ctor(ci, idx, cnp, _) => {
                    if *ci != ind || cargs.len() < *cnp {
                        return Err(());
                    }
                    all.extend(cargs[*cnp..].iter().cloned());
                    (cc, *idx)
                }
                _ => return Err(()),
            },
            _ => return Err(()),
        };
        let rule = match rules.get(cidx) {
            Some(r) => r,
            None => return Err(()),
        };
        if rule.ctor != ctor || all.len() != npre + rule.nfields {
            return Err(());
        }
        let mut found: Option<Rc<C>> = None;
        if let Some(v) = self.rules.get(&c) {
            for (ci, l, code) in v.iter() {
                if *ci == cidx as u32 && (Rc::ptr_eq(l, ls) || **l == **ls) {
                    found = Some(code.clone());
                    break;
                }
            }
        }
        let code = match found {
            Some(code) => code,
            None => {
                let rhs = if ls.is_empty() || !rule.rhs.lp() { rule.rhs.clone() } else { inst_lparams(&rule.rhs, ls) };
                let code = self.compile(&rhs);
                self.rules.entry(c).or_default().push((cidx as u32, ls.clone(), code.clone()));
                code
            }
        };
        self.stack.push(Frame::Args(all));
        Ok(St::Eval(code, None))
    }

    // Are the two values the same first-order data? `true` only when certain; otherwise `Err` or `false`.
    fn same(&mut self, a: Val, b: Val) -> R<bool> {
        let mut work: Vec<(Th, Th)> = Vec::new();
        let mut x = a;
        let mut y = b;
        loop {
            match (x, y) {
                (Val::Lit(p), Val::Lit(q)) => {
                    if !p.eq(&q) {
                        return Ok(false);
                    }
                }
                (Val::Ctor(c, lx, xs), Val::Ctor(d, ly, ys)) => {
                    if c != d || xs.len() != ys.len() || lx.len() != ly.len() {
                        return Ok(false);
                    }
                    let mut i = 0;
                    while i < lx.len() {
                        if !level_eq(&lx[i], &ly[i]) {
                            return Err(()); // the regular kernel compares the universes and the types
                        }
                        i += 1;
                    }
                    // Parameters are types and the like, which the machine does not evaluate: they must be the very
                    // same closed term (constants and closed subterms are shared, see `const_thunk` and
                    // `compile_arg`). Otherwise the regular kernel compares.
                    let np = match &self.env.consts[c as usize].kind {
                        Kind::Ctor(_, _, np, _) => *np,
                        _ => return Err(()),
                    };
                    let mut i = 0;
                    while i < np && i < xs.len() {
                        if !Rc::ptr_eq(&xs[i], &ys[i]) {
                            return Err(());
                        }
                        i += 1;
                    }
                    while i < xs.len() {
                        work.push((xs[i].clone(), ys[i].clone()));
                        i += 1;
                    }
                }
                _ => return Err(()),
            }
            match work.pop() {
                Some((p, q)) => {
                    x = self.run(St::Force(p))?;
                    y = self.run(St::Force(q))?;
                }
                None => return Ok(true),
            }
        }
    }
}

impl<'a> Machine<'a> {
    // Does the inductive live in `Type`, never in `Prop`? Only then do different constructors prove two terms
    // different: in `Prop`, proof irrelevance makes any two equal.
    fn in_type(&self, ind: u32) -> bool {
        let mut t = &self.env.consts[ind as usize].ty;
        while let K::Pi(_, b) = &t.k {
            t = b;
        }
        match &t.k {
            K::Sort(l) => level_never_zero(l),
            _ => false,
        }
    }

    fn ind_of(&self, c: u32) -> Option<u32> {
        match &self.env.consts[c as usize].kind {
            Kind::Ctor(ind, _, _, _) => Some(*ind),
            _ => None,
        }
    }
}

// `a` and `b` are closed (no free variables, loose bound variables or open universes).
// `Some(true)`: both reduce to the same data. `Some(false)`: they reduce to different literals, or to different
// constructors of a type that is not `Prop`, and the kernel would reach the same answer. `None`: unknown; the
// regular kernel decides.
impl<'a> Machine<'a> {
    pub fn new(env: &'a Env0) -> Machine<'a> {
        Machine {
            env,
            consts: IntMap::default(),
            closed: IntMap::default(),
            rules: IntMap::default(),
            no_levels: Rc::new(Vec::new()),
            no_args: Rc::new(Vec::new()),
            stack: Vec::new(),
        }
    }

    // Kept for the whole check of a declaration: compiled constants and evaluated closed thunks are reused. After a
    // failure, thunks left `Busy` stay so (their evaluation is deterministic and would fail again).
    pub fn closed_def_eq(&mut self, a: &E, b: &E) -> Option<bool> {
        let r = self.closed_def_eq_core(a, b);
        self.stack.clear();
        r
    }

    fn closed_def_eq_core(&mut self, a: &E, b: &E) -> Option<bool> {
        let m = self;
        let ca = m.compile(a);
        let cb = m.compile(b);
        let x = match m.run(St::Eval(ca, None)) {
            Ok(v) => v,
            Err(_) => return None,
        };
        let y = match m.run(St::Eval(cb, None)) {
            Ok(v) => v,
            Err(_) => return None,
        };
        match (&x, &y) {
            (Val::Lit(p), Val::Lit(q)) => return Some(p.eq(q)),
            (Val::Ctor(c, _, _), Val::Ctor(d, _, _)) => {
                if c != d {
                    let (ic, id) = (m.ind_of(*c), m.ind_of(*d));
                    if let (Some(ic), Some(id)) = (ic, id) {
                        if ic == id && m.in_type(ic) {
                            return Some(false);
                        }
                    }
                    return None;
                }
            }
            _ => {}
        }
        match m.same(x, y) {
            Ok(true) => Some(true),
            _ => None,
        }
    }
}
