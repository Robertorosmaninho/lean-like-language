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
    App(Rc<C>, Vec<Rc<C>>, bool), // head, arguments, whether to memoize (the head is a definition)
    Proj(u32, u32, Rc<C>),        // structure, field, value
    Stuck,                        // Sort, Pi, FVar: not data
}

#[derive(Clone)]
enum Val {
    Lit(Nat),
    Ctor(u32, Rc<Vec<Level>>, Rc<Vec<Th>>), // constructor, its universes, all its arguments (parameters and fields)
    Clo(Rc<C>, Env),                        // body of a λ and its environment
    Pap(u32, Rc<Vec<Level>>, Rc<Vec<Th>>),  // constructor, recursor or Nat operation awaiting arguments
    Data(E),                                // string or byte array literal (Lean 4.38): taken apart only on demand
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

// A function and an argument of a memoized application (`Machine::memo`). Terms are closed and evaluation is pure, so
// an application of the same function to the same values has the same value: the kernel gets this sharing from its
// whnf cache, which finds `List.getD l 5 0` by structure after each substitution builds it anew. Here an argument
// counts when it is a shared closed term (the same thunk) or an already computed value: a literal compares by value,
// anything else by identity (the same constructor and the same field thunks, the same closure). An argument not yet
// evaluated is not compared, and the application is not memoized. The parts keep what they point to alive.
enum Part {
    Th(Th),
    Val(Val),
}

impl Part {
    fn hash(&self) -> u64 {
        match self {
            Part::Th(t) => Rc::as_ptr(t) as usize as u64,
            Part::Val(Val::Lit(n)) => n.hash64(),
            Part::Val(Val::Data(e)) => Rc::as_ptr(e) as usize as u64,
            Part::Val(Val::Ctor(c, _, xs)) | Part::Val(Val::Pap(c, _, xs)) => {
                (*c as u64) ^ (Rc::as_ptr(xs) as usize as u64)
            }
            Part::Val(Val::Clo(b, _)) => Rc::as_ptr(b) as usize as u64,
        }
    }

    fn same(&self, o: &Part) -> bool {
        let levels = |a: &Rc<Vec<Level>>, b: &Rc<Vec<Level>>| Rc::ptr_eq(a, b) || **a == **b;
        let env = |a: &Env, b: &Env| match (a, b) {
            (None, None) => true,
            (Some(x), Some(y)) => Rc::ptr_eq(x, y),
            _ => false,
        };
        match (self, o) {
            (Part::Th(a), Part::Th(b)) => Rc::ptr_eq(a, b),
            (Part::Val(a), Part::Val(b)) => match (a, b) {
                (Val::Lit(x), Val::Lit(y)) => x.eq(y),
                (Val::Data(x), Val::Data(y)) => Rc::ptr_eq(x, y),
                (Val::Ctor(c, l, xs), Val::Ctor(d, m, ys)) | (Val::Pap(c, l, xs), Val::Pap(d, m, ys)) => {
                    c == d && Rc::ptr_eq(xs, ys) && levels(l, m)
                }
                (Val::Clo(b, e), Val::Clo(c, f)) => Rc::ptr_eq(b, c) && env(e, f),
                _ => false,
            },
            _ => false,
        }
    }
}

fn memo_hash(key: &[Part]) -> u64 {
    key.iter().fold(0u64, |h, p| (h.rotate_left(26) ^ p.hash()).wrapping_mul(0x9E37_79B9_7F4A_7C15))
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
    fields: IntMap<usize, (E, Th)>,    // per string or byte array literal (by address; kept alive): its first field
    memo: IntMap<u64, Vec<(Vec<Part>, Th)>>, // applications of definitions to known values (by hash): their thunk
    no_levels: Rc<Vec<Level>>,         // shared empty lists: `Bool.true` and partial applications are built very often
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
    Bytes(u32, Rc<Vec<Level>>, Vec<Th>), // a byte array operation, with its byte array evaluated to this value
    ByteAt(Rc<Vec<u8>>),                 // `ByteArray.getAsNat!` of these bytes, at the index evaluated to this value
}

enum St {
    Eval(Rc<C>, Env),
    Force(Th),
    Ret(Val),
}

impl Machine<'_> {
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
                let memo = match &h.k {
                    K::Const(c, _) => {
                        matches!(self.env.consts[*c as usize].kind, Kind::Defn(_, _)) && self.nat_op(*c).is_none()
                    }
                    _ => false,
                };
                C::App(self.compile_arg(h), args, memo)
            }
            K::Proj(st, i, x) => C::Proj(*st, *i, self.compile(x)),
            K::Lit(n) => C::Shared(thunk(Ts::Done(Val::Lit(n.clone())))),
            K::Str(s) if !self.env.renovated => match self.env.str_lit_to_ctor(s.as_str()) {
                Some(x) => return self.compile(&x), // Lean 4.37: `String.mk [Char.ofNat c, ...]`
                None => C::Stuck,
            },
            K::Str(_) | K::Bytes(_) => C::Shared(thunk(Ts::Done(Val::Data(e.clone())))),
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
                // a thunk nothing else refers to is never read again: taken apart, with no update (a chain of thunks
                // each forcing the next, as Church encodings make, then keeps no frame per link)
                St::Force(th) if Rc::strong_count(&th) == 1 => match Rc::try_unwrap(th) {
                    Ok(cell) => match cell.into_inner() {
                        Ts::Done(v) => St::Ret(v),
                        Ts::Todo(t, env) => St::Eval(t, env),
                        Ts::Const(c, ls) => self.constant(c, &ls)?,
                        Ts::Busy => return Err(()),
                    },
                    Err(_) => return Err(()),
                },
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
                        Frame::Bytes(c, ls, args) => self.bytes_op(c, &ls, args, v)?,
                        Frame::ByteAt(b) => match v {
                            Val::Lit(i) => {
                                let x = match i.small() {
                                    Some(k) if (k as usize as u64) == k && (k as usize) < b.len() => {
                                        b[k as usize] as u64
                                    }
                                    _ => 0,
                                };
                                St::Ret(Val::Lit(Nat::Small(x)))
                            }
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
            C::App(h, args, memo) => {
                let mut ths: Vec<Th> = Vec::with_capacity(args.len());
                for a in args.iter() {
                    ths.push(self.delay(a, env)?);
                }
                if *memo {
                    if let C::Shared(f) = &**h {
                        if let Some(key) = self.memo_key(f, args, &ths) {
                            let hash = memo_hash(&key);
                            if let Some(th) = self.memo_find(hash, &key) {
                                return Ok(St::Force(th));
                            }
                            // evaluated below, as a thunk would be: a cycle finds it `Busy`
                            let th = thunk(Ts::Busy);
                            self.memo.entry(hash).or_default().push((key, th.clone()));
                            self.stack.push(Frame::Update(th));
                        }
                    }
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
            Val::Data(e) => {
                // as the kernel: only the first field of a literal of that very type (a string's second, a proof, does
                // not reduce)
                let ok = match &e.k {
                    K::Str(_) => sid == self.env.string,
                    _ => sid == self.env.byte_array,
                };
                if !ok || i != 0 {
                    return Err(());
                }
                Ok(St::Force(self.first_field(&e)?))
            }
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
                    v.extend(args);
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

    // The key of the application of `f` to `args` (the code, and the thunks it delayed), or None if an argument is not
    // known yet.
    fn memo_key(&self, f: &Th, args: &[Rc<C>], ths: &[Th]) -> Option<Vec<Part>> {
        let mut key = Vec::with_capacity(args.len() + 1);
        key.push(Part::Th(f.clone()));
        for (a, th) in args.iter().zip(ths.iter()) {
            key.push(match &**a {
                C::Shared(_) => Part::Th(th.clone()),
                C::Var(_) => {
                    let t = th.replace(Ts::Busy);
                    let p = match &t {
                        Ts::Done(v) => Some(Part::Val(v.clone())),
                        _ => None,
                    };
                    th.set(t);
                    p?
                }
                _ => return None,
            });
        }
        Some(key)
    }

    fn memo_find(&self, hash: u64, key: &[Part]) -> Option<Th> {
        for (k, th) in self.memo.get(&hash)?.iter() {
            if k.len() == key.len() && k.iter().zip(key.iter()).all(|(x, y)| x.same(y)) {
                return Some(th.clone());
            }
        }
        None
    }

    // The first field of a string or byte array literal: its bytes, or its data (`Array.mk UInt8 [UInt8.ofNat b, ...]`).
    fn first_field(&mut self, e: &E) -> R<Th> {
        let key = Rc::as_ptr(e) as usize;
        if let Some((_, th)) = self.fields.get(&key) {
            return Ok(th.clone());
        }
        let th = match &e.k {
            K::Str(s) => thunk(Ts::Done(Val::Data(mk_bytes(Rc::new(s.as_bytes().to_vec()))))),
            K::Bytes(b) => match self.env.bytes_data(b) {
                Some(x) => thunk(Ts::Todo(self.compile(&x), None)),
                None => return Err(()),
            },
            _ => return Err(()),
        };
        self.fields.insert(key, (e.clone(), th.clone()));
        Ok(th)
    }

    // `ByteArray.size b` or `ByteArray.getAsNat! b i` with `b` evaluated to `v`: computed on a literal, as the kernel
    // does, and otherwise by the definition.
    fn bytes_op(&mut self, c: u32, ls: &Rc<Vec<Level>>, args: Vec<Th>, v: Val) -> R<St> {
        if let Val::Data(e) = &v {
            if let K::Bytes(b) = &e.k {
                if self.nat_op(c) == Some(OP_BYTES_SIZE) {
                    return Ok(St::Ret(Val::Lit(Nat::Small(b.len() as u64))));
                }
                self.stack.push(Frame::ByteAt(b.clone()));
                return Ok(St::Force(args[1].clone()));
            }
        }
        let body = match &self.env.consts[c as usize].kind {
            Kind::Defn(v, _) => {
                if ls.is_empty() || !v.lp() {
                    v.clone()
                } else {
                    inst_lparams(v, &self.env.consts[c as usize].ps, ls)
                }
            }
            _ => return Err(()),
        };
        let code = self.compile(&body);
        self.stack.push(Frame::Args(args));
        Ok(St::Eval(code, None))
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
                let body =
                    if ls.is_empty() || !v.lp() { v.clone() } else { inst_lparams(v, &env.consts[c as usize].ps, ls) };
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
            _ => match self.nat_op(c) {
                Some(OP_BYTES_SIZE) => 1,
                _ => 2, // binary Nat operations and `ByteArray.getAsNat!`
            },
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
                Some(op) if op >= OP_BYTES_SIZE => {
                    let b = args[0].clone();
                    self.stack.push(Frame::Bytes(c, ls.clone(), args));
                    Ok(St::Force(b))
                }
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
        let b = |t: bool| {
            Val::Ctor(if t { env.bool_true } else { env.bool_false }, self.no_levels.clone(), self.no_args.clone())
        };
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
            Val::Data(e) => {
                // `String` and `ByteArray` have eta: the recursor sees `mk (proj 0 lit) ...`, as in the kernel
                let ok = match &e.k {
                    K::Str(_) => ind == env.string,
                    _ => ind == env.byte_array,
                };
                let iv = match &env.consts[ind as usize].kind {
                    Kind::Ind(iv) if ok && iv.flags.eta && iv.flags.large_elim => iv,
                    _ => return Err(()),
                };
                let ctor = iv.ctors[0];
                let nf = match &env.consts[ctor as usize].kind {
                    Kind::Ctor(_, _, _, nf) => *nf,
                    _ => return Err(()),
                };
                all.push(self.first_field(&e)?);
                while all.len() < npre + nf {
                    all.push(thunk(Ts::Todo(Rc::new(C::Stuck), None))); // a string's proof: never reduces
                }
                (ctor, 0)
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
                let rhs =
                    if ls.is_empty() || !rule.rhs.lp() { rule.rhs.clone() } else { inst_lparams(&rule.rhs, &[], ls) };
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
                (Val::Data(p), Val::Data(q)) => {
                    // the kernel compares literals of one kind by value; mixed ones, it unfolds
                    match (&p.k, &q.k) {
                        (K::Str(x), K::Str(y)) if x != y => return Ok(false),
                        (K::Bytes(x), K::Bytes(y)) if x != y => return Ok(false),
                        (K::Str(_), K::Str(_)) | (K::Bytes(_), K::Bytes(_)) => {}
                        _ => return Err(()),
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
                    // A field that is the very same thunk on both sides is the same closed term: equal by
                    // reflexivity, as the kernel finds without reducing it (which could cost far more, as normalizing
                    // `count n` when its `add` recurses on its first argument)
                    while i < xs.len() {
                        if !Rc::ptr_eq(&xs[i], &ys[i]) {
                            work.push((xs[i].clone(), ys[i].clone()));
                        }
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

impl Machine<'_> {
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
            fields: IntMap::default(),
            memo: IntMap::default(),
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
