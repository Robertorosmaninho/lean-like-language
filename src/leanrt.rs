// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// `lll run MODULE [ARGS...]`: runs a compiled Lean program, as `lean --run` does, from the IR in its `.olean` files
// and in those of everything it imports (`oleanir.rs`), without any Lean binary. docs/RUNTIME.md describes it.
//
// Values are Lean's: a word that is a boxed scalar (bit 0 set: `n << 1 | 1`) or a reference to an object, here an
// index into the heap (`i << 1`); unboxed scalars (`UInt8`...`UInt64`, `USize`, `Float` as its bits) are words too, and
// the IR's types say which is which. Objects carry a reference count, and the interpreter follows the IR's own `inc`
// and `dec` instructions, so counts are exactly Lean's: an object is freed when its count reaches zero, and one held
// once may be updated in place (`reset`/`reuse`, `Array.push` and the like). The heap is a vector with a free list, so
// a wrong count can at worst give a wrong value, never touch freed memory.
//
// Functions are loaded on first call. A nullary function is a constant: computed once, then kept (with a reference)
// as Lean keeps the closed terms it computes at initialization. Calls in tail position reuse the frame.

use crate::leanprim;
use crate::nat::Nat;
use crate::olean::ir::{Arg, Body, CtorInfo, Decl, End, Expr, Kind, Program, Stmt, Ty, Var};
use std::collections::HashMap;
use std::io::Write;
use std::rc::Rc;

pub type R<T> = Result<T, String>;

pub enum Obj {
    Free,
    // constructor tag, number of object fields, then the words: object fields, `USize` fields, scalar bytes
    Ctor(u8, u16, Vec<u64>),
    Closure(u32, u32, Vec<u64>), // function, arity, the arguments it has
    Array(Vec<u64>),
    Bytes(Vec<u8>),
    Str(String),
    Nat(Nat),                // a natural number past the boxed ones (2^63 and above)
    Int(bool, Nat),          // an integer past the boxed ones: negative?, magnitude
    Thunk(Option<u64>, u64), // its value once computed, the closure that computes it
    Ref(u64),
    Task(u64), // tasks run when spawned; this is the value
    Handle(Handle),
}

pub enum Handle {
    Stdin,
    Stdout,
    Stderr,
    File(std::fs::File),
    Reader(std::io::BufReader<std::fs::File>),
}

struct Cell {
    rc: u32,
    o: Obj,
}

// Field vectors of freed constructors are kept, by length, for the next ones: most objects are small and
// short-lived, and this spares the allocator.
const POOLED: usize = 8;

pub struct Heap {
    cells: Vec<Cell>,
    free: Vec<u32>,
    todo: Vec<u64>,
    pool: [Vec<Vec<u64>>; POOLED + 1],
}

pub const UNIT: u64 = 1; // `box(0)`: `Unit.unit`, `false`, the erased value

pub fn boxed(n: u64) -> u64 {
    (n << 1) | 1
}

pub fn is_scalar(v: u64) -> bool {
    v & 1 == 1
}

impl Heap {
    fn new() -> Heap {
        // cell 0 is never used, so that an uninitialized word is not a valid reference
        Heap { cells: vec![Cell { rc: 0, o: Obj::Free }], free: Vec::new(), todo: Vec::new(), pool: Default::default() }
    }

    pub fn alloc(&mut self, o: Obj) -> u64 {
        match self.free.pop() {
            Some(i) => {
                self.cells[i as usize] = Cell { rc: 1, o };
                (i as u64) << 1
            }
            None => {
                self.cells.push(Cell { rc: 1, o });
                ((self.cells.len() - 1) as u64) << 1
            }
        }
    }

    // `n` zero words for a constructor
    pub fn words(&mut self, n: usize) -> Vec<u64> {
        if n <= POOLED {
            if let Some(mut w) = self.pool[n].pop() {
                w.iter_mut().for_each(|x| *x = 0);
                return w;
            }
        }
        vec![0; n]
    }

    pub fn get(&self, v: u64) -> &Obj {
        &self.cells[(v >> 1) as usize].o
    }

    pub fn get_mut(&mut self, v: u64) -> &mut Obj {
        &mut self.cells[(v >> 1) as usize].o
    }

    pub fn inc(&mut self, v: u64) {
        if !is_scalar(v) {
            self.cells[(v >> 1) as usize].rc += 1;
        }
    }

    pub fn inc_n(&mut self, v: u64, n: u32) {
        if !is_scalar(v) {
            self.cells[(v >> 1) as usize].rc += n;
        }
    }

    pub fn exclusive(&self, v: u64) -> bool {
        !is_scalar(v) && self.cells[(v >> 1) as usize].rc == 1
    }

    pub fn dec(&mut self, v: u64) {
        if is_scalar(v) {
            return;
        }
        let c = &mut self.cells[(v >> 1) as usize];
        if c.rc > 1 {
            c.rc -= 1;
            return;
        }
        // freed with a work list, not recursively: a long list is freed in constant stack
        self.todo.push(v);
        while let Some(v) = self.todo.pop() {
            let i = (v >> 1) as usize;
            let o = std::mem::replace(&mut self.cells[i].o, Obj::Free);
            self.cells[i].rc = 0;
            self.free.push(i as u32);
            match &o {
                Obj::Ctor(_, n, w) => {
                    self.release(&w[..(*n as usize).min(w.len())]);
                    if let Obj::Ctor(_, _, w) = o {
                        if w.len() <= POOLED && self.pool[w.len()].len() < 1 << 16 {
                            self.pool[w.len()].push(w);
                        }
                    }
                    continue;
                }
                Obj::Closure(_, _, a) | Obj::Array(a) => self.release(a),
                Obj::Thunk(x, f) => {
                    self.release(&[*f]);
                    if let Some(x) = x {
                        self.release(&[*x]);
                    }
                }
                Obj::Ref(x) | Obj::Task(x) => self.release(&[*x]),
                _ => {}
            }
        }
    }

    fn release(&mut self, vs: &[u64]) {
        for &v in vs {
            if !is_scalar(v) && v != 0 {
                let c = &mut self.cells[(v >> 1) as usize];
                if c.rc > 1 {
                    c.rc -= 1;
                } else {
                    self.todo.push(v);
                }
            }
        }
    }

    // `del`: frees the object alone, its fields having been taken over (the IR may pass `◾`: no object)
    fn del(&mut self, v: u64) {
        if is_scalar(v) {
            return;
        }
        let i = (v >> 1) as usize;
        self.cells[i] = Cell { rc: 0, o: Obj::Free };
        self.free.push(i as u32);
    }
}

// A function of the program: its name, its IR once loaded, its value if it is a constant.
struct Fun {
    name: String,
    decl: Option<Rc<Decl>>,
    prim: Option<leanprim::Prim>,
    value: Option<u64>,
}

pub struct Rt {
    pub h: Heap,
    prog: Program,
    funs: Vec<Fun>,
    ids: HashMap<String, u32>,
    stack: Vec<u64>,
    pub out: std::io::BufWriter<std::io::Stdout>,
    pub stdout: Option<u64>, // the current streams (`IO.getStdout`...), once asked for
    pub stderr: Option<u64>,
    pub stdin: Option<u64>,
    pub args: Vec<String>,
    depth: u32,
    pub started: std::time::Instant,
    pub div_cache: Option<(Rc<Vec<u64>>, u64, Nat, u64)>, // see `leanprim::small_div`
}

// How a body ends: its value, or a tail call (arguments in a buffer, or a vector past 16 of them).
enum Next {
    Ret(u64),
    Tail(u32, [u64; 16], usize),
    BigTail(u32, Vec<u64>),
}

// Past this many nested calls, a program is stopped (as a stack overflow stops Lean's).
const MAX_DEPTH: u32 = 1_250_000;

fn bit(w: &[u64], byte: usize, len: usize) -> R<u64> {
    let (i, s) = (byte / 8, (byte % 8) * 8);
    let v = w.get(i).ok_or("a scalar field past the end of its object")? >> s;
    Ok(if len == 8 { v } else { v & ((1u64 << (len * 8)) - 1) })
}

// A cell reused in place may get a constructor with more scalar words than it had (Lean reuses by allocation size).
fn set_bits(w: &mut Vec<u64>, byte: usize, len: usize, x: u64) -> R<()> {
    let (i, s) = (byte / 8, (byte % 8) * 8);
    grow(w, i)?;
    let w = &mut w[i];
    if len == 8 {
        *w = x;
    } else {
        let mask = ((1u64 << (len * 8)) - 1) << s;
        *w = (*w & !mask) | ((x << s) & mask);
    }
    Ok(())
}

fn grow(w: &mut Vec<u64>, i: usize) -> R<()> {
    if i >= w.len() {
        if i > 1 << 16 {
            return Err("a field past the end of its object".to_string());
        }
        w.resize(i + 1, 0);
    }
    Ok(())
}

fn width(t: Ty) -> usize {
    match t {
        Ty::U8 => 1,
        Ty::U16 => 2,
        Ty::U32 | Ty::Float32 => 4,
        _ => 8,
    }
}

impl Rt {
    pub fn new(prog: Program, args: Vec<String>) -> Rt {
        Rt {
            h: Heap::new(),
            prog,
            funs: Vec::new(),
            ids: HashMap::new(),
            stack: Vec::new(),
            out: std::io::BufWriter::with_capacity(1 << 16, std::io::stdout()),
            stdout: None,
            stderr: None,
            stdin: None,
            args,
            depth: 0,
            started: std::time::Instant::now(),
            div_cache: None,
        }
    }

    pub fn fun_id(&mut self, n: &str) -> u32 {
        intern(&mut self.funs, &mut self.ids, n)
    }

    fn decl(&mut self, f: u32) -> R<Rc<Decl>> {
        if let Some(d) = &self.funs[f as usize].decl {
            return Ok(d.clone());
        }
        let name = self.funs[f as usize].name.clone();
        let (funs, ids) = (&mut self.funs, &mut self.ids);
        let d = match self.prog.decl(&name, &mut |n| intern(funs, ids, n))? {
            Some(d) => d,
            None => return Err(format!("no IR for `{}`", name)),
        };
        if let Kind::Extern = d.kind {
            match leanprim::lookup(&name) {
                Some(p) => self.funs[f as usize].prim = Some(p),
                None => return Err(format!("the primitive `{}` is not implemented", name)),
            }
        }
        let d = Rc::new(d);
        self.funs[f as usize].decl = Some(d.clone());
        Ok(d)
    }

    pub fn arity(&mut self, f: u32) -> R<u32> {
        Ok(self.decl(f)?.params.len() as u32)
    }

    // Calls `f` with `args` (owned or borrowed as its parameters say).
    pub fn call(&mut self, f: u32, args: &[u64]) -> R<u64> {
        let d = self.decl(f)?;
        if args.len() != d.params.len() {
            return Err(format!("`{}` called with {} arguments", self.funs[f as usize].name, args.len()));
        }
        if args.is_empty() {
            return self.constant(f, &d);
        }
        match &d.kind {
            Kind::Extern => self.prim(f, &d, args),
            Kind::Fun(_, _, n) => {
                let base = self.stack.len();
                self.stack.resize(base + *n as usize, 0);
                for (p, a) in d.params.iter().zip(args) {
                    self.stack[base + p.x as usize] = *a;
                }
                let r = self.run(f, d, base);
                self.stack.truncate(base);
                r
            }
        }
    }

    // Calls `f` with the arguments `ys` of the frame at `base`, written straight into the callee's frame.
    fn call_args(&mut self, f: u32, ys: &[Arg], base: usize) -> R<u64> {
        let d = self.decl(f)?;
        match &d.kind {
            Kind::Fun(_, _, n) if !ys.is_empty() && ys.len() == d.params.len() => {
                let nb = self.stack.len();
                self.stack.resize(nb + *n as usize, 0);
                for (p, y) in d.params.iter().zip(ys) {
                    self.stack[nb + p.x as usize] = self.arg(y, base);
                }
                let r = self.run(f, d, nb);
                self.stack.truncate(nb);
                r
            }
            _ => self.with_args(ys, base, |rt, a| rt.call(f, a)),
        }
    }

    // `k` with the values of `ys`, without allocating for a few.
    fn with_args<T>(&mut self, ys: &[Arg], base: usize, k: impl FnOnce(&mut Rt, &[u64]) -> T) -> T {
        if ys.len() <= 16 {
            let mut buf = [0u64; 16];
            for (b, y) in buf.iter_mut().zip(ys) {
                *b = self.arg(y, base);
            }
            k(self, &buf[..ys.len()])
        } else {
            let a = self.args(ys, base);
            k(self, &a)
        }
    }

    // An error with the functions it went through (the innermost few).
    fn trace(&self, mut e: String, f: u32) -> String {
        if e.matches("\n  in ").count() < 12 {
            e.push_str("\n  in ");
            e.push_str(&self.funs[f as usize].name);
        }
        e
    }

    fn prim(&mut self, f: u32, d: &Decl, args: &[u64]) -> R<u64> {
        let p = self.funs[f as usize].prim.ok_or("no primitive")?;
        let r = (p.f)(self, args, p.aux)?;
        if !p.owns {
            for (q, a) in d.params.iter().zip(args) {
                if !q.borrow && q.ty.is_obj() {
                    self.h.dec(*a);
                }
            }
        }
        Ok(r)
    }

    fn constant(&mut self, f: u32, d: &Rc<Decl>) -> R<u64> {
        if let Some(v) = self.funs[f as usize].value {
            return Ok(v);
        }
        let name = self.funs[f as usize].name.clone();
        let v = if let Some(init) = self.prog.inits.get(&name).cloned() {
            // `initialize x : T ← act`: x is what the action returns
            let g = self.fun_id(&init);
            let r = self.call(g, &[UNIT])?;
            self.io_value(r)?
        } else {
            match &d.kind {
                Kind::Extern => self.prim(f, d, &[])?,
                Kind::Fun(_, _, n) => {
                    let base = self.stack.len();
                    self.stack.resize(base + *n as usize, 0);
                    let r = self.run(f, d.clone(), base);
                    self.stack.truncate(base);
                    r?
                }
            }
        };
        self.funs[f as usize].value = Some(v);
        Ok(v)
    }

    // The value of an `IO` result (`EST.Out.ok v`), or the error as a Rust error.
    pub fn io_value(&mut self, r: u64) -> R<u64> {
        match self.h.get(r) {
            Obj::Ctor(0, _, w) => {
                let v = w[0];
                self.h.inc(v);
                self.h.dec(r);
                Ok(v)
            }
            Obj::Ctor(1, _, w) => {
                let e = w[0];
                self.h.inc(e);
                self.h.dec(r);
                let s = self.io_error_string(e)?;
                Err(format!("uncaught exception: {}", s))
            }
            _ => Err("an IO action that returned no result".to_string()),
        }
    }

    pub fn io_error_string(&mut self, e: u64) -> R<String> {
        let f = self.fun_id("IO.Error.toString");
        let s = self.call(f, &[e])?;
        let t = self.str(s).to_string();
        self.h.dec(s);
        Ok(t)
    }

    pub fn str(&self, v: u64) -> &str {
        match self.h.get(v) {
            Obj::Str(s) => s,
            _ => "",
        }
    }

    // Applies the closure `f` (owned) to `args` (owned), as `lean_apply_n`.
    pub fn apply(&mut self, mut f: u64, args: &[u64]) -> R<u64> {
        let mut args: Vec<u64> = args.to_vec();
        loop {
            let (fun, arity, have) = match self.h.get(f) {
                Obj::Closure(fun, arity, a) => (*fun, *arity as usize, a.len()),
                _ => return Err("application of a value that is not a function".to_string()),
            };
            if have + args.len() < arity {
                if self.h.exclusive(f) {
                    if let Obj::Closure(_, _, a) = self.h.get_mut(f) {
                        a.extend_from_slice(&args);
                    }
                    return Ok(f);
                }
                let mut a = match self.h.get(f) {
                    Obj::Closure(_, _, a) => a.clone(),
                    _ => Vec::new(),
                };
                for x in &a {
                    self.h.inc(*x);
                }
                self.h.dec(f);
                a.extend_from_slice(&args);
                return Ok(self.h.alloc(Obj::Closure(fun, arity as u32, a)));
            }
            let take = arity - have;
            let mut full = if self.h.exclusive(f) {
                let a = match self.h.get_mut(f) {
                    Obj::Closure(_, _, a) => std::mem::take(a),
                    _ => Vec::new(),
                };
                self.h.dec(f);
                a
            } else {
                let a = match self.h.get(f) {
                    Obj::Closure(_, _, a) => a.clone(),
                    _ => Vec::new(),
                };
                for x in &a {
                    self.h.inc(*x);
                }
                self.h.dec(f);
                a
            };
            full.extend_from_slice(&args[..take]);
            let r = self.call(fun, &full)?;
            if take == args.len() {
                return Ok(r);
            }
            args.drain(..take);
            f = r;
        }
    }

    fn arg(&self, a: &Arg, base: usize) -> u64 {
        match a {
            Arg::Var(x) => self.stack[base + *x as usize],
            Arg::Erased => UNIT,
        }
    }

    fn args(&self, ys: &[Arg], base: usize) -> Vec<u64> {
        ys.iter().map(|a| self.arg(a, base)).collect()
    }

    fn var(&self, x: Var, base: usize) -> u64 {
        self.stack[base + x as usize]
    }

    // The tag `case` looks at.
    fn tag(&self, v: u64, ty: Ty) -> u64 {
        if !ty.is_obj() || is_scalar(v) {
            return if ty.is_obj() { v >> 1 } else { v };
        }
        match self.h.get(v) {
            Obj::Ctor(t, ..) => *t as u64,
            _ => 0,
        }
    }

    fn ctor(&mut self, i: &CtorInfo, ys: &[Arg], base: usize) -> u64 {
        if i.size == 0 && i.usize == 0 && i.ssize == 0 {
            return boxed(i.cidx as u64);
        }
        let mut w = self.h.words((i.size + i.usize) as usize + (i.ssize as usize).div_ceil(8));
        for (x, y) in w.iter_mut().zip(ys) {
            *x = self.arg(y, base);
        }
        self.h.alloc(Obj::Ctor(i.cidx as u8, i.size as u16, w))
    }

    fn words(&self, v: u64) -> R<&Vec<u64>> {
        match self.h.get(v) {
            Obj::Ctor(_, _, w) => Ok(w),
            _ => Err("a projection out of a value that is not a constructor".to_string()),
        }
    }

    fn words_mut(&mut self, v: u64) -> R<&mut Vec<u64>> {
        match self.h.get_mut(v) {
            Obj::Ctor(_, _, w) => Ok(w),
            _ => Err("an update of a value that is not a constructor".to_string()),
        }
    }

    fn expr(&mut self, e: &Expr, ty: Ty, base: usize) -> R<u64> {
        Ok(match e {
            Expr::Ctor(i, ys) => self.ctor(i, ys, base),
            Expr::Reset(n, x) => {
                let x = self.var(*x, base);
                if self.h.exclusive(x) {
                    for k in 0..*n as usize {
                        let f = *self.words(x)?.get(k).ok_or("a field past the end of its object")?;
                        self.h.dec(f);
                    }
                    x
                } else {
                    self.h.dec(x);
                    UNIT
                }
            }
            Expr::Reuse(x, i, upd, ys) => {
                let x = self.var(*x, base);
                if is_scalar(x) {
                    self.ctor(i, ys, base)
                } else {
                    let mut w = match self.h.get_mut(x) {
                        Obj::Ctor(_, _, w) => std::mem::take(w),
                        _ => return Err("reuse of a value that is not a constructor".to_string()),
                    };
                    w.resize((i.size + i.usize) as usize + (i.ssize as usize).div_ceil(8), 0);
                    for (k, y) in w.iter_mut().zip(ys) {
                        *k = self.arg(y, base);
                    }
                    if let Obj::Ctor(t, n, v) = self.h.get_mut(x) {
                        *v = w;
                        *n = i.size as u16;
                        if *upd {
                            *t = i.cidx as u8;
                        }
                    }
                    x
                }
            }
            Expr::Proj(i, x) | Expr::UProj(i, x) => {
                let x = self.var(*x, base);
                *self.words(x)?.get(*i as usize).ok_or("a field past the end of its object")?
            }
            Expr::SProj(n, off, x) => {
                let x = self.var(*x, base);
                bit(self.words(x)?, (*n * 8 + *off) as usize, width(ty))?
            }
            Expr::Fap(f, ys) => self.call_args(*f, ys, base)?,
            Expr::Pap(f, ys) => {
                let a = self.args(ys, base);
                let n = self.arity(*f)?;
                self.h.alloc(Obj::Closure(*f, n, a))
            }
            Expr::Ap(x, ys) => {
                let f = self.var(*x, base);
                self.with_args(ys, base, |rt, a| rt.apply(f, a))?
            }
            Expr::Box(t, x) => {
                let v = self.var(*x, base);
                match t {
                    Ty::U8 | Ty::U16 | Ty::U32 => boxed(v),
                    Ty::U64 | Ty::USize | Ty::Float | Ty::Float32 => {
                        let mut w = self.h.words(1);
                        w[0] = v;
                        self.h.alloc(Obj::Ctor(0, 0, w))
                    }
                    _ => v,
                }
            }
            Expr::Unbox(x) => {
                let v = self.var(*x, base);
                match ty {
                    Ty::U64 | Ty::USize | Ty::Float | Ty::Float32 => self.words(v)?[0],
                    _ => v >> 1,
                }
            }
            Expr::Nat(n) => match ty {
                Ty::Object | Ty::TObject | Ty::Tagged => self.mk_nat(n.clone()),
                Ty::Float => match n.small() {
                    Some(k) => (k as f64).to_bits(),
                    None => return Err("a float literal past 64 bits".to_string()),
                },
                _ => n.small().unwrap_or(0),
            },
            Expr::Str(s) => self.h.alloc(Obj::Str(s.clone())),
            Expr::IsShared(x) => !self.h.exclusive(self.var(*x, base)) as u64,
        })
    }

    fn stmt(&mut self, s: &Stmt, base: usize) -> R<()> {
        match s {
            Stmt::Let(x, ty, e) => {
                let v = self.expr(e, *ty, base)?;
                self.stack[base + *x as usize] = v;
            }
            Stmt::Set(x, i, y) => {
                let (x, y) = (self.var(*x, base), self.arg(y, base));
                let w = self.words_mut(x)?;
                grow(w, *i as usize)?;
                w[*i as usize] = y;
            }
            Stmt::SetTag(x, c) => {
                let x = self.var(*x, base);
                if let Obj::Ctor(t, ..) = self.h.get_mut(x) {
                    *t = *c as u8;
                }
            }
            Stmt::USet(x, i, y) => {
                let (x, y) = (self.var(*x, base), self.var(*y, base));
                let w = self.words_mut(x)?;
                grow(w, *i as usize)?;
                w[*i as usize] = y;
            }
            Stmt::SSet(x, n, off, y, ty) => {
                let (x, y) = (self.var(*x, base), self.var(*y, base));
                set_bits(self.words_mut(x)?, (*n * 8 + *off) as usize, width(*ty), y)?;
            }
            Stmt::Inc(x, n) => self.h.inc_n(self.var(*x, base), *n),
            Stmt::Dec(x, n) => {
                let v = self.var(*x, base);
                for _ in 0..*n {
                    self.h.dec(v);
                }
            }
            Stmt::Del(x) => self.h.del(self.var(*x, base)),
        }
        Ok(())
    }

    // Runs the body of `d` (the function `f`) in the frame at `base`; a tail call to a function of the program
    // replaces the frame.
    fn run(&mut self, mut f: u32, mut d: Rc<Decl>, base: usize) -> R<u64> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err("stack overflow".to_string());
        }
        let r = loop {
            match self.body(&d, base) {
                Ok(Next::Ret(v)) => break Ok(v),
                Ok(Next::Tail(g, buf, n)) => {
                    let gd = self.decl(g)?;
                    match &gd.kind {
                        Kind::Fun(_, _, k) if n > 0 && n == gd.params.len() && n <= 16 => {
                            self.stack.truncate(base);
                            self.stack.resize(base + *k as usize, 0);
                            for (p, v) in gd.params.iter().zip(&buf[..n]) {
                                self.stack[base + p.x as usize] = *v;
                            }
                            (f, d) = (g, gd);
                        }
                        _ => break self.call(g, &buf[..n]),
                    }
                }
                Ok(Next::BigTail(g, a)) => break self.call(g, &a),
                Err(e) => break Err(self.trace(e, f)),
            }
        };
        self.depth -= 1;
        r
    }

    fn body(&mut self, d: &Decl, base: usize) -> R<Next> {
        let (body, jps) = match &d.kind {
            Kind::Fun(b, j, _) => (b, j),
            Kind::Extern => return Err("no body".to_string()),
        };
        let mut b: &Body = body;
        loop {
            for s in &b.stmts {
                self.stmt(s, base)?;
            }
            match &b.end {
                End::Ret(a) => return Ok(Next::Ret(self.arg(a, base))),
                End::Case(x, ty, alts) => {
                    let t = self.tag(self.var(*x, base), *ty);
                    let mut pick = None;
                    for (c, alt) in alts {
                        if c.is_none_or(|c| c as u64 == t) {
                            pick = Some(alt);
                            break;
                        }
                    }
                    b = pick.ok_or("no alternative of a `case` matches")?;
                }
                End::Jmp(j, ys) => {
                    let (ps, jb) = jps[*j as usize].as_ref().ok_or("no join point")?;
                    if ys.len() <= 16 {
                        let mut buf = [0u64; 16];
                        for (v, y) in buf.iter_mut().zip(ys) {
                            *v = self.arg(y, base);
                        }
                        for (p, v) in ps.iter().zip(buf) {
                            self.stack[base + p.x as usize] = v;
                        }
                    } else {
                        let a = self.args(ys, base);
                        for (p, v) in ps.iter().zip(a) {
                            self.stack[base + p.x as usize] = v;
                        }
                    }
                    b = jb;
                }
                End::Tail(g, ys) => {
                    if ys.len() > 16 {
                        return Ok(Next::BigTail(*g, self.args(ys, base)));
                    }
                    let mut buf = [0u64; 16];
                    for (v, y) in buf.iter_mut().zip(ys) {
                        *v = self.arg(y, base);
                    }
                    return Ok(Next::Tail(*g, buf, ys.len()));
                }
                End::Unreachable => return Err("unreachable code reached".to_string()),
            }
        }
    }

    pub fn nat(&self, v: u64) -> Nat {
        if is_scalar(v) {
            return Nat::Small(v >> 1);
        }
        match self.h.get(v) {
            Obj::Nat(n) => n.clone(),
            _ => Nat::Small(0),
        }
    }

    pub fn mk_nat(&mut self, n: Nat) -> u64 {
        match n.small() {
            Some(k) if k < 1 << 63 => boxed(k),
            _ => self.h.alloc(Obj::Nat(n)),
        }
    }

    pub fn mk_str(&mut self, s: String) -> u64 {
        self.h.alloc(Obj::Str(s))
    }

    pub fn io_ok(&mut self, v: u64) -> u64 {
        self.h.alloc(Obj::Ctor(0, 1, vec![v]))
    }

    pub fn io_err(&mut self, e: u64) -> u64 {
        self.h.alloc(Obj::Ctor(1, 1, vec![e]))
    }

    pub fn flush(&mut self) {
        let _ = self.out.flush();
    }
}

fn intern(funs: &mut Vec<Fun>, ids: &mut HashMap<String, u32>, n: &str) -> u32 {
    if let Some(&i) = ids.get(n) {
        return i;
    }
    let i = funs.len() as u32;
    funs.push(Fun { name: n.to_string(), decl: None, prim: None, value: None });
    ids.insert(n.to_string(), i);
    i
}

fn ty_name(t: Ty) -> &'static str {
    match t {
        Ty::Float => "float",
        Ty::U8 => "u8",
        Ty::U16 => "u16",
        Ty::U32 => "u32",
        Ty::U64 => "u64",
        Ty::USize => "usize",
        Ty::Erased => "erased",
        Ty::Object => "obj",
        Ty::TObject => "tobj",
        Ty::Float32 => "float32",
        Ty::Struct => "struct",
        Ty::Union => "union",
        Ty::Tagged => "tagged",
        Ty::Void => "void",
    }
}

fn show_args(ys: &[Arg]) -> String {
    ys.iter().map(|a| if let Arg::Var(x) = a { format!(" x_{}", x) } else { " ◾".to_string() }).collect()
}

fn show_body(rt: &Rt, b: &Body, ind: usize, out: &mut String) {
    let pad = " ".repeat(ind);
    let f = |g: &u32| rt.funs[*g as usize].name.clone();
    for s in &b.stmts {
        let line = match s {
            Stmt::Let(x, t, e) => {
                let e = match e {
                    Expr::Ctor(i, ys) => {
                        format!("ctor_{}[{},{},{}]{}", i.cidx, i.size, i.usize, i.ssize, show_args(ys))
                    }
                    Expr::Reset(n, x) => format!("reset[{}] x_{}", n, x),
                    Expr::Reuse(x, i, u, ys) => {
                        format!("reuse{} x_{} in ctor_{}{}", if *u { "!" } else { "" }, x, i.cidx, show_args(ys))
                    }
                    Expr::Proj(i, x) => format!("proj[{}] x_{}", i, x),
                    Expr::UProj(i, x) => format!("uproj[{}] x_{}", i, x),
                    Expr::SProj(n, o, x) => format!("sproj[{}, {}] x_{}", n, o, x),
                    Expr::Fap(g, ys) => format!("{}{}", f(g), show_args(ys)),
                    Expr::Pap(g, ys) => format!("pap {}{}", f(g), show_args(ys)),
                    Expr::Ap(x, ys) => format!("app x_{}{}", x, show_args(ys)),
                    Expr::Box(_, x) => format!("box x_{}", x),
                    Expr::Unbox(x) => format!("unbox x_{}", x),
                    Expr::Nat(n) => n.to_decimal(),
                    Expr::Str(s) => format!("{:?}", s),
                    Expr::IsShared(x) => format!("isShared x_{}", x),
                };
                format!("let x_{} : {} := {};", x, ty_name(*t), e)
            }
            Stmt::Set(x, i, y) => format!("set x_{}[{}] :={};", x, i, show_args(&[*y])),
            Stmt::SetTag(x, c) => format!("setTag x_{} := {};", x, c),
            Stmt::USet(x, i, y) => format!("uset x_{}[{}] := x_{};", x, i, y),
            Stmt::SSet(x, n, o, y, t) => format!("sset x_{}[{}, {}] : {} := x_{};", x, n, o, ty_name(*t), y),
            Stmt::Inc(x, n) => format!("inc x_{} {};", x, n),
            Stmt::Dec(x, n) => format!("dec x_{} {};", x, n),
            Stmt::Del(x) => format!("del x_{};", x),
        };
        out.push_str(&format!("{}{}\n", pad, line));
    }
    match &b.end {
        End::Ret(a) => out.push_str(&format!("{}ret{}\n", pad, show_args(&[*a]))),
        End::Jmp(j, ys) => out.push_str(&format!("{}jmp block_{}{}\n", pad, j, show_args(ys))),
        End::Tail(g, ys) => out.push_str(&format!("{}tail {}{}\n", pad, f(g), show_args(ys))),
        End::Unreachable => out.push_str(&format!("{}⊥\n", pad)),
        End::Case(x, t, alts) => {
            out.push_str(&format!("{}case x_{} : {} of\n", pad, x, ty_name(*t)));
            for (c, alt) in alts {
                out.push_str(&format!("{}{} →\n", pad, c.map_or("default".to_string(), |c| c.to_string())));
                show_body(rt, alt, ind + 2, out);
            }
        }
    }
}

// `lll run --ir MODULE NAME...`: the IR of declarations, as lll reads it.
pub fn show_ir(module: &str, names: &[String]) -> R<()> {
    let prog = Program::load(module)?;
    let mut rt = Rt::new(prog, Vec::new());
    for n in names {
        let f = rt.fun_id(n);
        let d = rt.decl(f).or_else(|e| {
            if e.contains("not implemented") {
                Ok(rt.funs[f as usize]
                    .decl
                    .clone()
                    .unwrap_or_else(|| Rc::new(Decl { params: Vec::new(), ret: Ty::Void, kind: Kind::Extern })))
            } else {
                Err(e)
            }
        })?;
        let ps: Vec<String> = d
            .params
            .iter()
            .map(|p| format!("(x_{} : {}{})", p.x, if p.borrow { "@& " } else { "" }, ty_name(p.ty)))
            .collect();
        let mut out = format!("def {} {} : {} :=\n", n, ps.join(" "), ty_name(d.ret));
        if let Kind::Fun(b, jps, _) = &d.kind {
            show_body(&rt, b, 2, &mut out);
            for (j, jp) in jps.iter().enumerate() {
                if let Some((ps, jb)) = jp {
                    let ps: Vec<String> = ps.iter().map(|p| format!("x_{}", p.x)).collect();
                    out.push_str(&format!("  block_{} ({}) :=\n", j, ps.join(" ")));
                    show_body(&rt, jb, 4, &mut out);
                }
            }
        } else {
            out.push_str("  extern\n");
        }
        print!("{}", out);
    }
    Ok(())
}

// `lll run --primitives MODULE`: the primitives the program may call, each marked `+` if lll implements it.
pub fn list_primitives(module: &str) -> R<()> {
    let prog = Program::load(module)?;
    let ext = prog.externs();
    let mut rt = Rt::new(prog, Vec::new());
    let n = ext.iter().filter(|e| leanprim::lookup(e).is_some()).count();
    for e in &ext {
        let f = rt.fun_id(e);
        let d = rt.prog.decl(e, &mut |_| 0)?.ok_or("no declaration")?;
        let _ = f;
        let ps: Vec<String> =
            d.params.iter().map(|p| format!("{}{}", if p.borrow { "@&" } else { "" }, ty_name(p.ty))).collect();
        let mark = if leanprim::lookup(e).is_some() { "+" } else { "-" };
        println!("{} {} ({}) -> {}", mark, e, ps.join(", "), ty_name(d.ret));
    }
    println!("{} of {} primitives implemented", n, ext.len());
    Ok(())
}

// `lll run`: loads `module`, runs its `main` with `args`, and returns the exit code.
pub fn run_main(module: &str, args: Vec<String>) -> R<i32> {
    let prog = Program::load(module)?;
    if !prog.decls.contains_key("main") {
        return Err(format!("`{}` has no compiled `main`", module));
    }
    let mut rt = Rt::new(prog, args);
    let f = rt.fun_id("main");
    let d = rt.decl(f)?;
    let mut a = Vec::new();
    if d.params.len() == 2 {
        let mut l = boxed(0);
        for s in rt.args.clone().into_iter().rev() {
            let s = rt.mk_str(s);
            l = rt.h.alloc(Obj::Ctor(1, 2, vec![s, l]));
        }
        a.push(l);
    }
    a.push(UNIT);
    let r = rt.call(f, &a);
    let code = match r.and_then(|r| rt.io_value(r)) {
        Ok(v) => {
            // `IO UInt32`: the exit code (`IO Unit` gives `()`, the boxed 0)
            if is_scalar(v) {
                (v >> 1) as u32 as i32
            } else {
                0
            }
        }
        Err(e) => {
            rt.flush();
            eprintln!("{}", e);
            1
        }
    };
    rt.flush();
    Ok(code)
}
