// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// The compiled code of a Lean program: the IR declarations (`Lean.IR.Decl`) Lean's interpreter runs, read from the
// files Lean writes. docs/RUNTIME.md describes where they are and their layout.
//
// A module of the module system (`module` at the top, as all of Init, Std and Lean are) keeps its IR in `M.ir`, a
// compacted region of two parts (`M.ir.sig`, then `M.ir`) whose `ModuleData` has the entries of `Lean.IR.declMapExt`
// (every IR declaration, sorted by name) and of `Lean.regularInitAttr` (the `initialize` declarations); its `.olean`
// only has stubs. Any other module keeps both in the entries of its `.olean`.
//
// This is a child module of `olean`, to read objects with its bounds-checked reader. As there, the file is not
// trusted: every object must have the shape its type gives it; a malformed one is an error, never a panic. What the
// code then does is trusted as Lean's interpreter trusts it: ill-typed IR stops `lll run` (a panic at worst).

use super::{read_part, u64_at, Mem};
use crate::export::name_component;
use crate::leanprim::{hash_str, mix_hash};
use crate::nat::Nat;
use std::collections::HashMap;

pub type Var = u32;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Ty {
    Float,
    U8,
    U16,
    U32,
    U64,
    USize,
    Erased,
    Object,
    TObject,
    Float32,
    Struct,
    Union,
    Tagged,
    Void,
}

impl Ty {
    pub fn is_obj(self) -> bool {
        matches!(self, Ty::Object | Ty::TObject | Ty::Tagged | Ty::Erased | Ty::Void | Ty::Struct | Ty::Union)
    }
}

#[derive(Clone, Copy)]
pub enum Arg {
    Var(Var),
    Erased,
}

#[derive(Clone, Copy)]
pub struct CtorInfo {
    pub cidx: u32,
    pub size: u32,  // object fields
    pub usize: u32, // `USize` fields, after them
    pub ssize: u32, // bytes of the other scalar fields
}

pub enum Expr {
    Ctor(CtorInfo, Vec<Arg>),
    Reset(u32, Var),
    Reuse(Var, CtorInfo, bool, Vec<Arg>),
    Proj(u32, Var),
    UProj(u32, Var),
    SProj(u32, u32, Var),
    Fap(u32, Vec<Arg>), // functions are numbered by the caller of `decl`
    Pap(u32, Vec<Arg>),
    Ap(Var, Vec<Arg>),
    Box(Ty, Var),
    Unbox(Var),
    Nat(Nat),
    Str(String),
    IsShared(Var),
}

pub enum Stmt {
    Let(Var, Ty, Expr),
    Set(Var, u32, Arg),
    SetTag(Var, u32),
    USet(Var, u32, Var),
    SSet(Var, u32, u32, Var, Ty),
    Inc(Var, u32), // the count
    Dec(Var, u32),
    Del(Var),
}

pub enum End {
    Case(Var, Ty, Vec<(Option<u32>, Body)>), // constructor index (`None`: the default), body
    Ret(Arg),
    Jmp(u32, Vec<Arg>),
    // `let x := f ys; ret x`, set apart so that the call reuses the frame
    Tail(u32, Vec<Arg>),
    Unreachable,
}

pub struct Body {
    pub stmts: Vec<Stmt>,
    pub end: End,
}

#[derive(Clone, Copy)]
pub struct Param {
    pub x: Var,
    pub borrow: bool,
    pub ty: Ty,
}

pub enum Kind {
    // the body, the join points (by index: parameters, body) and the number of variables
    Fun(Body, Vec<Option<(Vec<Param>, Body)>>, u32),
    Extern,
}

pub struct Decl {
    pub params: Vec<Param>,
    pub ret: Ty,
    pub kind: Kind,
}

// Bodies nest only through `case` and join points; past this depth a file is taken as malformed.
const MAX_DEPTH: u32 = 10_000;
// Variables and join points of one declaration, at most.
const MAX_VARS: u64 = 1 << 20;

// The modules of a program, and where each IR declaration is.
pub struct Program {
    mods: Vec<Mem>,
    decls: HashMap<u64, Vec<(usize, u64)>>, // Lean's hash of the name -> module, `Decl` object
    pub inits: HashMap<String, String>,     // declaration -> its `initialize` action
    pub main_module: String,
}

fn bad<T>(what: &str) -> Result<T, String> {
    Err(format!("malformed IR: {}", what))
}

// A name as Lean prints it (components escaped as `«»` where needed).
fn name(m: &Mem, mut p: u64, cache: &mut HashMap<u64, String>) -> Result<String, String> {
    let top = p;
    if let Some(s) = cache.get(&p) {
        return Ok(s.clone());
    }
    let mut parts = Vec::new();
    while p != 1 {
        let (t, c) = m.ctor(p, 2, 8)?;
        parts.push(match t {
            1 => name_component(&m.string(c.field(1)?)?),
            2 => m.nat(c.field(1)?)?.to_decimal(),
            _ => return bad("name"),
        });
        p = c.field(0)?;
    }
    parts.reverse();
    let s = parts.join(".");
    cache.insert(top, s.clone());
    Ok(s)
}

// Lean's `Name.hash` of a name as `name` prints it (components escaped with «», numbers bare).
fn name_hash(s: &str) -> u64 {
    let mut h = 1723;
    let mut rest = s;
    while !rest.is_empty() {
        let c: String;
        if let Some(r) = rest.strip_prefix('\u{ab}') {
            let mut out = String::new();
            let mut it = r.char_indices().peekable();
            let mut end = r.len();
            while let Some((i, ch)) = it.next() {
                if ch == '\u{bb}' {
                    if it.peek().is_some_and(|&(_, d)| d == '\u{bb}') {
                        it.next();
                    } else {
                        end = i + ch.len_utf8();
                        break;
                    }
                }
                out.push(ch);
            }
            c = out;
            rest = &r[end..];
        } else {
            let end = rest.find('.').unwrap_or(rest.len());
            let part = &rest[..end];
            rest = &rest[end..];
            if part.as_bytes().first().is_some_and(|b| b.is_ascii_digit()) {
                h = mix_hash(h, part.parse::<u64>().unwrap_or(17));
                rest = rest.strip_prefix('.').unwrap_or(rest);
                continue;
            }
            c = part.to_string();
        }
        h = mix_hash(h, hash_str(c.as_bytes(), 11));
        rest = rest.strip_prefix('.').unwrap_or(rest);
    }
    h
}

// The hash Lean keeps in a name object (`Name.anonymous` is 1723).
fn stored_hash(m: &Mem, p: u64) -> Result<u64, String> {
    if p == 1 {
        return Ok(1723);
    }
    m.ctor(p, 2, 8)?.1.o.word(24)
}

fn components(name: &str) -> Vec<String> {
    name.split('.').map(|s| s.to_string()).collect()
}

fn find(path: &[String], module: &str, ext: &str) -> Result<String, String> {
    for dir in path {
        let mut p = std::path::PathBuf::from(dir);
        for c in components(module) {
            p.push(c);
        }
        p.set_extension(ext);
        if p.is_file() {
            return Ok(p.to_string_lossy().into_owned());
        }
    }
    Err(format!("module `{}` not found in LEAN_PATH", module))
}

fn root(m: &Mem) -> Result<u64, String> {
    let p = m.parts.last().ok_or("no data")?;
    u64_at(&p.bytes, p.start).ok_or_else(|| "truncated".to_string())
}

// The `ModuleData` of one file (and the parts it points into).
fn load(files: &[String]) -> Result<Mem, String> {
    let mut mem = Mem { parts: Vec::new(), v5: false, gmp: true };
    for f in files {
        let (p, v, gmp) = read_part(f)?;
        mem.v5 = v == 5;
        mem.gmp = gmp;
        if p.base < mem.parts.last().map(|q| q.base + q.bytes.len() as u64).unwrap_or(0) {
            return Err(format!("{}: parts that overlap", f));
        }
        mem.push(p);
    }
    Ok(mem)
}

impl Program {
    // `target` (a module name found in LEAN_PATH, or an `.olean` file) and everything it imports.
    pub fn load(target: &str) -> Result<Program, String> {
        let path: Vec<String> = match std::env::var("LEAN_PATH") {
            Ok(p) => p.split(':').filter(|d| !d.is_empty()).map(|d| d.to_string()).collect(),
            Err(_) => Vec::new(),
        };
        let mut prog =
            Program { mods: Vec::new(), decls: HashMap::new(), inits: HashMap::new(), main_module: String::new() };
        let mut done = std::collections::HashSet::new();
        // depth first, imports before the module, with an explicit stack: (file, label, imports pushed)
        let top = if target.ends_with(".olean") { target.to_string() } else { find(&path, target, "olean")? };
        prog.main_module = target.to_string();
        let mut stack = vec![(top, false)];
        let mut busy = std::collections::HashSet::new();
        let mut pending = HashMap::new(); // read, waiting for their imports
                                          // file -> canonical path, module -> file: each module is imported many times
        let (mut keys, mut files) = (HashMap::new(), HashMap::new());
        while let Some((file, expanded)) = stack.pop() {
            let key = match keys.get(&file) {
                Some(k) => String::clone(k),
                None => {
                    let k = std::fs::canonicalize(&file)
                        .map_err(|_| format!("could not read {}", file))?
                        .to_string_lossy()
                        .into_owned();
                    keys.insert(file.clone(), k.clone());
                    k
                }
            };
            if done.contains(&key) {
                continue;
            }
            let at = |e: String| format!("{}: {}", file, e);
            if expanded {
                let mem = pending.remove(&key).ok_or("module read twice")?;
                prog.add(mem).map_err(at)?;
                busy.remove(&key);
                done.insert(key);
                continue;
            }
            if !busy.insert(key.clone()) {
                return Err(at("an import cycle".to_string()));
            }
            // a module of the module system has its IR (and a copy of its header) in `.ir`: its `.olean`
            // files, which are much larger, are not read
            let base = file.trim_end_matches(".olean");
            let (ir, sig) = (format!("{}.ir", base), format!("{}.ir.sig", base));
            let mem = if std::path::Path::new(&ir).is_file() {
                load(&[sig, ir])?
            } else {
                load(std::slice::from_ref(&file))?
            };
            let (_, md) = mem.any_ctor(root(&mem).map_err(at)?).map_err(at)?;
            if md.n < 5 {
                return Err(at("malformed module data".to_string()));
            }
            stack.push((file.clone(), true));
            let imports = mem.array(md.field(0).map_err(at)?).map_err(at)?;
            for i in imports.iter().rev() {
                let (_, c) = mem.ctor(*i, 1, 0).map_err(at)?;
                let n = name(&mem, c.field(0).map_err(at)?, &mut HashMap::new()).map_err(at)?;
                if !files.contains_key(&n) {
                    let f = find(&path, &n, "olean")?;
                    files.insert(n.clone(), f);
                }
                stack.push((files[&n].clone(), false));
            }
            pending.insert(key, mem);
        }
        Ok(prog)
    }

    fn add(&mut self, m: Mem) -> Result<(), String> {
        let (_, md) = m.any_ctor(root(&m)?)?;
        if md.n < 5 {
            return bad("module data");
        }
        let ix = self.mods.len();
        let mut cache = HashMap::new();
        let (decl_map, init_attr) = (name_hash("Lean.IR.declMapExt"), name_hash("Lean.regularInitAttr"));
        for e in m.array(md.field(4)?)? {
            let (_, pair) = m.ctor(e, 2, 0)?;
            let h = stored_hash(&m, pair.field(0)?)?;
            if h != decl_map && h != init_attr {
                continue;
            }
            let ext = name(&m, pair.field(0)?, &mut cache)?;
            if ext == "Lean.IR.declMapExt" {
                for d in m.array(pair.field(1)?)? {
                    let (_, c) = m.any_ctor(d)?;
                    if c.n < 4 {
                        return bad("declaration");
                    }
                    self.decls.entry(stored_hash(&m, c.field(0)?)?).or_default().push((ix, d));
                }
            } else if ext == "Lean.regularInitAttr" {
                for d in m.array(pair.field(1)?)? {
                    let (_, c) = m.ctor(d, 2, 0)?;
                    let decl = name(&m, c.field(0)?, &mut cache)?;
                    let init = name(&m, c.field(1)?, &mut cache)?;
                    self.inits.entry(decl).or_insert(init);
                }
            }
        }
        self.mods.push(m);
        Ok(())
    }

    // The names of the primitives the program declares (IR declarations without a body), sorted.
    pub fn externs(&self) -> Vec<String> {
        let mut v: Vec<String> = Vec::new();
        for &(ix, p) in self.decls.values().flatten() {
            let m = &self.mods[ix];
            if let Ok((1, c)) = m.any_ctor(p) {
                if let Ok(n) = c.field(0).and_then(|q| name(m, q, &mut HashMap::new())) {
                    v.push(n);
                }
            }
        }
        v.sort();
        v.dedup();
        v
    }

    // The module and `Decl` object of `n`: the first module, in import order, that has it.
    fn find_decl(&self, n: &str) -> Option<(usize, u64)> {
        let found = self.decls.get(&name_hash(n))?;
        let same = |&&(ix, p): &&(usize, u64)| {
            let m = &self.mods[ix];
            m.any_ctor(p).and_then(|(_, c)| name(m, c.field(0)?, &mut HashMap::new())).is_ok_and(|s| s == n)
        };
        found.iter().find(same).copied()
    }

    pub fn has(&self, n: &str) -> bool {
        self.find_decl(n).is_some()
    }

    // The declaration `n`, if the program has IR for it; `fun_id` numbers the functions it calls.
    pub fn decl(&self, n: &str, fun_id: &mut dyn FnMut(&str) -> u32) -> Result<Option<Decl>, String> {
        let (ix, p) = match self.find_decl(n) {
            Some(x) => x,
            None => return Ok(None),
        };
        let mut d = Dec { m: &self.mods[ix], names: HashMap::new(), fun_id, jps: Vec::new(), vars: 0, depth: 0 };
        d.decl(p).map(Some).map_err(|e| format!("`{}`: {}", n, e))
    }
}

struct Dec<'a> {
    m: &'a Mem,
    names: HashMap<u64, String>,
    fun_id: &'a mut dyn FnMut(&str) -> u32,
    jps: Vec<Option<(Vec<Param>, Body)>>,
    vars: u64, // one past the largest variable index
    depth: u32,
}

impl Dec<'_> {
    fn small(&self, p: u64) -> Result<u32, String> {
        match self.m.small(p)? {
            n if n <= u32::MAX as u64 => Ok(n as u32),
            _ => bad("an index past 32 bits"),
        }
    }

    fn var(&mut self, p: u64) -> Result<Var, String> {
        let v = self.m.small(p)?;
        if v >= MAX_VARS {
            return bad("too many variables");
        }
        self.vars = self.vars.max(v + 1);
        Ok(v as Var)
    }

    fn fun(&mut self, p: u64) -> Result<u32, String> {
        let n = name(self.m, p, &mut self.names)?;
        Ok((self.fun_id)(&n))
    }

    fn ty(&self, p: u64) -> Result<Ty, String> {
        let t = if p & 1 == 1 { p >> 1 } else { self.m.any_ctor(p)?.0 as u64 };
        Ok(match t {
            0 => Ty::Float,
            1 => Ty::U8,
            2 => Ty::U16,
            3 => Ty::U32,
            4 => Ty::U64,
            5 => Ty::USize,
            6 => Ty::Erased,
            7 => Ty::Object,
            8 => Ty::TObject,
            9 => Ty::Float32,
            10 => Ty::Struct,
            11 => Ty::Union,
            12 => Ty::Tagged,
            13 => Ty::Void,
            _ => return bad("type"),
        })
    }

    fn arg(&mut self, p: u64) -> Result<Arg, String> {
        if p == 3 {
            return Ok(Arg::Erased); // the constructor 1, without fields
        }
        let (t, c) = self.m.ctor(p, 1, 0)?;
        if t != 0 {
            return bad("argument");
        }
        Ok(Arg::Var(self.var(c.field(0)?)?))
    }

    fn args(&mut self, p: u64) -> Result<Vec<Arg>, String> {
        self.m.array(p)?.into_iter().map(|a| self.arg(a)).collect()
    }

    fn params(&mut self, p: u64) -> Result<Vec<Param>, String> {
        let mut v = Vec::new();
        for q in self.m.array(p)? {
            let (_, c) = self.m.ctor(q, 2, 1)?;
            v.push(Param { x: self.var(c.field(0)?)?, borrow: c.flag(0)?, ty: self.ty(c.field(1)?)? });
        }
        Ok(v)
    }

    fn ctor_info(&self, p: u64) -> Result<CtorInfo, String> {
        let (_, c) = self.m.ctor(p, 5, 0)?;
        Ok(CtorInfo {
            cidx: self.small(c.field(1)?)?,
            size: self.small(c.field(2)?)?,
            usize: self.small(c.field(3)?)?,
            ssize: self.small(c.field(4)?)?,
        })
    }

    fn expr(&mut self, p: u64) -> Result<Expr, String> {
        let (t, c) = self.m.any_ctor(p)?;
        let f = |i: usize| c.field(i);
        let need = |n: usize| if c.n == n { Ok(()) } else { bad("expression") };
        Ok(match t {
            0 => {
                need(2)?;
                Expr::Ctor(self.ctor_info(f(0)?)?, self.args(f(1)?)?)
            }
            1 => {
                need(2)?;
                Expr::Reset(self.small(f(0)?)?, self.var(f(1)?)?)
            }
            2 => {
                need(3)?;
                let upd = c.flag(0)?;
                Expr::Reuse(self.var(f(0)?)?, self.ctor_info(f(1)?)?, upd, self.args(f(2)?)?)
            }
            3 => {
                need(2)?;
                Expr::Proj(self.small(f(0)?)?, self.var(f(1)?)?)
            }
            4 => {
                need(2)?;
                Expr::UProj(self.small(f(0)?)?, self.var(f(1)?)?)
            }
            5 => {
                need(3)?;
                Expr::SProj(self.small(f(0)?)?, self.small(f(1)?)?, self.var(f(2)?)?)
            }
            6 | 7 => {
                need(2)?;
                let (g, ys) = (self.fun(f(0)?)?, self.args(f(1)?)?);
                if t == 6 {
                    Expr::Fap(g, ys)
                } else {
                    Expr::Pap(g, ys)
                }
            }
            8 => {
                need(2)?;
                Expr::Ap(self.var(f(0)?)?, self.args(f(1)?)?)
            }
            9 => {
                need(2)?;
                Expr::Box(self.ty(f(0)?)?, self.var(f(1)?)?)
            }
            10 => {
                need(1)?;
                Expr::Unbox(self.var(f(0)?)?)
            }
            11 => {
                need(1)?;
                let (lt, l) = self.m.any_ctor(f(0)?)?;
                match (lt, l.n) {
                    (0, 1) => Expr::Nat(self.m.nat(l.field(0)?)?),
                    (1, 1) => Expr::Str(self.m.string(l.field(0)?)?),
                    _ => return bad("literal"),
                }
            }
            12 => {
                need(1)?;
                Expr::IsShared(self.var(f(0)?)?)
            }
            _ => return bad("expression"),
        })
    }

    // A body: its statements in a loop, its `case` alternatives and join points recursively.
    fn body(&mut self, mut p: u64) -> Result<Body, String> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return bad("bodies nested too deep");
        }
        let mut stmts = Vec::new();
        let end = loop {
            if p == 25 {
                break End::Unreachable; // the constructor 12, without fields
            }
            let (t, c) = self.m.any_ctor(p)?;
            let f = |i: usize| c.field(i);
            let need = |n: usize| if c.n == n { Ok(()) } else { bad("body") };
            match t {
                0 => {
                    need(4)?;
                    let x = self.var(f(0)?)?;
                    stmts.push(Stmt::Let(x, self.ty(f(1)?)?, self.expr(f(2)?)?));
                    p = f(3)?;
                }
                1 => {
                    need(4)?;
                    let j = self.m.small(f(0)?)?;
                    if j >= MAX_VARS {
                        return bad("too many join points");
                    }
                    let xs = self.params(f(1)?)?;
                    let v = self.body(f(2)?)?;
                    let j = j as usize;
                    if self.jps.len() <= j {
                        self.jps.resize_with(j + 1, || None);
                    }
                    if self.jps[j].is_some() {
                        return bad("a join point declared twice");
                    }
                    self.jps[j] = Some((xs, v));
                    p = f(3)?;
                }
                2 => {
                    need(4)?;
                    stmts.push(Stmt::Set(self.var(f(0)?)?, self.small(f(1)?)?, self.arg(f(2)?)?));
                    p = f(3)?;
                }
                3 => {
                    need(3)?;
                    stmts.push(Stmt::SetTag(self.var(f(0)?)?, self.small(f(1)?)?));
                    p = f(2)?;
                }
                4 => {
                    need(4)?;
                    stmts.push(Stmt::USet(self.var(f(0)?)?, self.small(f(1)?)?, self.var(f(2)?)?));
                    p = f(3)?;
                }
                5 => {
                    need(6)?;
                    let (x, i, o) = (self.var(f(0)?)?, self.small(f(1)?)?, self.small(f(2)?)?);
                    stmts.push(Stmt::SSet(x, i, o, self.var(f(3)?)?, self.ty(f(4)?)?));
                    p = f(5)?;
                }
                6 | 7 => {
                    need(3)?;
                    let x = self.var(f(0)?)?;
                    let n = self.small(f(1)?)?;
                    stmts.push(if t == 6 { Stmt::Inc(x, n) } else { Stmt::Dec(x, n) });
                    p = f(2)?;
                }
                8 => {
                    need(2)?;
                    stmts.push(Stmt::Del(self.var(f(0)?)?));
                    p = f(1)?;
                }
                9 => {
                    need(4)?;
                    let (x, ty) = (self.var(f(1)?)?, self.ty(f(2)?)?);
                    let mut alts = Vec::new();
                    for a in self.m.array(f(3)?)? {
                        let (at, ac) = self.m.any_ctor(a)?;
                        alts.push(match (at, ac.n) {
                            (0, 2) => (Some(self.ctor_info(ac.field(0)?)?.cidx), self.body(ac.field(1)?)?),
                            (1, 1) => (None, self.body(ac.field(0)?)?),
                            _ => return bad("alternative"),
                        });
                    }
                    break End::Case(x, ty, alts);
                }
                10 => {
                    need(1)?;
                    break End::Ret(self.arg(f(0)?)?);
                }
                11 => {
                    need(2)?;
                    break End::Jmp(self.small(f(0)?)?, self.args(f(1)?)?);
                }
                _ => return bad("body"),
            }
        };
        self.depth -= 1;
        let mut b = Body { stmts, end };
        if let (Some(Stmt::Let(x, _, Expr::Fap(..))), End::Ret(Arg::Var(r))) = (b.stmts.last(), &b.end) {
            if x == r {
                if let Some(Stmt::Let(_, _, Expr::Fap(g, ys))) = b.stmts.pop() {
                    b.end = End::Tail(g, ys);
                }
            }
        }
        Ok(b)
    }

    fn decl(&mut self, p: u64) -> Result<Decl, String> {
        let (t, c) = self.m.any_ctor(p)?;
        match (t, c.n) {
            (0, 5) => {
                let params = self.params(c.field(1)?)?;
                let ret = self.ty(c.field(2)?)?;
                let body = self.body(c.field(3)?)?;
                let jps = std::mem::take(&mut self.jps);
                if !jumps_ok(&body, &jps) {
                    return bad("a jump to an undeclared join point");
                }
                Ok(Decl { params, ret, kind: Kind::Fun(body, jps, self.vars as u32) })
            }
            (1, 4) => {
                let params = self.params(c.field(1)?)?;
                Ok(Decl { params, ret: self.ty(c.field(2)?)?, kind: Kind::Extern })
            }
            _ => bad("declaration"),
        }
    }
}

// Whether every jump of `b` and of its join points is to a declared join point, so that the interpreter can index.
fn jumps_ok(b: &Body, jps: &[Option<(Vec<Param>, Body)>]) -> bool {
    let mut todo: Vec<&Body> = vec![b];
    todo.extend(jps.iter().flatten().map(|(_, b)| b));
    while let Some(b) = todo.pop() {
        match &b.end {
            End::Jmp(k, _) if jps.get(*k as usize).is_none_or(|x| x.is_none()) => return false,
            End::Case(_, _, alts) => todo.extend(alts.iter().map(|(_, b)| b)),
            _ => {}
        }
    }
    true
}
