// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// `lll olean MODULE...`: checks a Lean environment from the `.olean` files Lean writes, as `leanchecker --fresh`
// does, without `lean4export`. docs/OLEAN.md describes the format.
//
// Each module is read with the modules it imports, depth first in import order, as Lean imports them; for a module
// of the module system, its three parts (`.olean`, `.olean.server`, `.olean.private`), of which the last has every
// constant. Its constants then go to the export loader (`export.rs`), which adds them exactly as it adds the
// declarations of an export: names, universe levels and terms go into the loader's tables, and each declaration is
// handed over as the record the export would hold. Within a module, a constant comes after the constants it uses,
// as in Lean's replay; an inductive type comes with its constructors and recursors, as one block. Like Lean's replay
// (and `leanexport`), unsafe and partial constants are left out.
//
// The file is not trusted: every offset is bounds-checked, every object must have the shape its type gives it, and
// every pointer in an object must point below the object (the compactor writes children first), so that no walk can
// loop. A file that breaks any of this is an error.

use crate::export::{in_parts, name_component, Json, Loader, Raw};
use crate::kernel::{expr_eq, limax, lmax, lsucc, Kind, Level, E, K};
use crate::nat::{from_limbs, Nat};
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

// The IR declarations of a program (`lll run`), read with this module's reader.
#[path = "oleanir.rs"]
pub mod ir;

// ------------------------------------------------------------------------------------------- files

// The fixed header: "olean", version, flags, Lean's version (33 bytes), githash (40), base address.
const HEADER: usize = 88;
const MAX_CTOR_TAG: u8 = 243;
const TAG_CLOSURE: u8 = 245;
const TAG_ARRAY: u8 = 246;
const TAG_SARRAY: u8 = 248;
const TAG_STRING: u8 = 249;
const TAG_MPZ: u8 = 250;

// One file: its bytes, the address its first byte had when written (pointers are addresses), and where its
// compacted data is.
struct Part {
    bytes: Vec<u8>,
    base: u64,
    start: usize,
    end: usize,
    slot0: usize, // the slot (`Table`) of its first word
}

// The `.olean` versions lll reads: 2 (Lean 4.33 to 4.36), 3 (the same, with closures: the data is framed by its size
// and a trailer), 4 (4.37: always framed) and 5 (4.38: and big numbers are byte arrays). Up to version 4, bit 0 of
// the flags says whether big numbers are GMP's or Lean's own. Returned: the part, its version, and that bit.
fn read_part(path: &str) -> Result<(Part, u8, bool), String> {
    let bytes = std::fs::read(path).map_err(|_| format!("could not read {}", path))?;
    let bad = |what: &str| format!("{}: {}", path, what);
    if bytes.len() < HEADER || &bytes[..5] != b"olean" {
        return Err(bad("not an .olean file"));
    }
    let (version, flags) = (bytes[5], bytes[6]);
    match (version, flags) {
        (2..=4, 0 | 1) | (5, 0) => {}
        (2..=5, _) => return Err(bad("unknown flags")),
        _ => return Err(bad(&format!(".olean version {} (lll reads versions 2 to 5)", version))),
    }
    let base = u64_at(&bytes, 80).unwrap_or(0);
    let (start, end) = if version == 2 {
        (HEADER, bytes.len())
    } else {
        let size = u64_at(&bytes, HEADER).ok_or_else(|| bad("truncated"))?;
        let start = HEADER + 8;
        if size > (bytes.len() - start) as u64 {
            return Err(bad("truncated"));
        }
        let end = start + size as usize;
        trailer(&bytes, start, end).map_err(bad)?;
        (start, end)
    };
    if base % 8 != 0 || base.checked_add(bytes.len() as u64).is_none() || end - start < 8 || start % 8 != 0 {
        return Err(bad("malformed header"));
    }
    Ok((Part { bytes, base, start, end, slot0: 0 }, version, flags == 1))
}

// The trailer after the data: where the closures' code pointers are (data offsets of their `m_fun` field), then the
// libraries that code is in (address, name). lll never runs a closure, and none can be in a declaration; the trailer
// is only checked to be well formed, its offsets at closures of the data, and to end the file.
fn trailer(b: &[u8], start: usize, end: usize) -> Result<(), &'static str> {
    let n = u32_at(b, end).ok_or("truncated")? as usize;
    let mut at = end + 4;
    for _ in 0..n {
        let off = u64_at(b, at).ok_or("truncated")?;
        at += 8;
        // `m_fun` is the word after the header: the closure starts 8 bytes before
        let o = off
            .checked_sub(8)
            .filter(|o| o % 8 == 0 && *o + 24 <= (end - start) as u64)
            .ok_or("a closure offset out of the data")?;
        let o = start + o as usize;
        let fixed = u16::from_le_bytes([b[o + 18], b[o + 19]]) as usize;
        if b[o + 7] != TAG_CLOSURE || o + 24 + 8 * fixed > end {
            return Err("a closure offset that is not at a closure");
        }
    }
    let libs = u32_at(b, at).ok_or("truncated")?;
    if n == 0 && libs != 0 {
        return Err("libraries without closures");
    }
    at += 4;
    for _ in 0..libs {
        let len = u32_at(b, at + 8).ok_or("truncated")? as usize;
        at = at.checked_add(12 + len).filter(|a| *a <= b.len()).ok_or("truncated")?;
    }
    if at != b.len() {
        return Err("bytes after the trailer");
    }
    Ok(())
}

fn u64_at(b: &[u8], i: usize) -> Option<u64> {
    let s = b.get(i..i.checked_add(8)?)?;
    Some(u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]))
}

fn u32_at(b: &[u8], i: usize) -> Option<u32> {
    let s = b.get(i..i.checked_add(4)?)?;
    Some(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

// The parts of one module, each of which may point into the earlier ones.
struct Mem {
    parts: Vec<Part>,
    v5: bool,
    gmp: bool,
}

// An object: its bytes are `b[at..]`, cut at the end of its part's data; `addr` is its address.
#[derive(Clone, Copy)]
struct Obj<'a> {
    b: &'a [u8],
    at: usize,
    addr: u64,
}

impl<'a> Obj<'a> {
    fn tag(&self) -> u8 {
        self.b[self.at + 7]
    }
    fn other(&self) -> u8 {
        self.b[self.at + 6]
    }
    fn size(&self) -> usize {
        u16::from_le_bytes([self.b[self.at + 4], self.b[self.at + 5]]) as usize
    }
    fn word(&self, off: usize) -> Result<u64, String> {
        self.at
            .checked_add(off)
            .and_then(|i| u64_at(self.b, i))
            .ok_or_else(|| "object past the end of the file".to_string())
    }
    fn bytes(&self, off: usize, n: usize) -> Result<&'a [u8], String> {
        let i = self.at.checked_add(off).ok_or("object past the end of the file")?;
        self.b
            .get(i..i.checked_add(n).ok_or("object past the end of the file")?)
            .ok_or_else(|| "object past the end of the file".to_string())
    }
    // A pointer or a boxed scalar stored in this object: a pointer must point below the object.
    fn child(&self, off: usize) -> Result<u64, String> {
        let v = self.word(off)?;
        if v & 1 == 0 && v >= self.addr {
            return Err("a pointer that does not point below its object".to_string());
        }
        Ok(v)
    }
}

// A constructor object, with its number of pointer fields and of scalar bytes checked.
struct Ctor<'a> {
    o: Obj<'a>,
    n: usize,
}

impl Ctor<'_> {
    fn field(&self, i: usize) -> Result<u64, String> {
        self.o.child(8 + 8 * i)
    }
    // the scalar byte at `off` past the pointer fields, a Bool if `bool`
    fn byte(&self, off: usize) -> Result<u8, String> {
        Ok(self.o.bytes(8 + 8 * self.n + off, 1)?[0])
    }
    fn flag(&self, off: usize) -> Result<bool, String> {
        match self.byte(off)? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err("a Bool that is neither 0 nor 1".to_string()),
        }
    }
}

impl Mem {
    fn push(&mut self, mut p: Part) {
        p.slot0 = self.slots();
        self.parts.push(p);
    }

    // One slot per word of data, for the side tables of a module.
    fn slots(&self) -> usize {
        self.parts.last().map_or(0, |p| p.slot0 + (p.end - p.start) / 8)
    }

    fn slot(&self, p: u64) -> Option<usize> {
        if p & 7 != 0 {
            return None;
        }
        for part in &self.parts {
            if p >= part.base + part.start as u64 && p < part.base + part.end as u64 {
                return Some(part.slot0 + (p - part.base - part.start as u64) as usize / 8);
            }
        }
        None
    }

    fn obj(&self, p: u64) -> Result<Obj<'_>, String> {
        if p & 7 != 0 {
            return Err("a misaligned pointer".to_string());
        }
        for part in &self.parts {
            if p >= part.base + part.start as u64 && p < part.base + part.end as u64 {
                let at = (p - part.base) as usize;
                let b = &part.bytes[..part.end];
                if at + 8 > b.len() {
                    break;
                }
                return Ok(Obj { b, at, addr: p });
            }
        }
        Err("a pointer outside the file".to_string())
    }

    // A constructor object of `n` pointer fields and at least `scalars` scalar bytes; its tag is returned.
    fn ctor(&self, p: u64, n: usize, scalars: usize) -> Result<(u8, Ctor<'_>), String> {
        let o = self.obj(p)?;
        let t = o.tag();
        if t > MAX_CTOR_TAG || o.other() as usize != n {
            return Err(format!("expected a constructor with {} fields", n));
        }
        let need = 8 + 8 * n + scalars;
        if o.size() < need {
            return Err("constructor object too small".to_string());
        }
        o.bytes(0, need)?;
        Ok((t, Ctor { o, n }))
    }

    // A constructor object of any shape: its tag and fields.
    fn any_ctor(&self, p: u64) -> Result<(u8, Ctor<'_>), String> {
        let o = self.obj(p)?;
        let n = o.other() as usize;
        self.ctor(p, n, 0)
    }

    fn array(&self, p: u64) -> Result<Vec<u64>, String> {
        let o = self.obj(p)?;
        if o.tag() != TAG_ARRAY {
            return Err("expected an array".to_string());
        }
        let n = o.word(8)?;
        if n > (o.b.len() - o.at) as u64 / 8 {
            return Err("array past the end of the file".to_string());
        }
        let mut v = Vec::with_capacity(n as usize);
        for i in 0..n as usize {
            v.push(o.child(24 + 8 * i)?);
        }
        Ok(v)
    }

    fn sarray(&self, p: u64) -> Result<&[u8], String> {
        let o = self.obj(p)?;
        if o.tag() != TAG_SARRAY || o.other() != 1 {
            return Err("expected a byte array".to_string());
        }
        let n = o.word(8)?;
        if n > (o.b.len() - o.at) as u64 {
            return Err("byte array past the end of the file".to_string());
        }
        o.bytes(24, n as usize)
    }

    fn string(&self, p: u64) -> Result<String, String> {
        let o = self.obj(p)?;
        if o.tag() != TAG_STRING {
            return Err("expected a string".to_string());
        }
        let n = o.word(8)?; // bytes, with the final 0
        if n == 0 || n > (o.b.len() - o.at) as u64 {
            return Err("string past the end of the file".to_string());
        }
        let s = o.bytes(32, n as usize)?;
        if s[s.len() - 1] != 0 {
            return Err("string without its final 0".to_string());
        }
        match std::str::from_utf8(&s[..s.len() - 1]) {
            Ok(t) => Ok(t.to_string()),
            Err(_) => Err("string that is not UTF-8".to_string()),
        }
    }

    // A `List`: nil is the scalar 0, cons the constructor 1 (head, tail).
    fn list(&self, mut p: u64) -> Result<Vec<u64>, String> {
        let mut v = Vec::new();
        while p != 1 {
            if p & 1 == 1 {
                return Err("malformed list".to_string());
            }
            let (t, c) = self.ctor(p, 2, 0)?;
            if t != 1 {
                return Err("malformed list".to_string());
            }
            v.push(c.field(0)?);
            p = c.field(1)?;
        }
        Ok(v)
    }

    // A `Nat`: a boxed scalar, or a big number: GMP's, Lean's own, or from Lean 4.38 a byte array of 64-bit digits.
    fn nat(&self, p: u64) -> Result<Nat, String> {
        if p & 1 == 1 {
            return Ok(Nat::Small(p >> 1));
        }
        let digits = |b: &[u8]| {
            b.chunks_exact(8).map(|c| u64::from_le_bytes([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]])).collect()
        };
        if self.v5 {
            // a big Nat may end in a byte past its last digit (the sign of a big Int)
            let b = self.sarray(p)?;
            if b.len() < 8 || b.len() % 8 > 1 {
                return Err("malformed big number".to_string());
            }
            return Ok(from_limbs(digits(&b[..b.len() / 8 * 8])));
        }
        let o = self.obj(p)?;
        if o.tag() != TAG_MPZ {
            return Err("expected a number".to_string());
        }
        if !self.gmp {
            // Lean's own: header, then `bool sign, size_t size, uint32 *digits`, then the 32-bit digits
            let n = o.word(16)?;
            if o.bytes(8, 1)?[0] != 0 || n == 0 || n > (o.b.len() - o.at) as u64 / 4 {
                return Err("malformed big number".to_string());
            }
            let b = o.bytes(32, 4 * n as usize)?;
            let half = |i: usize| b.get(4 * i..4 * i + 4).map_or(0, |c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]));
            return Ok(from_limbs(
                (0..(n as usize).div_ceil(2)).map(|i| half(2 * i) as u64 | ((half(2 * i + 1) as u64) << 32)).collect(),
            ));
        }
        // GMP: header, then `int alloc, int size, limb *d`, then the limbs
        let size = o.bytes(12, 4)?;
        let n = i32::from_le_bytes([size[0], size[1], size[2], size[3]]);
        if n <= 0 {
            return Err("malformed big number".to_string());
        }
        Ok(from_limbs(digits(o.bytes(24, 8 * n as usize)?)))
    }

    // A `Nat` that is an index or a count.
    fn small(&self, p: u64) -> Result<u64, String> {
        match self.nat(p)?.small() {
            Some(n) => Ok(n),
            None => Err("a count past 64 bits".to_string()),
        }
    }
}

// ------------------------------------------------------------------------------------------- conversion

const NONE: u32 = u32::MAX;

// A value per object of a module (the index of a name, a level, a term), by the object's word.
struct Table(Vec<u32>);

impl Table {
    fn new(m: &Mem) -> Table {
        Table(vec![NONE; m.slots()])
    }
    fn get(&self, m: &Mem, p: u64) -> Option<u32> {
        match m.slot(p).map(|s| self.0[s]) {
            Some(NONE) | None => None,
            x => x,
        }
    }
    fn set(&mut self, m: &Mem, p: u64, x: u32) {
        if let Some(s) = m.slot(p) {
            self.0[s] = x;
        }
    }
}

fn obj(kv: Vec<(&'static str, Json)>) -> Json {
    Json::Obj(kv.into_iter().map(|(k, v)| (Cow::Borrowed(k), v)).collect())
}

fn ids(v: &[u32]) -> Json {
    Json::Arr(v.iter().map(|i| Json::Num(*i as u64)).collect())
}

// A term object, its children as pointers.
enum Node {
    BVar(u64),
    Sort(u64),
    Const(u64, u64),
    App(u64, u64),
    Bind(bool, u64, u64), // a lambda (true) or a Pi: type, body
    Let(u64, u64, u64),
    Lit(u64),
    MData(u64),
    Proj(u64, u64, u64),
}

fn node(m: &Mem, p: u64) -> Result<Node, String> {
    let (t, c) = m.any_ctor(p)?;
    let shape =
        |n: usize, s: usize| if c.n == n && c.o.size() >= 8 + 8 * n + s { Ok(()) } else { Err("malformed term") };
    Ok(match t {
        0 => {
            shape(1, 8)?;
            Node::BVar(c.field(0)?)
        }
        3 => {
            shape(1, 8)?;
            Node::Sort(c.field(0)?)
        }
        4 => {
            shape(2, 8)?;
            Node::Const(c.field(0)?, c.field(1)?)
        }
        5 => {
            shape(2, 8)?;
            Node::App(c.field(0)?, c.field(1)?)
        }
        6 | 7 => {
            shape(3, 9)?;
            if c.byte(8)? > 3 {
                return Err("unknown binder annotation".to_string());
            }
            Node::Bind(t == 6, c.field(1)?, c.field(2)?)
        }
        8 => {
            shape(4, 9)?;
            c.flag(8)?;
            Node::Let(c.field(1)?, c.field(2)?, c.field(3)?)
        }
        9 => {
            shape(1, 8)?;
            Node::Lit(c.field(0)?)
        }
        10 => {
            shape(2, 8)?;
            Node::MData(c.field(1)?)
        }
        11 => {
            shape(3, 8)?;
            Node::Proj(c.field(0)?, c.field(1)?, c.field(2)?)
        }
        1 | 2 => return Err("a free variable or a metavariable in a declaration".to_string()),
        _ => return Err("malformed term".to_string()),
    })
}

// Where a constant is in the replay: not reached, waiting for what it uses, added.
#[derive(Clone, Copy, PartialEq)]
enum State {
    Todo,
    Busy,
    Done,
}

// A constant of the module: its `ConstantInfo` constructor, its value and its name.
struct Const {
    kind: u8, // the `ConstantInfo` constructor: axiom, defn, thm, opaque, quot, induct, ctor, rec
    val: u64, // the `...Val` structure
    name: u32,
}

// A unit of the replay: one constant, an inductive block (its types, constructors, recursors) or the quotient.
enum Unit {
    One(usize),
    Block(Vec<usize>, Vec<usize>, Vec<usize>),
    Quot(Vec<usize>),
}

impl Unit {
    fn members(&self) -> Vec<usize> {
        match self {
            Unit::One(i) => vec![*i],
            Unit::Block(t, c, r) => t.iter().chain(c).chain(r).copied().collect(),
            Unit::Quot(v) => v.clone(),
        }
    }
}

// Reads one module into the loader.
struct Conv<'a> {
    m: &'a Mem,
    ld: &'a mut Loader,
    ix: &'a mut HashMap<String, u32>, // names already in `ld.names`, across modules
    thm_all: &'a mut HashMap<u32, Vec<u32>>, // the `all` field of the theorems added, across modules
    names: Table,                     // this module's name, level and term objects already read
    levels: Table,
    terms: Table,
    seen: Table, // the objects `uses` has visited, by the number of the call
    calls: u32,
    consts: Vec<Const>,
    by_name: HashMap<u32, usize>,
    state: Vec<State>,
    recs_of: HashMap<u32, Vec<usize>>, // the recursors whose block has this type
}

impl<'a> Conv<'a> {
    fn name(&mut self, p: u64) -> Result<u32, String> {
        if p == 1 {
            return Ok(0); // anonymous
        }
        if let Some(i) = self.names.get(self.m, p) {
            return Ok(i);
        }
        // down the prefixes to one already read, then back up
        let mut chain = Vec::new();
        let mut q = p;
        while q != 1 && self.names.get(self.m, q).is_none() {
            let (t, c) = self.m.ctor(q, 2, 8)?;
            if t != 1 && t != 2 {
                return Err("malformed name".to_string());
            }
            chain.push((t, c.field(1)?, q));
            q = c.field(0)?;
        }
        let mut s = match self.names.get(self.m, q) {
            Some(i) => Some(self.ld.names[i as usize].clone()),
            None => None,
        };
        while let Some((t, x, q)) = chain.pop() {
            let part = if t == 1 { name_component(&self.m.string(x)?) } else { self.m.nat(x)?.to_decimal() };
            let full = match s {
                None => part,
                Some(pre) => format!("{}.{}", pre, part),
            };
            let i = match self.ix.get(&full) {
                Some(&i) => i,
                None => {
                    let i = self.ld.names.len() as u32;
                    self.ld.names.push(full.clone());
                    self.ix.insert(full.clone(), i);
                    i
                }
            };
            self.names.set(self.m, q, i);
            if q == p {
                return Ok(i);
            }
            s = Some(full);
        }
        Err("malformed name".to_string())
    }

    fn names(&mut self, p: u64) -> Result<Vec<u32>, String> {
        let mut v = Vec::new();
        for n in self.m.list(p)? {
            v.push(self.name(n)?);
        }
        Ok(v)
    }

    fn level(&mut self, p: u64, depth: u32) -> Result<u32, String> {
        if p == 1 {
            return Ok(0); // zero, as a scalar
        }
        if let Some(i) = self.levels.get(self.m, p) {
            return Ok(i);
        }
        if depth > 10_000 {
            return Err("universe level too deep".to_string());
        }
        let (t, c) = self.m.any_ctor(p)?;
        let l = match (t, c.n) {
            (0, 0) => return Ok(0),
            (1, 1) => {
                let a = self.level(c.field(0)?, depth + 1)? as usize;
                lsucc(&self.ld.levels[a])
            }
            (2 | 3, 2) => {
                let a = self.level(c.field(0)?, depth + 1)? as usize;
                let b = self.level(c.field(1)?, depth + 1)? as usize;
                let (a, b) = (&self.ld.levels[a], &self.ld.levels[b]);
                if t == 2 {
                    lmax(a, b)
                } else {
                    limax(a, b)
                }
            }
            (4, 1) => Level::Param(self.name(c.field(0)?)?),
            (5, 1) => return Err("a universe metavariable in a declaration".to_string()),
            _ => return Err("malformed universe level".to_string()),
        };
        let i = self.ld.levels.len() as u32;
        self.ld.levels.push(l);
        self.levels.set(self.m, p, i);
        Ok(i)
    }

    // The term `p`, as an index into the loader's terms; bottom-up with an explicit stack (terms can be deep).
    fn term(&mut self, p: u64) -> Result<u32, String> {
        if let Some(i) = self.terms.get(self.m, p) {
            return Ok(i);
        }
        let mut stack = vec![p];
        while let Some(&q) = stack.last() {
            if self.terms.get(self.m, q).is_some() {
                stack.pop();
                continue;
            }
            let n = node(self.m, q)?;
            let (kids, nk) = match n {
                Node::App(a, b) | Node::Bind(_, a, b) => ([a, b, 0], 2),
                Node::Let(a, b, c) => ([a, b, c], 3),
                Node::MData(a) | Node::Proj(_, _, a) => ([a, 0, 0], 1),
                _ => ([0; 3], 0),
            };
            let mut ks = [0u32; 3];
            let mut missing = false;
            for i in 0..nk {
                match self.terms.get(self.m, kids[i]) {
                    Some(t) => ks[i] = t,
                    None => {
                        stack.push(kids[i]);
                        missing = true;
                    }
                }
            }
            if missing {
                continue;
            }
            stack.pop();
            let k = |i: usize| ks[i];
            let raw = match n {
                Node::BVar(i) => match self.m.small(i)? {
                    i if i <= u32::MAX as u64 / 2 => Raw::BVar(i as u32),
                    _ => return Err("bound variable index too large".to_string()),
                },
                Node::Sort(l) => Raw::Sort(self.level(l, 0)?),
                Node::Const(n, us) => {
                    let n = self.name(n)?;
                    let mut ls = Vec::new();
                    for l in self.m.list(us)? {
                        ls.push(self.level(l, 0)?);
                    }
                    Raw::Const(n, ls)
                }
                Node::App(..) => Raw::App(k(0), k(1)),
                Node::Bind(true, ..) => Raw::Lam(k(0), k(1)),
                Node::Bind(false, ..) => Raw::Pi(k(0), k(1)),
                Node::Let(..) => Raw::Let(k(0), k(1), k(2)),
                Node::MData(_) => {
                    // the metadata is not part of the term
                    self.terms.set(self.m, q, k(0));
                    continue;
                }
                Node::Proj(s, i, _) => {
                    let s = self.name(s)?;
                    match self.m.small(i)? {
                        i if i <= u32::MAX as u64 => Raw::Proj(s, i as u32, k(0)),
                        _ => return Err("projection index too large".to_string()),
                    }
                }
                Node::Lit(l) => {
                    let (t, c) = self.m.ctor(l, 1, 0)?;
                    match t {
                        0 => Raw::Nat(self.m.nat(c.field(0)?)?),
                        1 => Raw::Str(Rc::new(self.m.string(c.field(0)?)?)),
                        2 if self.m.v5 => Raw::Bytes(Rc::new(self.m.sarray(c.field(0)?)?.to_vec())),
                        _ => return Err("unknown literal".to_string()),
                    }
                }
            };
            let i = self.ld.built.len() as u32;
            self.ld.push_term(raw)?;
            self.terms.set(self.m, q, i);
        }
        self.terms.get(self.m, p).ok_or_else(|| "malformed term".to_string())
    }

    // The constants the terms `roots` use (and need, for literals), as Lean's replay and `leanexport` find them. A term
    // already built has all of its constants declared, so is not visited again.
    fn uses(&mut self, roots: &[u64], out: &mut Vec<u32>) -> Result<(), String> {
        self.calls += 1;
        let call = self.calls;
        let mut stack: Vec<u64> = roots.to_vec();
        while let Some(p) = stack.pop() {
            if self.seen.get(self.m, p) == Some(call) {
                continue;
            }
            self.seen.set(self.m, p, call);
            if let Some(i) = self.terms.get(self.m, p) {
                if self.ld.built[i as usize].is_some() {
                    continue;
                }
            }
            match node(self.m, p)? {
                Node::Const(n, _) => out.push(self.name(n)?),
                Node::Proj(n, _, e) => {
                    out.push(self.name(n)?);
                    stack.push(e);
                }
                Node::App(a, b) | Node::Bind(_, a, b) => stack.extend([a, b]),
                Node::Let(a, b, c) => stack.extend([a, b, c]),
                Node::MData(a) => stack.push(a),
                Node::Lit(l) => {
                    let names: &[&str] = match self.m.ctor(l, 1, 0)?.0 {
                        0 => &["Nat"],
                        1 => &["Char.ofNat", "String.ofList", "String", "ByteArray", "UInt8.ofNat"],
                        _ => &["ByteArray", "UInt8.ofNat"],
                    };
                    out.extend(names.iter().filter_map(|n| self.ix.get(*n)));
                }
                Node::BVar(_) | Node::Sort(_) => {}
            }
        }
        Ok(())
    }

    // ConstantVal: name, universe parameters, type.
    fn cval(&mut self, val: u64, n: usize, scalars: usize) -> Result<(Ctor<'a>, u32, Vec<u32>, u64), String> {
        let m = self.m;
        let (_, v) = m.ctor(val, n, scalars)?;
        let (_, cv) = m.ctor(v.field(0)?, 3, 0)?;
        let (name, lps, ty) = (cv.field(0)?, cv.field(1)?, cv.field(2)?);
        let name = self.name(name)?;
        let lps = self.names(lps)?;
        Ok((v, name, lps, ty))
    }

    // The shape of each kind's `...Val`: pointer fields and scalar bytes.
    fn shape(&self, kind: u8) -> (usize, usize) {
        match kind {
            0 => (1, 1),
            1 => (4, 1),
            2 => (3, 0),
            3 => (3, 1),
            4 => (1, 1),
            5 => (6, if self.m.v5 { 7 } else { 3 }),
            6 => (5, 1),
            _ => (7, 2),
        }
    }

    fn fields(&mut self, i: usize) -> Result<(Ctor<'a>, u32, Vec<u32>, u64), String> {
        let (n, s) = self.shape(self.consts[i].kind);
        let val = self.consts[i].val;
        self.cval(val, n, s)
    }

    // The unit constant `i` belongs to.
    fn unit(&mut self, i: usize) -> Result<Unit, String> {
        let find = |c: &Self, n: u32, kind: u8| match c.by_name.get(&n) {
            Some(&j) if c.consts[j].kind == kind => Ok(j),
            _ => Err(format!("`{}` is not a constant of this module of the expected kind", c.ld.names[n as usize])),
        };
        match self.consts[i].kind {
            4 => {
                let mut v = Vec::new();
                for n in ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] {
                    match self.ix.get(n) {
                        Some(&k) => v.push(find(self, k, 4)?),
                        None => return Err(format!("the quotient without `{}`", n)),
                    }
                }
                if !v.contains(&i) {
                    return Err(format!(
                        "`{}` is not a quotient constant",
                        self.ld.names[self.consts[i].name as usize]
                    ));
                }
                Ok(Unit::Quot(v))
            }
            5..=7 => {
                // the block's first type: the type itself, a constructor's type, a recursor's first type
                let first = match self.consts[i].kind {
                    6 => {
                        let (v, ..) = self.fields(i)?;
                        let t = v.field(1)?;
                        let t = self.name(t)?;
                        find(self, t, 5)?
                    }
                    7 => {
                        let (v, ..) = self.fields(i)?;
                        let all = v.field(1)?;
                        let all = self.names(all)?;
                        match all.first() {
                            Some(&t) => find(self, t, 5)?,
                            None => return Err("a recursor of no type".to_string()),
                        }
                    }
                    _ => i,
                };
                let (v, ..) = self.fields(first)?;
                let all = v.field(3)?;
                let all = self.names(all)?;
                let (mut types, mut ctors, mut recs) = (Vec::new(), Vec::new(), Vec::new());
                for t in &all {
                    let j = find(self, *t, 5)?;
                    types.push(j);
                    let (v, ..) = self.fields(j)?;
                    let cs = v.field(4)?;
                    for c in self.names(cs)? {
                        ctors.push(find(self, c, 6)?);
                    }
                    for r in self.recs_of.get(t).cloned().unwrap_or_default() {
                        if !recs.contains(&r) {
                            recs.push(r);
                        }
                    }
                }
                if !types.contains(&i) && !ctors.contains(&i) && !recs.contains(&i) {
                    return Err(format!("`{}` is not in its own block", self.ld.names[self.consts[i].name as usize]));
                }
                Ok(Unit::Block(types, ctors, recs))
            }
            _ => Ok(Unit::One(i)),
        }
    }

    // The constants a unit uses, outside of itself.
    fn unit_uses(&mut self, u: &Unit) -> Result<Vec<u32>, String> {
        let mut roots = Vec::new();
        let mut out = Vec::new();
        for i in u.members() {
            let kind = self.consts[i].kind;
            let (v, _, _, ty) = self.fields(i)?;
            roots.push(ty);
            match kind {
                1..=3 => roots.push(v.field(1)?),
                7 => {
                    let rules = v.field(6)?;
                    for r in self.m.list(rules)? {
                        let (_, rule) = self.m.ctor(r, 3, 0)?;
                        roots.push(rule.field(2)?);
                    }
                }
                _ => {}
            }
        }
        if matches!(u, Unit::Quot(_)) {
            if let Some(&eq) = self.ix.get("Eq") {
                out.push(eq);
            }
        }
        self.uses(&roots, &mut out)?;
        Ok(out)
    }

    // Replays constant `i` after what it uses, as Lean's replay, with an explicit stack.
    fn replay(&mut self, i: usize) -> Result<(), String> {
        let mut stack: Vec<(Unit, Vec<u32>, usize)> = Vec::new();
        self.enter(i, &mut stack)?;
        while let Some(top) = stack.last_mut() {
            if top.2 < top.1.len() {
                let n = top.1[top.2];
                top.2 += 1;
                if let Some(&j) = self.by_name.get(&n) {
                    if self.state[j] == State::Todo {
                        self.enter(j, &mut stack)?;
                    }
                }
                continue;
            }
            let (u, ..) = stack.pop().unwrap();
            self.add(&u)?;
            for j in u.members() {
                self.state[j] = State::Done;
            }
        }
        Ok(())
    }

    fn enter(&mut self, i: usize, stack: &mut Vec<(Unit, Vec<u32>, usize)>) -> Result<(), String> {
        if self.state[i] != State::Todo {
            return Ok(());
        }
        let u = self.unit(i)?;
        for j in u.members() {
            if self.state[j] != State::Todo {
                return Err(format!("`{}` is in two blocks", self.ld.names[self.consts[j].name as usize]));
            }
            self.state[j] = State::Busy;
        }
        let uses = self.unit_uses(&u)?;
        stack.push((u, uses, 0));
        Ok(())
    }

    // Hands the unit to the loader, as the declaration records of an export.
    fn add(&mut self, u: &Unit) -> Result<(), String> {
        match u {
            Unit::One(i) => {
                let kind = self.consts[*i].kind;
                let (v, name, lps, ty) = self.fields(*i)?;
                let (value, b0) = match kind {
                    1..=3 => (v.field(1)?, if kind == 2 { 0 } else { v.byte(0)? }),
                    _ => (0, v.flag(0)? as u8),
                };
                let (hints, all) = match kind {
                    1 => (v.field(2)?, v.field(3)?),
                    2 | 3 => (0, v.field(2)?),
                    _ => (0, 1),
                };
                let mut rec = vec![("levelParams", ids(&lps)), ("name", Json::Num(name as u64))];
                let all = self.names(all)?;
                let ty = self.term(ty)?;
                rec.push(("type", Json::Num(ty as u64)));
                let key = match kind {
                    0 => {
                        rec.push(("isUnsafe", Json::Bool(b0 == 1)));
                        "axiom"
                    }
                    1 => {
                        let h = match hints {
                            1 => Json::Str("opaque".to_string()),
                            3 => Json::Str("abbrev".to_string()),
                            p => {
                                let (t, c) = self.m.ctor(p, 0, 4)?;
                                let b = c.o.bytes(8, 4)?;
                                if t != 2 {
                                    return Err("malformed reducibility hints".to_string());
                                }
                                obj(vec![("regular", Json::Num(u32::from_le_bytes([b[0], b[1], b[2], b[3]]) as u64))])
                            }
                        };
                        rec.push(("hints", h));
                        let safety = ["unsafe", "safe", "partial"].get(b0 as usize).ok_or("unknown safety")?;
                        rec.push(("safety", Json::Str(safety.to_string())));
                        "def"
                    }
                    2 => "thm",
                    _ => {
                        if b0 > 1 {
                            return Err("a Bool that is neither 0 nor 1".to_string());
                        }
                        rec.push(("isUnsafe", Json::Bool(b0 == 1)));
                        "opaque"
                    }
                };
                if (kind == 0 || kind == 2) && self.duplicate(kind, name, &lps, ty, &all)? {
                    return Ok(());
                }
                if kind == 2 {
                    self.thm_all.insert(name, all.clone());
                }
                if kind != 0 {
                    rec.push(("all", ids(&all)));
                    let value = self.term(value)?;
                    rec.push(("value", Json::Num(value as u64)));
                }
                self.ld.line(&obj(vec![(key, obj(rec))]))
            }
            Unit::Quot(v) => {
                for i in v {
                    let (c, name, lps, ty) = self.fields(*i)?;
                    let kind =
                        ["type", "ctor", "lift", "ind"].get(c.byte(0)? as usize).ok_or("unknown quotient kind")?;
                    let ty = self.term(ty)?;
                    let rec = vec![
                        ("kind", Json::Str(kind.to_string())),
                        ("levelParams", ids(&lps)),
                        ("name", Json::Num(name as u64)),
                        ("type", Json::Num(ty as u64)),
                    ];
                    self.ld.line(&obj(vec![("quot", obj(rec))]))?;
                }
                Ok(())
            }
            Unit::Block(types, ctors, recs) => {
                let (mut ts, mut cs, mut rs) = (Vec::new(), Vec::new(), Vec::new());
                let v5 = self.m.v5;
                for i in types {
                    let (v, name, lps, ty) = self.fields(*i)?;
                    let (np, ni, all, ctors, nn) = (v.field(1)?, v.field(2)?, v.field(3)?, v.field(4)?, v.field(5)?);
                    let flags: Vec<bool> = (0..if v5 { 7 } else { 3 }).map(|k| v.flag(k)).collect::<Result<_, _>>()?;
                    let mut rec = vec![
                        ("all", ids(&self.names(all)?)),
                        ("ctors", ids(&self.names(ctors)?)),
                        ("isRec", Json::Bool(flags[0])),
                        ("isUnsafe", Json::Bool(flags[1])),
                        ("levelParams", ids(&lps)),
                        ("name", Json::Num(name as u64)),
                        ("numIndices", Json::Num(self.m.small(ni)?)),
                        ("numNested", Json::Num(self.m.small(nn)?)),
                        ("numParams", Json::Num(self.m.small(np)?)),
                        ("type", Json::Num(self.term(ty)? as u64)),
                    ];
                    if v5 {
                        for (k, f) in ["isImpredicative", "isK", "hasProjections", "hasEta", "hasLargeElim"]
                            .iter()
                            .zip(&flags[2..])
                        {
                            rec.push((k, Json::Bool(*f)));
                        }
                    } else {
                        rec.push(("isReflexive", Json::Bool(flags[2])));
                    }
                    ts.push(obj(rec));
                }
                for i in ctors {
                    let (v, name, lps, ty) = self.fields(*i)?;
                    let (ind, cidx, np, nf, u) = (v.field(1)?, v.field(2)?, v.field(3)?, v.field(4)?, v.flag(0)?);
                    cs.push(obj(vec![
                        ("cidx", Json::Num(self.m.small(cidx)?)),
                        ("induct", Json::Num(self.name(ind)? as u64)),
                        ("isUnsafe", Json::Bool(u)),
                        ("levelParams", ids(&lps)),
                        ("name", Json::Num(name as u64)),
                        ("numFields", Json::Num(self.m.small(nf)?)),
                        ("numParams", Json::Num(self.m.small(np)?)),
                        ("type", Json::Num(self.term(ty)? as u64)),
                    ]));
                }
                for i in recs {
                    let (v, name, lps, ty) = self.fields(*i)?;
                    let f: Vec<u64> = (1..7).map(|k| v.field(k)).collect::<Result<_, _>>()?;
                    let (k, u) = (v.flag(0)?, v.flag(1)?);
                    let mut rules = Vec::new();
                    for r in self.m.list(f[5])? {
                        let (_, rule) = self.m.ctor(r, 3, 0)?;
                        let (c, nf, rhs) = (rule.field(0)?, rule.field(1)?, rule.field(2)?);
                        rules.push(obj(vec![
                            ("ctor", Json::Num(self.name(c)? as u64)),
                            ("nfields", Json::Num(self.m.small(nf)?)),
                            ("rhs", Json::Num(self.term(rhs)? as u64)),
                        ]));
                    }
                    rs.push(obj(vec![
                        ("all", ids(&self.names(f[0])?)),
                        ("isUnsafe", Json::Bool(u)),
                        ("k", Json::Bool(k)),
                        ("levelParams", ids(&lps)),
                        ("name", Json::Num(name as u64)),
                        ("numIndices", Json::Num(self.m.small(f[2])?)),
                        ("numMinors", Json::Num(self.m.small(f[4])?)),
                        ("numMotives", Json::Num(self.m.small(f[3])?)),
                        ("numParams", Json::Num(self.m.small(f[1])?)),
                        ("rules", Json::Arr(rules)),
                        ("type", Json::Num(self.term(ty)? as u64)),
                    ]));
                }
                let block = obj(vec![("ctors", Json::Arr(cs)), ("recs", Json::Arr(rs)), ("types", Json::Arr(ts))]);
                self.ld.line(&obj(vec![("inductive", block)]))
            }
        }
    }

    // Is the theorem one an earlier module has added? As Lean's import, two modules may have the same theorem: the
    // same statement, universe parameters and `all` (and possibly other proofs; the first one is checked). Any
    // other constant already added is an error.
    // A theorem or an axiom already declared by an earlier module: as Lean's import (`subsumesInfo`), with the same
    // name, type and universe parameters, a theorem stands for a theorem of the same block, or for an axiom of its own
    // name (and an axiom for such a theorem); an axiom for an axiom whose type is plainly a proposition. The first
    // stays: a theorem that Lean would put in place of an axiom is not checked, and the axiom is still counted.
    // Anything else is an error. True if the constant is to be left out.
    fn duplicate(&mut self, kind: u8, name: u32, lps: &[u32], ty: u32, all: &[u32]) -> Result<bool, String> {
        let id = match self.ld.env.find(&self.ld.names[name as usize]) {
            Some(id) => id,
            None => return Ok(false),
        };
        let c = &self.ld.env.consts[id as usize];
        let ty = self.ld.built[ty as usize].as_ref();
        let sig = c.lparams.len() == lps.len()
            && c.lparams.iter().zip(lps).all(|(a, b)| *a == self.ld.names[*b as usize])
            && ty.is_some_and(|t| expr_eq(&c.ty, t));
        let ok = sig
            && match (&c.kind, kind) {
                (Kind::Thm(_), 2) => self.thm_all.get(&name).is_some_and(|a| a == all),
                (Kind::Axiom, 2) => all == [name],
                (Kind::Thm(_), _) => self.thm_all.get(&name).is_some_and(|a| a == &[name]),
                (Kind::Axiom, _) => ty.is_some_and(|t| self.prop_cheap(t)),
                _ => false,
            };
        if !ok {
            return Err(format!("`{}` is already declared, by an earlier module", self.ld.names[name as usize]));
        }
        Ok(true)
    }

    // Lean's `isPropCheap`: the type is `∀ ..., p xs...` where the type of `p` is `∀ args..., Prop`, as many `args`
    // as `xs`.
    fn prop_cheap(&self, ty: &E) -> bool {
        let mut t = ty;
        while let K::Pi(_, b) = &t.k {
            t = b;
        }
        let mut n = 0;
        while let K::App(f, _) = &t.k {
            t = f;
            n += 1;
        }
        let K::Const(p, _) = &t.k else { return false };
        let mut p = &self.ld.env.consts[*p as usize].ty;
        for _ in 0..n {
            match &p.k {
                K::Pi(_, b) => p = b,
                _ => return false,
            }
        }
        matches!(&p.k, K::Sort(l) if **l == Level::Zero)
    }

    // All of the module's safe constants, each after what it uses.
    fn module(&mut self, data: u64) -> Result<(), String> {
        let m = self.m;
        let (_, md) = m.any_ctor(data)?;
        if md.n < 5 {
            return Err("malformed module data".to_string());
        }
        let names = m.array(md.field(1)?)?;
        let consts = m.array(md.field(2)?)?;
        if names.len() != consts.len() {
            return Err("malformed module data".to_string());
        }
        for (n, c) in names.iter().zip(&consts) {
            let (kind, ci) = m.ctor(*c, 1, 0)?;
            if kind > 7 {
                return Err("unknown kind of constant".to_string());
            }
            let val = ci.field(0)?;
            let n2 = self.name(*n)?;
            self.consts.push(Const { kind, val, name: n2 });
            let i = self.consts.len() - 1;
            let (v, name, ..) = self.fields(i)?;
            if name != n2 {
                return Err(format!(
                    "`{}` is stored under the name `{}`",
                    self.ld.names[name as usize], self.ld.names[n2 as usize]
                ));
            }
            // unsafe and partial constants are left out, as by Lean's replay
            let skip = match kind {
                1 => v.byte(0)? != 1,
                0 | 3 | 6 => v.flag(0)?,
                5 => v.flag(1)?,
                7 => v.flag(1)?,
                _ => false,
            };
            if skip {
                self.consts.pop();
                continue;
            }
            if self.by_name.insert(name, i).is_some() {
                return Err(format!("`{}` is in the module twice", self.ld.names[name as usize]));
            }
            if kind == 7 {
                let (v, ..) = self.fields(i)?;
                let all = v.field(1)?;
                for t in self.names(all)? {
                    self.recs_of.entry(t).or_default().push(i);
                }
            }
        }
        self.state = vec![State::Todo; self.consts.len()];
        // As Lean's replay: what string and byte array literals reduce to, first.
        for n in ["String", "ByteArray", "UInt8.ofNat"] {
            if let Some(&i) = self.ix.get(n).and_then(|k| self.by_name.get(k)) {
                self.replay(i)?;
            }
        }
        for i in 0..self.consts.len() {
            self.replay(i)?;
        }
        Ok(())
    }
}

// ------------------------------------------------------------------------------------------- modules

struct Run {
    path: Vec<String>, // LEAN_PATH
    ix: HashMap<String, u32>,
    thm_all: HashMap<u32, Vec<u32>>,
    done: HashSet<String>,
    busy: HashSet<String>,
    version: Option<(u8, bool)>, // and whether big numbers are GMP's
}

// The module name `A.B.C` as its components.
fn components(name: &str) -> Vec<String> {
    name.split('.').map(|s| s.to_string()).collect()
}

impl Run {
    fn find(&self, module: &[String]) -> Result<String, String> {
        for dir in &self.path {
            let mut p = std::path::PathBuf::from(dir);
            for c in module {
                p.push(c);
            }
            p.set_extension("olean");
            if p.is_file() {
                return Ok(p.to_string_lossy().into_owned());
            }
        }
        Err(format!("module `{}` not found in LEAN_PATH", module.join(".")))
    }

    // The module in `file` (named `label`), after its imports.
    fn visit(&mut self, ld: &mut Loader, file: &str, label: &str) -> Result<(), String> {
        let key = match std::fs::canonicalize(file) {
            Ok(p) => p.to_string_lossy().into_owned(),
            Err(_) => return Err(format!("could not read {}", file)),
        };
        if self.done.contains(&key) {
            return Ok(());
        }
        if !self.busy.insert(key.clone()) {
            return Err(format!("`{}` imports itself", label));
        }
        let at = |e: String| format!("{}: {}", label, e);
        let (first, version, gmp) = read_part(file)?;
        if self.version.is_some_and(|v| v != (version, gmp)) {
            return Err(at("an .olean of another Lean version".to_string()));
        }
        let mut mem = Mem { parts: Vec::new(), v5: version == 5, gmp };
        mem.push(first);
        let root = |m: &Mem| -> Result<u64, String> {
            let p = m.parts.last().unwrap();
            u64_at(&p.bytes, p.start).ok_or_else(|| "truncated".to_string())
        };
        // the imports and whether the module is of the module system, from the first part
        let (imports, is_module) = {
            let data = root(&mem).map_err(at)?;
            let (_, md) = mem.any_ctor(data).map_err(at)?;
            if md.n < 5 {
                return Err(at("malformed module data".to_string()));
            }
            let is_module = md.flag(0).map_err(at)?;
            let mut imports = Vec::new();
            for i in mem.array(md.field(0).map_err(at)?).map_err(at)? {
                let (_, c) = mem.ctor(i, 1, 0).map_err(at)?;
                imports.push(module_name(&mem, c.field(0).map_err(at)?).map_err(at)?);
            }
            (imports, is_module)
        };
        // the version of the meta line decides the kernel's rules, as for an export
        if self.version.is_none() {
            let format = if version == 5 { "3.2.0" } else { "3.1.0" };
            let meta =
                obj(vec![("meta", obj(vec![("format", obj(vec![("version", Json::Str(format.to_string()))]))]))]);
            ld.line(&meta)?;
            self.version = Some((version, gmp));
        }
        for i in &imports {
            let f = self.find(i)?;
            self.visit(ld, &f, &i.join("."))?;
        }
        if is_module {
            for ext in ["server", "private"] {
                let (p, v, g) = read_part(&format!("{}.{}", file, ext))?;
                if (v, g) != (version, gmp) {
                    return Err(at("parts of other Lean versions".to_string()));
                }
                if p.base < mem.parts.last().map(|q| q.base + q.bytes.len() as u64).unwrap_or(0) {
                    return Err(at("parts that overlap".to_string()));
                }
                mem.push(p);
            }
        }
        let data = root(&mem).map_err(at)?;
        let mut c = Conv {
            m: &mem,
            ld,
            ix: &mut self.ix,
            thm_all: &mut self.thm_all,
            names: Table::new(&mem),
            levels: Table::new(&mem),
            terms: Table::new(&mem),
            seen: Table::new(&mem),
            calls: 0,
            consts: Vec::new(),
            by_name: HashMap::new(),
            state: Vec::new(),
            recs_of: HashMap::new(),
        };
        c.module(data).map_err(at)?;
        self.busy.remove(&key);
        self.done.insert(key);
        Ok(())
    }
}

// An imported module's name, as its components (no escaping: they are file names).
fn module_name(m: &Mem, mut p: u64) -> Result<Vec<String>, String> {
    let mut v = Vec::new();
    while p != 1 {
        let (t, c) = m.ctor(p, 2, 8)?;
        v.push(match t {
            1 => m.string(c.field(1)?)?,
            2 => m.nat(c.field(1)?)?.to_decimal(),
            _ => return Err("malformed name".to_string()),
        });
        p = c.field(0)?;
    }
    v.reverse();
    if v.is_empty() || v.iter().any(|c| c.is_empty() || c == "." || c == ".." || c.contains('/')) {
        return Err("an import that is not a module name".to_string());
    }
    Ok(v)
}

// Checks the modules `targets` (names, found in LEAN_PATH, or `.olean` files) with everything they import.
pub fn check(targets: Vec<String>, jobs: usize, axioms: Option<Vec<String>>) -> Result<(usize, String), String> {
    in_parts(targets, jobs, axioms, check_part)
}

fn check_part(
    targets: &[String],
    part: (usize, usize),
    axioms: Option<Vec<String>>,
) -> Result<(usize, String), (usize, String)> {
    let path = match std::env::var("LEAN_PATH") {
        Ok(p) => p.split(':').filter(|d| !d.is_empty()).map(|d| d.to_string()).collect(),
        Err(_) => Vec::new(),
    };
    let mut run = Run {
        path,
        ix: HashMap::new(),
        thm_all: HashMap::new(),
        done: HashSet::new(),
        busy: HashSet::new(),
        version: None,
    };
    let mut ld = Loader::new(part);
    for t in targets {
        let r = if t.ends_with(".olean") {
            run.visit(&mut ld, t, t)
        } else {
            run.find(&components(t)).and_then(|f| run.visit(&mut ld, &f, t))
        };
        r.map_err(|e| (ld.decls, e))?;
    }
    ld.finish(axioms).map_err(|e| (ld.decls, e))
}
