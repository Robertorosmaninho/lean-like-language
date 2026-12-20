// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// Which definitions the kernel may compute natively on literals.
//
// The kernel computes `Nat.add 2 2` as 4 by arbitrary-precision arithmetic instead of unfolding the definition. That
// is only sound if the definition called `Nat.add` is addition: a prelude where `Nat.add n m := 0` would otherwise
// prove `False` (the Kernel Arena's `bad-prelude/nat-add-native`). Lean's kernel assumes a benign prelude; lll
// certifies each operation when it is defined, before it is in the environment (so its own native computation cannot
// vouch for it), and computes natively only what passed. Anything else stays an ordinary definition that the kernel
// unfolds, which is sound.
//
// - Structural operations (`add`, `sub`, `mul`, `pow`, `beq`, `ble`, `shiftLeft`, `shiftRight`): their recurrence
//   equations hold definitionally on variables (as in Lean4Lean and con-leche), with the operations they are stated
//   with already certified, and `Nat` is the standard inductive. By induction on the literal, the definition agrees
//   with the native computation.
// - Well-founded ones (`div`, `mod`, `gcd`, `land`, `lor`, `xor`), and `ByteArray.size` and `ByteArray.getAsNat!`
//   (Lean 4.38): the definition, with everything it depends on, must be exactly one of a Lean release's (a SHA-256
//   fingerprint of the closure, see `KNOWN`), or, for the first ones, lll's own prelude.

use crate::kernel::*;
use std::collections::HashMap;
use std::rc::Rc;

// Fingerprints of the well-founded operations of Lean releases, as their own kernels compute them natively: taken from
// exports of each release's `Init` (`LLL_PRIMITIVES=1 lll export FILE` prints them).
const KNOWN: [(&str, &str, &str); 24] = [
    ("Nat.div", "7ff25baf47b2ba3b35b71c794fd316a53089faa2f8e8134dd2d458162bbac7ae", "4.33.1"),
    ("Nat.mod", "64e1485e4df18f9c7f507f738a1262543c0644192bbca44b9348beeab616767a", "4.33.1"),
    ("Nat.gcd", "1cda39a981816e3f764f4ba6b4909db3a7ec305cd1dd904ec0d6dd7612a10c6a", "4.33.1"),
    ("Nat.land", "f538747874a38fb1f8498a2519af740f852cd2d413ebf080422883814c5863a3", "4.33.1"),
    ("Nat.lor", "ac99ad19d0d1044cf9eee65b528d589b5de874850a48accc40f1fac7be8f3d01", "4.33.1"),
    ("Nat.xor", "31b4825bb468bf6487b1338ca0eafb4e6d455276c8d9527c0368f75ba4a30f12", "4.33.1"),
    // 4.35.0's `div` and `mod` are 4.37.1's.
    ("Nat.gcd", "a6171a2b2b398ce44773e921a430ed3a6c8aa26b8d1ae2016b6ba1d9e01e7082", "4.35.0"),
    ("Nat.land", "ee0382f55cba9374f62db85d01b2abfa007955344648cf062f43e7fd02c2772c", "4.35.0"),
    ("Nat.lor", "2c5a7f7d2e875e3f20654f81b10babb6db376816fd2c788d3d0ecbcdb385c95b", "4.35.0"),
    ("Nat.xor", "28fd91129d2a6faf054990138bfbc0e097e58e091e5a631b7a9fe86cffbb82ce", "4.35.0"),
    ("Nat.div", "9bbbd5a07f0e626ed3c6e43cbce81ae6d946e1135a00db02426b8138722f4cb4", "4.37.1"),
    ("Nat.mod", "c8d1117c602b788aeba6831460883542098f9f1cdb763f31f215ea306b90ecb6", "4.37.1"),
    ("Nat.gcd", "99dc710ba1369943dbf707c7e77286b72da6d903dc10ac5450834a3caa2b680d", "4.37.1"),
    ("Nat.land", "060f68a7a7824fabb4c4267735c27547ada2896149f114c8b93aaa0b24b73043", "4.37.1"),
    ("Nat.lor", "3bd4dad0c3b263d5265224f45c9fc37617ca2a612942378df5207ca52326994d", "4.37.1"),
    ("Nat.xor", "f02cfeafd24a808e723c97365a14e94bcb9163a5dac7b12190a128ee8ab6988a", "4.37.1"),
    ("Nat.div", "da2f1cf6159acab8fc773e47461189b4d35f9c64b905ed15654213be4615558d", "4.38.0-rc1"),
    ("Nat.mod", "4d19b470e9db52b21400756fa7c37edb582f3baf88467c2ca61ff614a497bcb1", "4.38.0-rc1"),
    ("Nat.gcd", "b156dc8c1aab7a531f3aff41a8638bd07fc849b2a3abf5999dbd9ce4294428e8", "4.38.0-rc1"),
    ("Nat.land", "ae810a4276a71d113a7fbe6e800dbac7d93d0a8d52549d8e04f9ced879d311c1", "4.38.0-rc1"),
    ("Nat.lor", "bad4a0e8608027e6a24fce09e6606f1b38815ea1ccf8220d0c42126bd2216645", "4.38.0-rc1"),
    ("Nat.xor", "9cf33384461070a61e427cd2701fe9b0a61098160324872e48c35522c10fad12", "4.38.0-rc1"),
    ("ByteArray.size", "c503f532057673ee6172c25601572be62cc1f236d44dffc30bdcc0fa9875ac1f", "4.38.0-rc1"),
    ("ByteArray.getAsNat!", "d8830916f38c614b115b4da6f1a53d18493732a613aca67d21f1d36f605873e7", "4.38.0-rc1"),
];

impl Env {
    fn nat_std(&self) -> bool {
        if self.nat == NONE || self.nat_zero == NONE || self.nat_succ == NONE {
            return false;
        }
        let n = &self.consts[self.nat as usize];
        let natc = mk_const0(self.nat);
        let iv = match &n.kind {
            Kind::Ind(iv) => iv,
            _ => return false,
        };
        n.lparams.is_empty()
            && expr_eq(&n.ty, &mk_sort(lsucc(&Level::Zero)))
            && iv.nparams == 0
            && iv.nindices == 0
            && iv.all.len() == 1
            && iv.ctors == [self.nat_zero, self.nat_succ]
            && expr_eq(&self.consts[self.nat_zero as usize].ty, &natc)
            && expr_eq(&self.consts[self.nat_succ as usize].ty, &mk_pi(natc.clone(), natc))
    }

    fn bool_std(&self) -> bool {
        if self.bool_true == NONE || self.bool_false == NONE {
            return false;
        }
        let ind = match (&self.consts[self.bool_false as usize].kind, &self.consts[self.bool_true as usize].kind) {
            (Kind::Ctor(a, 0, 0, 0), Kind::Ctor(b, 1, 0, 0)) if a == b => *a,
            _ => return false,
        };
        let b = &self.consts[ind as usize];
        let ok_ind = match &b.kind {
            Kind::Ind(iv) => iv.ctors == [self.bool_false, self.bool_true] && iv.nparams == 0 && iv.nindices == 0,
            _ => false,
        };
        let bt = mk_const0(ind);
        ok_ind
            && b.lparams.is_empty()
            && expr_eq(&b.ty, &mk_sort(lsucc(&Level::Zero)))
            && expr_eq(&self.consts[self.bool_false as usize].ty, &bt)
            && expr_eq(&self.consts[self.bool_true as usize].ty, &bt)
    }

    // The constant `name`, if it is computed natively.
    fn native(&self, name: &str) -> Option<E> {
        let id = self.find(name)?;
        if self.nat_ops.iter().any(|(c, _)| *c == id) {
            Some(mk_const0(id))
        } else {
            None
        }
    }

    // The native operation (`NAT_OPS` index) the definition `name := val : ty` may stand for, checked before it is added.
    pub fn certify_nat_op(&self, name: &str, nlparams: usize, ty: &E, val: &E) -> Option<u32> {
        let op = NAT_OPS.iter().position(|n| *n == name)? as u32;
        if op >= OP_BYTES_SIZE && !self.renovated {
            return None; // byte array literals are Lean 4.38's: there is nothing to compute before
        }
        let ok = nlparams == 0 && self.nat_std() && self.certify(op, ty, val, name);
        if !ok && !self.trusted {
            if !self.quiet {
                eprintln!(
                    "note: `{}` is not the standard definition: the kernel unfolds it instead of computing it",
                    name
                );
            }
            return None;
        }
        Some(op)
    }

    fn certify(&self, op: u32, ty: &E, val: &E, name: &str) -> bool {
        let nat = mk_const0(self.nat);
        if op >= OP_BYTES_SIZE {
            // `ByteArray → Nat` and `ByteArray → Nat → Nat`, pinned like the well-founded operations
            if self.byte_array == NONE {
                return false;
            }
            let bytes = mk_const0(self.byte_array);
            let want =
                if op == OP_BYTES_SIZE { mk_pi(bytes, nat.clone()) } else { mk_pi(bytes, mk_pi(nat.clone(), nat)) };
            return expr_eq(ty, &want) && self.known(name, ty, val);
        }
        let to_bool = op == 5 || op == 6;
        if to_bool && !self.bool_std() {
            return false;
        }
        let res = if to_bool { self.consts[self.bool_true as usize].ty.clone() } else { nat.clone() };
        if !expr_eq(ty, &mk_pi(nat.clone(), mk_pi(nat.clone(), res))) {
            return false;
        }
        match op {
            3 | 4 | 8 | 9 | 10 | 11 => return self.trusted || self.known(name, ty, val),
            _ => {}
        }
        let mut tc = Tc::new(self, 0);
        let x = mk_fvar(tc.new_fvar(nat.clone()));
        let y = mk_fvar(tc.new_fvar(nat.clone()));
        let zero = mk_const0(self.nat_zero);
        let s = |e: &E| mk_app(mk_const0(self.nat_succ), e.clone());
        let f = |a: &E, b: &E| mk_app(mk_app(val.clone(), a.clone()), b.clone());
        let app2 = |g: &E, a: &E, b: &E| mk_app(mk_app(g.clone(), a.clone()), b.clone());
        let (t, ff) = (mk_const0(self.bool_true), mk_const0(self.bool_false));
        let eqs: Vec<(E, E)> = match op {
            0 => vec![(f(&x, &zero), x.clone()), (f(&x, &s(&y)), s(&f(&x, &y)))],
            1 => {
                // `Nat.pred`, which the second equation is stated with, is certified here too
                let pred = match self.find("Nat.pred") {
                    Some(p) => p,
                    None => return false,
                };
                let pv = match &self.consts[pred as usize].kind {
                    Kind::Defn(v, _) if self.consts[pred as usize].lparams.is_empty() => v.clone(),
                    _ => return false,
                };
                if !expr_eq(&self.consts[pred as usize].ty, &mk_pi(nat.clone(), nat.clone())) {
                    return false;
                }
                let p = mk_const0(pred);
                vec![
                    (mk_app(pv.clone(), zero.clone()), zero.clone()),
                    (mk_app(pv, s(&x)), x.clone()),
                    (f(&x, &zero), x.clone()),
                    (f(&x, &s(&y)), mk_app(p, f(&x, &y))),
                ]
            }
            2 => {
                let add = match self.native("Nat.add") {
                    Some(a) => a,
                    None => return false,
                };
                vec![(f(&x, &zero), zero.clone()), (f(&x, &s(&y)), app2(&add, &f(&x, &y), &x))]
            }
            7 => {
                let mul = match self.native("Nat.mul") {
                    Some(m) => m,
                    None => return false,
                };
                vec![(f(&x, &zero), s(&zero)), (f(&x, &s(&y)), app2(&mul, &f(&x, &y), &x))]
            }
            5 => vec![
                (f(&zero, &zero), t.clone()),
                (f(&zero, &s(&y)), ff.clone()),
                (f(&s(&x), &zero), ff.clone()),
                (f(&s(&x), &s(&y)), f(&x, &y)),
            ],
            6 => vec![(f(&zero, &y), t.clone()), (f(&s(&x), &zero), ff.clone()), (f(&s(&x), &s(&y)), f(&x, &y))],
            12 => {
                let mul = match self.native("Nat.mul") {
                    Some(m) => m,
                    None => return false,
                };
                let two = s(&s(&zero));
                vec![(f(&x, &zero), x.clone()), (f(&x, &s(&y)), f(&app2(&mul, &two, &x), &y))]
            }
            13 => {
                let div = match self.native("Nat.div") {
                    Some(d) => d,
                    None => return false,
                };
                let two = s(&s(&zero));
                vec![(f(&x, &zero), x.clone()), (f(&x, &s(&y)), app2(&div, &f(&x, &y), &two))]
            }
            _ => return false,
        };
        for (l, r) in eqs {
            if !tc.is_def_eq(&l, &r) || tc.fatal.is_some() {
                return false;
            }
        }
        true
    }

    fn known(&self, name: &str, ty: &E, val: &E) -> bool {
        let fp = hex(&self.fingerprint(name, ty, val));
        if std::env::var("LLL_PRIMITIVES").is_ok() {
            eprintln!("fingerprint {} {}", name, fp);
        }
        KNOWN.iter().any(|(n, f, _)| *n == name && *f == fp.as_str())
    }

    // SHA-256 of the definition `name := val : ty` together with every constant it depends on, transitively: each by
    // name, kind and content (constants inside terms by name), sorted by name.
    fn fingerprint(&self, name: &str, ty: &E, val: &E) -> [u8; 32] {
        let mut h = Hashes { env: self, memo: HashMap::new() };
        let mut entries: Vec<(String, [u8; 32])> = Vec::new();
        let mut seen: HashMap<u32, ()> = HashMap::new();
        let mut todo: Vec<u32> = Vec::new();
        // terms with universe parameters by id, as positions (the fingerprint must not depend on the file's names);
        // kept alive, as the memo is by address
        let mut keep: Vec<E> = Vec::new();
        let mut pos = |e: &E, ps: &[u32]| -> E {
            if ps.is_empty() || !e.lp() {
                return e.clone();
            }
            let s: Vec<Level> = (0..ps.len() as u32).map(Level::Param).collect();
            let r = inst_lparams(e, ps, &s);
            keep.push(r.clone());
            r
        };
        let root = {
            let mut b = Vec::new();
            b.extend_from_slice(b"def");
            b.extend_from_slice(&h.expr(ty, &mut todo));
            b.extend_from_slice(&h.expr(val, &mut todo));
            sha256(&b)
        };
        entries.push((name.to_string(), root));
        while let Some(c) = todo.pop() {
            if seen.insert(c, ()).is_some() {
                continue;
            }
            let k = &self.consts[c as usize];
            let mut b = Vec::new();
            b.extend_from_slice(&(k.lparams.len() as u64).to_le_bytes());
            b.extend_from_slice(&h.expr(&pos(&k.ty, &k.ps), &mut todo));
            match &k.kind {
                Kind::Axiom => b.extend_from_slice(b"axiom"),
                Kind::Defn(v, _) => {
                    b.extend_from_slice(b"def");
                    b.extend_from_slice(&h.expr(&pos(v, &k.ps), &mut todo));
                }
                Kind::Thm(_) => b.extend_from_slice(b"thm"),
                Kind::Opaque(_) => b.extend_from_slice(b"opaque"),
                Kind::Quot(q) => {
                    b.extend_from_slice(b"quot");
                    b.push(*q);
                }
                Kind::Ind(iv) => {
                    b.extend_from_slice(b"ind");
                    let f = iv.flags;
                    for x in [iv.nparams, iv.nindices, iv.nnested, iv.is_rec as usize] {
                        b.extend_from_slice(&(x as u64).to_le_bytes());
                    }
                    b.extend_from_slice(&[
                        f.impredicative as u8,
                        f.k as u8,
                        f.projs as u8,
                        f.eta as u8,
                        f.large_elim as u8,
                    ]);
                    for i in iv.ctors.iter().chain(iv.all.iter()) {
                        name_bytes(&mut b, &self.consts[*i as usize].name);
                        todo.push(*i);
                    }
                }
                Kind::Ctor(ind, idx, np, nf) => {
                    b.extend_from_slice(b"ctor");
                    name_bytes(&mut b, &self.consts[*ind as usize].name);
                    todo.push(*ind);
                    for x in [*idx, *np, *nf] {
                        b.extend_from_slice(&(x as u64).to_le_bytes());
                    }
                }
                Kind::Rec(rv) => {
                    b.extend_from_slice(b"rec");
                    name_bytes(&mut b, &self.consts[rv.ind as usize].name);
                    todo.push(rv.ind);
                    for x in [rv.nparams, rv.nindices, rv.nmotives, rv.nminors, rv.k as usize] {
                        b.extend_from_slice(&(x as u64).to_le_bytes());
                    }
                    for r in &rv.rules {
                        name_bytes(&mut b, &self.consts[r.ctor as usize].name);
                        b.extend_from_slice(&(r.nfields as u64).to_le_bytes());
                        b.extend_from_slice(&h.expr(&r.rhs, &mut todo));
                    }
                }
            }
            entries.push((k.name.clone(), sha256(&b)));
        }
        entries.sort();
        let mut all = Vec::new();
        for (n, d) in &entries {
            name_bytes(&mut all, n);
            all.extend_from_slice(d);
        }
        sha256(&all)
    }
}

fn name_bytes(b: &mut Vec<u8>, n: &str) {
    b.extend_from_slice(&(n.len() as u64).to_le_bytes());
    b.extend_from_slice(n.as_bytes());
}

struct Hashes<'a> {
    env: &'a Env,
    memo: HashMap<usize, [u8; 32]>, // by address: terms are shared
}

impl Hashes<'_> {
    fn expr(&mut self, e: &E, todo: &mut Vec<u32>) -> [u8; 32] {
        let a = Rc::as_ptr(e) as usize;
        if let Some(d) = self.memo.get(&a) {
            return *d;
        }
        let mut b = Vec::new();
        match &e.k {
            K::BVar(i) => {
                b.push(0);
                b.extend_from_slice(&i.to_le_bytes());
            }
            K::FVar(i) => {
                b.push(1);
                b.extend_from_slice(&i.to_le_bytes());
            }
            K::Sort(l) => {
                b.push(2);
                level_bytes(&mut b, l);
            }
            K::Const(c, ls) => {
                b.push(3);
                name_bytes(&mut b, &self.env.consts[*c as usize].name);
                todo.push(*c);
                for l in ls.iter() {
                    level_bytes(&mut b, l);
                }
            }
            K::App(f, x) => {
                b.push(4);
                b.extend_from_slice(&self.expr(f, todo));
                b.extend_from_slice(&self.expr(x, todo));
            }
            K::Lam(t, x) => {
                b.push(5);
                b.extend_from_slice(&self.expr(t, todo));
                b.extend_from_slice(&self.expr(x, todo));
            }
            K::Pi(t, x) => {
                b.push(6);
                b.extend_from_slice(&self.expr(t, todo));
                b.extend_from_slice(&self.expr(x, todo));
            }
            K::Let(lx) => {
                b.push(7);
                b.extend_from_slice(&self.expr(&lx.0, todo));
                b.extend_from_slice(&self.expr(&lx.1, todo));
                b.extend_from_slice(&self.expr(&lx.2, todo));
            }
            K::Lit(n) => {
                b.push(8);
                b.extend_from_slice(n.to_decimal().as_bytes());
            }
            K::Str(s) => {
                b.push(9);
                b.extend_from_slice(s.as_bytes());
            }
            K::Bytes(x) => {
                b.push(10);
                b.extend_from_slice(x);
            }
            K::Proj(s, i, x) => {
                b.push(11);
                name_bytes(&mut b, &self.env.consts[*s as usize].name);
                todo.push(*s);
                b.extend_from_slice(&i.to_le_bytes());
                b.extend_from_slice(&self.expr(x, todo));
            }
        }
        let d = sha256(&b);
        self.memo.insert(a, d);
        d
    }
}

fn level_bytes(b: &mut Vec<u8>, l: &Level) {
    match l {
        Level::Zero => b.push(0),
        Level::Succ(a) => {
            b.push(1);
            level_bytes(b, a);
        }
        Level::Max(x, y) => {
            b.push(2);
            level_bytes(b, x);
            level_bytes(b, y);
        }
        Level::IMax(x, y) => {
            b.push(3);
            level_bytes(b, x);
            level_bytes(b, y);
        }
        Level::Param(i) => {
            b.push(4);
            b.extend_from_slice(&i.to_le_bytes());
        }
    }
}

fn hex(d: &[u8]) -> String {
    let mut s = String::with_capacity(d.len() * 2);
    for x in d {
        s.push_str(&format!("{:02x}", x));
    }
    s
}

// SHA-256 (FIPS 180-4).
pub fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98,
        0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
        0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8,
        0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
        0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819,
        0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
        0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] =
        [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
    let mut msg = data.to_vec();
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&((data.len() as u64).wrapping_mul(8)).to_be_bytes());
    for block in msg.chunks(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([block[4 * i], block[4 * i + 1], block[4 * i + 2], block[4 * i + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let mut v = h;
        for i in 0..64 {
            let s1 = v[4].rotate_right(6) ^ v[4].rotate_right(11) ^ v[4].rotate_right(25);
            let ch = (v[4] & v[5]) ^ (!v[4] & v[6]);
            let t1 = v[7].wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = v[0].rotate_right(2) ^ v[0].rotate_right(13) ^ v[0].rotate_right(22);
            let maj = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
            let t2 = s0.wrapping_add(maj);
            v = [t1.wrapping_add(t2), v[0], v[1], v[2], v[3].wrapping_add(t1), v[4], v[5], v[6]];
        }
        for i in 0..8 {
            h[i] = h[i].wrapping_add(v[i]);
        }
    }
    let mut out = [0u8; 32];
    for i in 0..8 {
        out[4 * i..4 * i + 4].copy_from_slice(&h[i].to_be_bytes());
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_vectors() {
        assert_eq!(hex(&sha256(b"")), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        assert_eq!(hex(&sha256(b"abc")), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        let long = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
        assert_eq!(hex(&sha256(long)), "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1");
    }
}
