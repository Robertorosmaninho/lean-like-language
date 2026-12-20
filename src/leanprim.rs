// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// Lean's runtime primitives (the `@[extern]` functions), for `lll run`. `lll run --primitives MODULE` lists those a
// program's IR declares, marked `+` where implemented here; docs/RUNTIME.md says what is left.
//
// A primitive gets its arguments as the IR passes them (boxed or unboxed, as the declaration's parameter types say,
// erased and `void` ones included). Unless it says it takes care of them (`owns`), the interpreter releases its owned
// object arguments after the call, so most primitives only read; those that update a value in place when they hold
// it alone (as `Array.push`) take care of their arguments themselves. Semantics follow `lean.h` and Lean's runtime:
// out-of-range reads give the default value, division by zero gives 0, fixed-width arithmetic wraps.

use crate::leanrt::{boxed, is_scalar, Handle, Obj, Rt, R, UNIT};
use crate::nat::Nat;
use std::io::{BufRead, Read, Write};

#[derive(Clone, Copy)]
pub struct Prim {
    pub f: fn(&mut Rt, &[u64], u32) -> R<u64>,
    pub owns: bool,
    pub aux: u32,
}

fn p(f: fn(&mut Rt, &[u64], u32) -> R<u64>) -> Option<Prim> {
    Some(Prim { f, owns: false, aux: 0 })
}

fn own(f: fn(&mut Rt, &[u64], u32) -> R<u64>) -> Option<Prim> {
    Some(Prim { f, owns: true, aux: 0 })
}

fn b(x: bool) -> u64 {
    x as u64
}

pub fn lookup(name: &str) -> Option<Prim> {
    if let Some(x) = fixed_lookup(name) {
        return Some(x);
    }
    if let Some(x) = float_lookup(name) {
        return Some(x);
    }
    match name {
        // Nat
        "Nat.add" => p(|rt, a, _| nat2(rt, a, |x, y| x.checked_add(y), |x, y| x.add(y))),
        "Nat.sub" => p(|rt, a, _| nat2(rt, a, |x, y| Some(x.saturating_sub(y)), |x, y| x.sub(y))),
        "Nat.mul" => p(|rt, a, _| nat2(rt, a, |x, y| x.checked_mul(y), |x, y| x.mul(y))),
        "Nat.div" => p(|rt, a, _| match small_div(rt, a) {
            Some((q, _)) => Ok(rt.mk_nat(q)),
            None => nat2(rt, a, |x, y| Some(x.checked_div(y).unwrap_or(0)), |x, y| x.div(y)),
        }),
        "Nat.mod" => p(|rt, a, _| match small_div(rt, a) {
            Some((_, r)) => Ok(rt.mk_nat(Nat::Small(r))),
            None => nat2(rt, a, |x, y| Some(if y == 0 { x } else { x % y }), |x, y| x.rem(y)),
        }),
        "Nat.gcd" => p(|rt, a, _| nat2(rt, a, |x, y| Some(gcd(x, y)), |x, y| x.gcd(y))),
        "Nat.land" => p(|rt, a, _| nat2(rt, a, |x, y| Some(x & y), |x, y| x.land(y))),
        "Nat.lor" => p(|rt, a, _| nat2(rt, a, |x, y| Some(x | y), |x, y| x.lor(y))),
        "Nat.xor" => p(|rt, a, _| nat2(rt, a, |x, y| Some(x ^ y), |x, y| x.xor(y))),
        "Nat.shiftLeft" => p(|rt, a, _| {
            let k = small_or(rt, a[1], u64::MAX);
            if k > 1 << 32 {
                return Err("Nat.shiftLeft: shift too large".to_string());
            }
            let n = rt.nat(a[0]).shl(k);
            Ok(rt.mk_nat(n))
        }),
        "Nat.shiftRight" => p(|rt, a, _| nat2(rt, a, |x, y| Some(if y >= 64 { 0 } else { x >> y }), |x, y| x.shr(y))),
        "Nat.pow" => p(|rt, a, _| {
            let e = small_or(rt, a[1], u64::MAX);
            if e > 1 << 32 && !matches!(rt.nat(a[0]).small(), Some(0 | 1)) {
                return Err("Nat.pow: exponent too large".to_string());
            }
            let n = rt.nat(a[0]).pow(e);
            Ok(rt.mk_nat(n))
        }),
        "Nat.pred" => p(|rt, a, _| {
            let n = rt.nat(a[0]).pred();
            Ok(rt.mk_nat(n))
        }),
        "Nat.log2" => p(|rt, a, _| {
            let n = rt.nat(a[0]);
            Ok(boxed(nat_log2(&n)))
        }),
        "Nat.decEq" | "Nat.beq" => p(|rt, a, _| Ok(b(nat_cmp(rt, a[0], a[1]) == 0))),
        "Nat.decLt" => p(|rt, a, _| Ok(b(nat_cmp(rt, a[0], a[1]) < 0))),
        "Nat.decLe" | "Nat.ble" => p(|rt, a, _| Ok(b(nat_cmp(rt, a[0], a[1]) <= 0))),
        // Int
        "Int.ofNat" => p(|rt, a, _| {
            let n = rt.nat(a[0]);
            Ok(mk_int(rt, false, n))
        }),
        "Int.negSucc" => p(|rt, a, _| {
            let n = rt.nat(a[0]).add(&Nat::Small(1));
            Ok(mk_int(rt, true, n))
        }),
        "Int.neg" => p(|rt, a, _| {
            let (s, m) = int(rt, a[0]);
            Ok(mk_int(rt, !s, m))
        }),
        "Int.natAbs" => p(|rt, a, _| {
            let (_, m) = int(rt, a[0]);
            Ok(rt.mk_nat(m))
        }),
        "Int.add" => p(|rt, a, _| int2(rt, a, |x, y| x.checked_add(y), int_add)),
        "Int.sub" => p(|rt, a, _| int2(rt, a, |x, y| x.checked_sub(y), |x, y| int_add(x, (!y.0, y.1)))),
        "Int.mul" => p(|rt, a, _| int2(rt, a, |x, y| x.checked_mul(y), |x, y| (x.0 != y.0, x.1.mul(&y.1)))),
        "Int.tdiv" => {
            p(|rt, a, _| int2(rt, a, |x, y| Some(x.checked_div(y).unwrap_or(0)), |x, y| (x.0 != y.0, x.1.div(&y.1))))
        }
        "Int.tmod" => {
            p(|rt, a, _| int2(rt, a, |x, y| Some(if y == 0 { x } else { x % y }), |x, y| (x.0, x.1.rem(&y.1))))
        }
        "Int.ediv" => p(|rt, a, _| int2(rt, a, |x, y| Some(if y == 0 { 0 } else { x.div_euclid(y) }), int_ediv)),
        "Int.emod" => p(|rt, a, _| int2(rt, a, |x, y| Some(if y == 0 { x } else { x.rem_euclid(y) }), int_emod)),
        "Int.decEq" => p(|rt, a, _| Ok(b(int_cmp(rt, a[0], a[1]) == 0))),
        "Int.decLt" => p(|rt, a, _| Ok(b(int_cmp(rt, a[0], a[1]) < 0))),
        "Int.decLe" => p(|rt, a, _| Ok(b(int_cmp(rt, a[0], a[1]) <= 0))),
        "Int.decNonneg" => p(|rt, a, _| Ok(b(!int(rt, a[0]).0 || int(rt, a[0]).1.is_zero()))),
        // Strings
        "String.length" | "String.Internal.length" => p(|rt, a, _| Ok(boxed(rt.str(a[0]).chars().count() as u64))),
        "String.utf8ByteSize" => p(|rt, a, _| Ok(boxed(rt.str(a[0]).len() as u64))),
        "String.push" => own(|rt, a, _| {
            let c = char::from_u32(a[1] as u32).unwrap_or('A');
            let s = unique_str(rt, a[0]);
            if let Obj::Str(s) = rt.h.get_mut(s) {
                s.push(c);
            }
            Ok(s)
        }),
        "String.append" | "String.Internal.append" => own(|rt, a, _| {
            let t = rt.str(a[1]).to_string();
            let s = unique_str(rt, a[0]);
            if let Obj::Str(s) = rt.h.get_mut(s) {
                s.push_str(&t);
            }
            Ok(s)
        }),
        "String.decEq" => p(|rt, a, _| Ok(b(rt.str(a[0]) == rt.str(a[1])))),
        "String.decidableLT" => p(|rt, a, _| Ok(b(str_lt(rt.str(a[0]), rt.str(a[1]))))),
        "String.compare" => p(|rt, a, _| {
            let (x, y) = (rt.str(a[0]), rt.str(a[1]));
            Ok(if str_lt(x, y) {
                0
            } else if x == y {
                1
            } else {
                2
            })
        }),
        "String.hash" | "String.Slice.hash" => p(|rt, a, _| Ok(hash_str(rt.str(a[0]).as_bytes(), 11))),
        "String.mk" | "String.ofList" => p(|rt, a, _| {
            let mut s = String::new();
            for c in list(rt, a[0]) {
                s.push(char::from_u32((c >> 1) as u32).unwrap_or('A'));
            }
            Ok(rt.mk_str(s))
        }),
        "String.get"
        | "String.Pos.Raw.get"
        | "String.Internal.get"
        | "String.get!"
        | "String.Pos.Raw.get!"
        | "String.get'"
        | "String.Pos.Raw.get'"
        | "String.decodeChar" => p(|rt, a, _| Ok(str_get(rt.str(a[0]), pos(rt, a[1])).unwrap_or('A') as u64)),
        "String.get?" | "String.Pos.Raw.get?" => p(|rt, a, _| match str_get(rt.str(a[0]), pos(rt, a[1])) {
            Some(c) => Ok(rt.h.alloc(Obj::Ctor(1, 1, vec![boxed(c as u64)]))),
            None => Ok(UNIT),
        }),
        "String.next"
        | "String.Pos.Raw.next"
        | "String.Internal.next"
        | "String.next'"
        | "String.Pos.Raw.next'"
        | "String.Pos.next" => p(|rt, a, _| {
            let i = pos(rt, a[1]);
            let s = rt.str(a[0]).as_bytes();
            Ok(boxed(i + if (i as usize) < s.len() { char_len(s[i as usize]) } else { 1 }))
        }),
        "String.prev" | "String.Pos.Raw.prev" => p(|rt, a, _| {
            let s = rt.str(a[0]);
            let mut i = (pos(rt, a[1]) as usize).min(s.len() + 1);
            if i == 0 {
                return Ok(boxed(0));
            }
            i -= 1;
            while i > 0 && !s.is_char_boundary(i) {
                i -= 1;
            }
            Ok(boxed(i as u64))
        }),
        "String.atEnd" | "String.Pos.Raw.atEnd" | "String.Internal.atEnd" => {
            p(|rt, a, _| Ok(b(pos(rt, a[1]) as usize >= rt.str(a[0]).len())))
        }
        "String.extract" | "String.Pos.Raw.extract" | "String.Internal.extract" => p(|rt, a, _| {
            let s = rt.str(a[0]);
            let (i, j) = (pos(rt, a[1]) as usize, pos(rt, a[2]) as usize);
            let t = if i >= j || i >= s.len() || !s.is_char_boundary(i) {
                String::new()
            } else {
                let j = j.min(s.len());
                let mut j2 = j;
                while !s.is_char_boundary(j2) {
                    j2 += 1;
                }
                s[i..j2].to_string()
            };
            Ok(rt.mk_str(t))
        }),
        "String.Pos.Raw.isValid" => p(|rt, a, _| {
            let (s, i) = (rt.str(a[0]), pos(rt, a[1]) as usize);
            Ok(b(i <= s.len() && s.is_char_boundary(i)))
        }),
        "String.set" | "String.Pos.Raw.set" | "String.Pos.set" => own(|rt, a, _| {
            let i = pos(rt, a[1]) as usize;
            let c = char::from_u32(a[2] as u32).unwrap_or('A');
            let s = unique_str(rt, a[0]);
            if let Obj::Str(t) = rt.h.get_mut(s) {
                if i < t.len() && t.is_char_boundary(i) {
                    let n = char_len(t.as_bytes()[i]) as usize;
                    t.replace_range(i..i + n, c.encode_utf8(&mut [0; 4]));
                }
            }
            Ok(s)
        }),
        "String.getUTF8Byte" | "String.getUtf8Byte" | "String.Internal.getUTF8Byte" => {
            p(|rt, a, _| Ok(rt.str(a[0]).as_bytes().get(pos(rt, a[1]) as usize).copied().unwrap_or(0) as u64))
        }
        "String.Internal.ugetUTF8Byte" => {
            p(|rt, a, _| Ok(rt.str(a[0]).as_bytes().get(a[1] as usize).copied().unwrap_or(0) as u64))
        }
        "String.toByteArray" => p(|rt, a, _| {
            let v = rt.str(a[0]).as_bytes().to_vec();
            Ok(rt.h.alloc(Obj::Bytes(v)))
        }),
        "String.ofByteArray" => p(|rt, a, _| {
            let s = match rt.h.get(a[0]) {
                Obj::Bytes(v) => String::from_utf8_lossy(v).into_owned(),
                _ => String::new(),
            };
            Ok(rt.mk_str(s))
        }),
        "ByteArray.validateUTF8" => p(|rt, a, _| match rt.h.get(a[0]) {
            Obj::Bytes(v) => Ok(b(std::str::from_utf8(v).is_ok())),
            _ => Ok(0),
        }),
        "String.Internal.isEmpty" => p(|rt, a, _| Ok(b(rt.str(a[0]).is_empty()))),
        "String.Internal.front" => p(|rt, a, _| Ok(rt.str(a[0]).chars().next().unwrap_or('A') as u64)),
        "String.Internal.contains" => {
            p(|rt, a, _| Ok(b(rt.str(a[0]).contains(char::from_u32(a[1] as u32).unwrap_or('\u{0}')))))
        }
        "String.Internal.posOf" => p(|rt, a, _| {
            let s = rt.str(a[0]);
            let c = char::from_u32(a[1] as u32).unwrap_or('\u{0}');
            Ok(boxed(s.find(c).unwrap_or(s.len()) as u64))
        }),
        "String.Internal.isPrefixOf" => p(|rt, a, _| Ok(b(rt.str(a[1]).starts_with(rt.str(a[0]))))),
        "String.Internal.pushn" => own(|rt, a, _| {
            let c = char::from_u32(a[1] as u32).unwrap_or('A');
            let n = small_or(rt, a[2], 0);
            rt.h.dec(a[2]);
            let s = unique_str(rt, a[0]);
            if let Obj::Str(t) = rt.h.get_mut(s) {
                for _ in 0..n {
                    t.push(c);
                }
            }
            Ok(s)
        }),
        "String.Internal.drop" => p(|rt, a, _| {
            let n = small_or(rt, a[1], u64::MAX) as usize;
            let t: String = rt.str(a[0]).chars().skip(n).collect();
            Ok(rt.mk_str(t))
        }),
        "String.Internal.dropRight" => p(|rt, a, _| {
            let n = small_or(rt, a[1], u64::MAX) as usize;
            let s = rt.str(a[0]);
            let k = s.chars().count().saturating_sub(n);
            let t: String = s.chars().take(k).collect();
            Ok(rt.mk_str(t))
        }),
        "String.Internal.trim" => p(|rt, a, _| {
            let t = rt.str(a[0]).trim_matches(|c: char| c == ' ' || ('\t'..='\r').contains(&c)).to_string();
            Ok(rt.mk_str(t))
        }),
        "String.Internal.capitalize" => p(|rt, a, _| {
            let s = rt.str(a[0]);
            let mut t = String::new();
            for (i, c) in s.chars().enumerate() {
                t.push(if i == 0 && c.is_ascii_lowercase() { c.to_ascii_uppercase() } else { c });
            }
            Ok(rt.mk_str(t))
        }),
        "String.Internal.offsetOfPos" => p(|rt, a, _| {
            let s = rt.str(a[0]);
            let i = pos(rt, a[1]) as usize;
            Ok(boxed(s.char_indices().take_while(|(j, _)| *j < i).count() as u64))
        }),
        "String.Internal.intercalate" => p(|rt, a, _| {
            let sep = rt.str(a[0]).to_string();
            let parts: Vec<String> = list(rt, a[1]).iter().map(|x| rt.str(*x).to_string()).collect();
            Ok(rt.mk_str(parts.join(&sep)))
        }),
        "String.Pos.Raw.Internal.min" => p(|rt, a, _| Ok(boxed(pos(rt, a[0]).min(pos(rt, a[1]))))),
        "String.Pos.Raw.Internal.sub" => p(|rt, a, _| Ok(boxed(pos(rt, a[0]).saturating_sub(pos(rt, a[1]))))),
        "String.Slice.Pattern.Internal.memcmpStr" => p(|rt, a, _| Ok(b(memcmp(rt, a) == std::cmp::Ordering::Equal))),
        "String.Slice.Pattern.Internal.memcmpStrLt" => p(|rt, a, _| Ok(b(memcmp(rt, a) == std::cmp::Ordering::Less))),
        "String.Slice.Pattern.Internal.memcmpStrCompare" => p(|rt, a, _| {
            Ok(match memcmp(rt, a) {
                std::cmp::Ordering::Less => 0,
                std::cmp::Ordering::Equal => 1,
                std::cmp::Ordering::Greater => 2,
            })
        }),
        "String.Internal.foldl" => own(|rt, a, _| {
            let cs: Vec<char> = rt.str(a[2]).chars().collect();
            let mut acc = a[1];
            for c in cs {
                rt.h.inc(a[0]);
                acc = rt.apply(a[0], &[acc, boxed(c as u64)])?;
            }
            rt.h.dec(a[0]);
            rt.h.dec(a[2]);
            Ok(acc)
        }),
        "String.Internal.any" => p(|rt, a, _| {
            let cs: Vec<char> = rt.str(a[0]).chars().collect();
            Ok(b(any_char(rt, a[1], cs.into_iter(), true)?))
        }),
        "String.Internal.nextWhile" => p(|rt, a, _| {
            let s = rt.str(a[0]).to_string();
            let i = pos(rt, a[2]) as usize;
            let mut j = i.min(s.len());
            if s.is_char_boundary(j) {
                for c in s[j..].chars() {
                    rt.h.inc(a[1]);
                    if rt.apply(a[1], &[boxed(c as u64)])? != boxed(1) {
                        break;
                    }
                    j += c.len_utf8();
                }
            }
            Ok(boxed(j.max(i) as u64))
        }),
        "Substring.Raw.Internal.toString" => p(|rt, a, _| {
            let (s, i, j) = substr(rt, a[0]);
            let t = slice(rt.str(s), i, j).to_string();
            Ok(rt.mk_str(t))
        }),
        "Substring.Raw.Internal.isEmpty" => p(|rt, a, _| {
            let (_, i, j) = substr(rt, a[0]);
            Ok(b(j <= i))
        }),
        "Substring.Raw.Internal.front" | "Substring.Raw.Internal.get" => p(|rt, a, _| {
            let (s, i, _) = substr(rt, a[0]);
            let k = if a.len() > 1 { pos(rt, a[1]) } else { 0 };
            Ok(str_get(rt.str(s), i as u64 + k).unwrap_or('A') as u64)
        }),
        "Substring.Raw.Internal.drop" => p(|rt, a, _| {
            let (s, i, j) = substr(rt, a[0]);
            let n = small_or(rt, a[1], u64::MAX);
            let t = rt.str(s);
            let mut k = i;
            for _ in 0..n {
                if k >= j {
                    break;
                }
                k += t.as_bytes().get(k).map_or(1, |x| char_len(*x)) as usize;
            }
            Ok(mk_substr(rt, s, k.min(j.max(i)), j))
        }),
        "Substring.Raw.Internal.extract" => p(|rt, a, _| {
            let (s, i, j) = substr(rt, a[0]);
            let (x, y) = (pos(rt, a[1]) as usize, pos(rt, a[2]) as usize);
            if x >= y {
                let e = rt.mk_str(String::new());
                return Ok(rt.h.alloc(Obj::Ctor(0, 3, vec![e, boxed(0), boxed(0)])));
            }
            Ok(mk_substr(rt, s, j.min(i + x), j.min(i + y)))
        }),
        "Substring.Raw.Internal.prev" => p(|rt, a, _| {
            let (s, i, _) = substr(rt, a[0]);
            let p = pos(rt, a[1]) as usize;
            if p == 0 {
                return Ok(boxed(0));
            }
            let t = rt.str(s);
            let mut k = (i + p).min(t.len() + 1) - 1;
            while k > 0 && !t.is_char_boundary(k) {
                k -= 1;
            }
            Ok(boxed(k.saturating_sub(i) as u64))
        }),
        "Substring.Raw.Internal.takeWhile" => p(|rt, a, _| {
            let (s, i, j) = substr(rt, a[0]);
            let cs: Vec<char> = slice(rt.str(s), i, j).chars().collect();
            let mut k = i;
            for c in cs {
                rt.h.inc(a[1]);
                if rt.apply(a[1], &[boxed(c as u64)])? != boxed(1) {
                    break;
                }
                k += c.len_utf8();
            }
            Ok(mk_substr(rt, s, i, k))
        }),
        "Substring.Raw.Internal.beq" => p(|rt, a, _| {
            let (s, i, j) = substr(rt, a[0]);
            let (t, x, y) = substr(rt, a[1]);
            Ok(b(rt.str(s).as_bytes().get(i..j.max(i)) == rt.str(t).as_bytes().get(x..y.max(x))))
        }),
        "Substring.Raw.Internal.all" => p(|rt, a, _| {
            let (s, i, j) = substr(rt, a[0]);
            let cs: Vec<char> = slice(rt.str(s), i, j).chars().collect();
            Ok(b(!any_char(rt, a[1], cs.into_iter(), false)?))
        }),
        "Char.ofNatAux" => p(|rt, a, _| Ok(small_or(rt, a[0], 0) & 0xffff_ffff)),
        "String.markLinear" | "Array.markLinear" | "ByteArray.markLinear" => own(|_, a, _| Ok(a[a.len() - 1])),
        "String.propagateMark" | "ByteArray.propagateMark" | "Array.propagateMark" => own(|_, a, _| Ok(a[a.len() - 1])),
        // Arrays
        "Array.mkEmpty" | "Array.emptyWithCapacity" => p(|rt, a, _| {
            let n = small_or(rt, a[1], 0).min(1 << 20) as usize;
            Ok(rt.h.alloc(Obj::Array(Vec::with_capacity(n))))
        }),
        "Array.size" => p(|rt, a, _| Ok(boxed(arr(rt, a[1]).len() as u64))),
        "Array.usize" => p(|rt, a, _| Ok(arr(rt, a[1]).len() as u64)),
        "Array.mk" => p(|rt, a, _| {
            let v = list(rt, a[1]);
            for x in &v {
                rt.h.inc(*x);
            }
            Ok(rt.h.alloc(Obj::Array(v)))
        }),
        "Array.toList" => p(|rt, a, _| {
            let v = arr(rt, a[1]).clone();
            let mut l = boxed(0);
            for x in v.into_iter().rev() {
                rt.h.inc(x);
                l = rt.h.alloc(Obj::Ctor(1, 2, vec![x, l]));
            }
            Ok(l)
        }),
        "Array.getInternal" | "Array.getInternalBorrowed" => p(|rt, a, _| {
            let i = small_or(rt, a[2], u64::MAX) as usize;
            let x = arr(rt, a[1]).get(i).copied().ok_or("array index out of bounds")?;
            rt.h.inc(x);
            Ok(x)
        }),
        "Array.uget" | "Array.ugetBorrowed" => p(|rt, a, _| {
            let x = arr(rt, a[1]).get(a[2] as usize).copied().ok_or("array index out of bounds")?;
            rt.h.inc(x);
            Ok(x)
        }),
        "Array.get!Internal" | "Array.get!InternalBorrowed" => p(|rt, a, _| {
            let i = small_or(rt, a[3], u64::MAX) as usize;
            match arr(rt, a[2]).get(i).copied() {
                Some(x) => {
                    rt.h.inc(x);
                    Ok(x)
                }
                None => {
                    rt.h.inc(a[1]);
                    panic_msg(rt, "index out of bounds");
                    Ok(a[1])
                }
            }
        }),
        "Array.push" => own(|rt, a, _| {
            let v = unique_arr(rt, a[1]);
            if let Obj::Array(x) = rt.h.get_mut(v) {
                x.push(a[2]);
            }
            Ok(v)
        }),
        "Array.pop" => own(|rt, a, _| {
            let v = unique_arr(rt, a[1]);
            let x = match rt.h.get_mut(v) {
                Obj::Array(x) => x.pop(),
                _ => None,
            };
            if let Some(x) = x {
                rt.h.dec(x);
            }
            Ok(v)
        }),
        "Array.set" | "Array.set!" | "Array.setIfInBounds" => own(|rt, a, _| {
            let i = small_or(rt, a[2], u64::MAX) as usize;
            array_set(rt, a[1], i, a[3])
        }),
        "Array.uset" => own(|rt, a, _| array_set(rt, a[1], a[2] as usize, a[3])),
        "Array.swap" | "Array.swapIfInBounds" => own(|rt, a, _| {
            let (i, j) = (small_or(rt, a[2], u64::MAX) as usize, small_or(rt, a[3], u64::MAX) as usize);
            let n = arr(rt, a[1]).len();
            if i >= n || j >= n {
                return Ok(a[1]);
            }
            let v = unique_arr(rt, a[1]);
            if let Obj::Array(x) = rt.h.get_mut(v) {
                x.swap(i, j);
            }
            Ok(v)
        }),
        "Array.replicate" => p(|rt, a, _| {
            let n = small_or(rt, a[1], u64::MAX);
            if n > 1 << 32 {
                return Err("Array.replicate: out of memory".to_string());
            }
            rt.h.inc_n(a[2], n as u32);
            Ok(rt.h.alloc(Obj::Array(vec![a[2]; n as usize])))
        }),
        // ByteArray
        "ByteArray.mk" => p(|rt, a, _| {
            let v: Vec<u8> = arr(rt, a[0]).iter().map(|x| (x >> 1) as u8).collect();
            Ok(rt.h.alloc(Obj::Bytes(v)))
        }),
        "ByteArray.data" => p(|rt, a, _| {
            let v: Vec<u64> = bytes(rt, a[0]).iter().map(|x| boxed(*x as u64)).collect();
            Ok(rt.h.alloc(Obj::Array(v)))
        }),
        "ByteArray.emptyWithCapacity" => p(|rt, a, _| {
            let n = small_or(rt, a[0], 0).min(1 << 20) as usize;
            Ok(rt.h.alloc(Obj::Bytes(Vec::with_capacity(n))))
        }),
        "ByteArray.size" => p(|rt, a, _| Ok(boxed(bytes(rt, a[0]).len() as u64))),
        "ByteArray.usize" => p(|rt, a, _| Ok(bytes(rt, a[0]).len() as u64)),
        "ByteArray.get" | "ByteArray.get!" => p(|rt, a, _| {
            let i = small_or(rt, a[1], u64::MAX) as usize;
            Ok(bytes(rt, a[0]).get(i).copied().unwrap_or(0) as u64)
        }),
        "ByteArray.uget" => p(|rt, a, _| Ok(bytes(rt, a[0]).get(a[1] as usize).copied().unwrap_or(0) as u64)),
        "ByteArray.push" => own(|rt, a, _| {
            let v = unique_bytes(rt, a[0]);
            if let Obj::Bytes(x) = rt.h.get_mut(v) {
                x.push(a[1] as u8);
            }
            Ok(v)
        }),
        "ByteArray.set" | "ByteArray.set!" | "ByteArray.uset" => own(|rt, a, aux| {
            let i = if aux == 0 && is_scalar(a[1]) { (a[1] >> 1) as usize } else { usize::MAX };
            let i = if aux == 1 { a[1] as usize } else { i };
            if i >= bytes(rt, a[0]).len() {
                return Ok(a[0]);
            }
            let v = unique_bytes(rt, a[0]);
            if let Obj::Bytes(x) = rt.h.get_mut(v) {
                x[i] = a[2] as u8;
            }
            Ok(v)
        })
        .map(|mut x| {
            x.aux = (name == "ByteArray.uset") as u32;
            x
        }),
        "ByteArray.beq" | "ByteArray.decEq" => p(|rt, a, _| Ok(b(bytes(rt, a[0]) == bytes(rt, a[1])))),
        "ByteArray.decidableLT" => p(|rt, a, _| Ok(b(bytes(rt, a[0]) < bytes(rt, a[1])))),
        "ByteArray.compare" => p(|rt, a, _| Ok(bytes(rt, a[0]).cmp(bytes(rt, a[1])) as i8 as u64 + 1)),
        "ByteArray.hash" => p(|rt, a, _| Ok(hash_str(bytes(rt, a[0]), 11))),
        "ByteArray.copySlice" => p(|rt, a, _| {
            // src, srcOff, dest, destOff, len, exact
            let src = bytes(rt, a[0]).clone();
            let so = small_or(rt, a[1], u64::MAX).min(src.len() as u64) as usize;
            let mut dest = bytes(rt, a[2]).clone();
            let d = small_or(rt, a[3], u64::MAX).min(dest.len() as u64) as usize;
            let n = small_or(rt, a[4], u64::MAX).min((src.len() - so) as u64) as usize;
            let end = d + n;
            if dest.len() < end {
                dest.resize(end, 0);
            }
            dest[d..end].copy_from_slice(&src[so..so + n]);
            Ok(rt.h.alloc(Obj::Bytes(dest)))
        }),
        // Thunks, tasks, references
        "Thunk.pure" => p(|rt, a, _| {
            rt.h.inc(a[1]);
            Ok(rt.h.alloc(Obj::Thunk(Some(a[1]), UNIT)))
        }),
        "Thunk.mk" => own(|rt, a, _| Ok(rt.h.alloc(Obj::Thunk(None, a[1])))),
        "Thunk.get" => p(|rt, a, _| {
            let (v, f) = match rt.h.get(a[1]) {
                Obj::Thunk(v, f) => (*v, *f),
                _ => return Err("Thunk.get of a value that is not a thunk".to_string()),
            };
            let v = match v {
                Some(v) => v,
                None => {
                    rt.h.inc(f);
                    let v = rt.apply(f, &[UNIT])?;
                    if let Obj::Thunk(x, g) = rt.h.get_mut(a[1]) {
                        *x = Some(v);
                        *g = UNIT;
                    }
                    rt.h.dec(f);
                    v
                }
            };
            rt.h.inc(v);
            Ok(v)
        }),
        "Task.pure" => own(|rt, a, _| Ok(rt.h.alloc(Obj::Task(a[1])))),
        // shortcut: tasks run to the end when spawned, on one thread; upgrade when a program needs parallel speed.
        "Task.spawn" => own(|rt, a, _| {
            rt.h.dec(a[2]);
            let v = rt.apply(a[1], &[UNIT])?;
            Ok(rt.h.alloc(Obj::Task(v)))
        }),
        "Task.get" => p(|rt, a, _| match rt.h.get(a[1]) {
            Obj::Task(v) => {
                let v = *v;
                rt.h.inc(v);
                Ok(v)
            }
            _ => Err("Task.get of a value that is not a task".to_string()),
        }),
        "Task.map" => own(|rt, a, _| {
            // f, t, prio, sync
            rt.h.dec(a[4]);
            let x = task_value(rt, a[3]);
            let v = rt.apply(a[2], &[x])?;
            Ok(rt.h.alloc(Obj::Task(v)))
        }),
        "Task.bind" => own(|rt, a, _| {
            // t, f, prio, sync
            rt.h.dec(a[4]);
            let x = task_value(rt, a[2]);
            rt.apply(a[3], &[x])
        }),
        // `BaseIO` and `ST` actions cannot fail: they return their value itself, not an `EST.Out`
        "IO.wait" => own(|rt, a, _| Ok(task_value(rt, a[1]))),
        "BaseIO.asTask" => own(|rt, a, _| {
            rt.h.dec(a[2]);
            let v = rt.apply(a[1], &[UNIT])?;
            Ok(rt.h.alloc(Obj::Task(v)))
        }),
        "BaseIO.mapTask" => own(|rt, a, _| {
            // f, t, prio, sync, world
            rt.h.dec(a[4]);
            let x = task_value(rt, a[3]);
            let v = rt.apply(a[2], &[x, UNIT])?;
            Ok(rt.h.alloc(Obj::Task(v)))
        }),
        "BaseIO.bindTask" => own(|rt, a, _| {
            // t, f, prio, sync, world
            rt.h.dec(a[4]);
            let x = task_value(rt, a[2]);
            rt.apply(a[3], &[x, UNIT])
        }),
        "IO.cancel" | "Runtime.hold" | "Runtime.forget" => p(|_, _, _| Ok(UNIT)),
        "IO.checkCanceled" => p(|_, _, _| Ok(0)),
        "IO.getTaskState" => p(|_, _, _| Ok(2)),
        "ST.Prim.mkRef" => own(|rt, a, _| Ok(rt.h.alloc(Obj::Ref(a[2])))),
        "ST.Prim.Ref.get" => p(|rt, a, _| {
            let v = ref_get(rt, a[2]);
            rt.h.inc(v);
            Ok(v)
        }),
        "ST.Prim.Ref.put" => p(|rt, a, _| {
            rt.h.inc(a[3]); // owned, but released by the interpreter after the call
            let old = ref_replace(rt, a[2], a[3]);
            rt.h.dec(old);
            Ok(UNIT)
        }),
        "ST.Prim.Ref.swap" => p(|rt, a, _| {
            rt.h.inc(a[3]);
            Ok(ref_replace(rt, a[2], a[3]))
        }),
        "ST.Prim.Ref.take" => p(|rt, a, _| Ok(ref_replace(rt, a[2], UNIT))),
        "ST.Prim.Ref.ptrEq" => p(|rt, a, _| Ok(b(ref_get(rt, a[2]) == ref_get(rt, a[3])))),
        // IO
        "IO.getStdout" => p(|rt, _, _| stream(rt, 1)),
        "IO.getStderr" => p(|rt, _, _| stream(rt, 2)),
        "IO.getStdin" => p(|rt, _, _| stream(rt, 0)),
        "IO.setStdout" | "IO.setStderr" | "IO.setStdin" => own(|rt, a, aux| {
            let slot = match aux {
                0 => &mut rt.stdin,
                1 => &mut rt.stdout,
                _ => &mut rt.stderr,
            };
            let old = slot.replace(a[0]);
            match old {
                Some(o) => Ok(o),
                None => {
                    let h = rt.h.alloc(Obj::Handle(std_handle(aux)));
                    let f = rt.fun_id("IO.FS.Stream.ofHandle");
                    rt.call(f, &[h])
                }
            }
        })
        .map(|mut x| {
            x.aux = if name == "IO.setStdin" {
                0
            } else if name == "IO.setStdout" {
                1
            } else {
                2
            };
            x
        }),
        "IO.FS.Handle.putStr" | "IO.FS.Handle.write" => p(|rt, a, aux| {
            let data: Vec<u8> = if aux == 0 { rt.str(a[1]).as_bytes().to_vec() } else { bytes(rt, a[1]).clone() };
            let r = match rt.h.get_mut(a[0]) {
                Obj::Handle(Handle::Stdout) => rt.out.write_all(&data),
                Obj::Handle(Handle::Stderr) => {
                    let _ = rt.out.flush();
                    std::io::stderr().write_all(&data)
                }
                Obj::Handle(Handle::File(f)) => f.write_all(&data),
                _ => Err(std::io::Error::other("the handle is not writable")),
            };
            io_unit(rt, r)
        })
        .map(|mut x| {
            x.aux = (name == "IO.FS.Handle.write") as u32;
            x
        }),
        "IO.FS.Handle.flush" => p(|rt, a, _| {
            let r = match rt.h.get_mut(a[0]) {
                Obj::Handle(Handle::Stdout) => rt.out.flush(),
                Obj::Handle(Handle::File(f)) => f.flush(),
                _ => Ok(()),
            };
            io_unit(rt, r)
        }),
        "IO.FS.Handle.isTty" => p(|rt, _, _| Ok(rt.io_ok(boxed(0)))),
        "IO.FS.Handle.getLine" => p(|rt, a, _| {
            let mut s = String::new();
            let _ = rt.out.flush();
            let r = match rt.h.get_mut(a[0]) {
                Obj::Handle(Handle::Stdin) => std::io::stdin().lock().read_line(&mut s),
                Obj::Handle(Handle::Reader(f)) => f.read_line(&mut s),
                _ => Err(std::io::Error::other("the handle is not readable")),
            };
            match r {
                Ok(_) => {
                    let v = rt.mk_str(s);
                    Ok(rt.io_ok(v))
                }
                Err(e) => io_error(rt, e, None),
            }
        }),
        "IO.FS.Handle.read" => p(|rt, a, _| {
            let mut buf = vec![0u8; (a[1] as usize).min(1 << 24)];
            let r = match rt.h.get_mut(a[0]) {
                Obj::Handle(Handle::Stdin) => std::io::stdin().lock().read(&mut buf),
                Obj::Handle(Handle::Reader(f)) => f.read(&mut buf),
                _ => Err(std::io::Error::other("the handle is not readable")),
            };
            match r {
                Ok(n) => {
                    buf.truncate(n);
                    let v = rt.h.alloc(Obj::Bytes(buf));
                    Ok(rt.io_ok(v))
                }
                Err(e) => io_error(rt, e, None),
            }
        }),
        "IO.FS.Handle.mk" => p(|rt, a, _| {
            // path, mode: read, write, writeNew, readWrite, append
            let path = rt.str(a[0]).to_string();
            let mut o = std::fs::OpenOptions::new();
            match a[1] {
                0 => o.read(true),
                1 => o.write(true).create(true).truncate(true),
                2 => o.write(true).create_new(true),
                3 => o.read(true).write(true),
                _ => o.append(true).create(true),
            };
            match o.open(&path) {
                Ok(f) => {
                    let h = if a[1] == 0 { Handle::Reader(std::io::BufReader::new(f)) } else { Handle::File(f) };
                    let v = rt.h.alloc(Obj::Handle(h));
                    Ok(rt.io_ok(v))
                }
                Err(e) => io_error(rt, e, Some(path)),
            }
        }),
        "IO.FS.removeFile" => p(|rt, a, _| {
            let path = rt.str(a[0]).to_string();
            match std::fs::remove_file(&path) {
                Ok(()) => Ok(rt.io_ok(UNIT)),
                Err(e) => io_error(rt, e, Some(path)),
            }
        }),
        "IO.FS.createDir" => p(|rt, a, _| {
            let path = rt.str(a[0]).to_string();
            match std::fs::create_dir(&path) {
                Ok(()) => Ok(rt.io_ok(UNIT)),
                Err(e) => io_error(rt, e, Some(path)),
            }
        }),
        "IO.monoMsNow" | "IO.monoNanosNow" => p(|rt, _, aux| {
            let t = rt.started.elapsed();
            let v = if aux == 1 { t.as_nanos() as u64 } else { t.as_millis() as u64 };
            Ok(rt.mk_nat(Nat::Small(v)))
        })
        .map(|mut x| {
            x.aux = (name == "IO.monoNanosNow") as u32;
            x
        }),
        "IO.getNumHeartbeats" => p(|_, _, _| Ok(boxed(0))),
        "IO.setNumHeartbeats" => p(|_, _, _| Ok(UNIT)),
        "IO.initializing" => p(|_, _, _| Ok(0)),
        "IO.getEnv" => p(|rt, a, _| {
            let v = match std::env::var(rt.str(a[0])) {
                Ok(s) => {
                    let s = rt.mk_str(s);
                    rt.h.alloc(Obj::Ctor(1, 1, vec![s]))
                }
                Err(_) => UNIT,
            };
            Ok(v)
        }),
        "IO.Process.exit" | "IO.Process.forceExit" => p(|rt, a, _| {
            rt.flush();
            std::process::exit(a[1] as u8 as i32)
        }),
        "IO.getRandomBytes" => p(|rt, a, _| {
            // shortcut: not cryptographic (the clock, mixed); read /dev/urandom when a program needs real randomness.
            let mut x = rt.started.elapsed().as_nanos() as u64 ^ 0x9E37_79B9_7F4A_7C15;
            let v: Vec<u8> = (0..a[0].min(1 << 24))
                .map(|_| {
                    x ^= x << 13;
                    x ^= x >> 7;
                    x ^= x << 17;
                    x as u8
                })
                .collect();
            let v = rt.h.alloc(Obj::Bytes(v));
            Ok(rt.io_ok(v))
        }),
        // Lean's own runtime services
        "panicCore" => p(|rt, a, _| {
            let m = rt.str(a[2]).to_string();
            panic_msg(rt, &m);
            rt.h.inc(a[1]);
            Ok(a[1])
        }),
        "dbgTrace" => own(|rt, a, _| {
            let m = rt.str(a[1]).to_string();
            rt.flush();
            eprintln!("{}", m);
            rt.h.dec(a[1]);
            rt.apply(a[2], &[UNIT])
        }),
        "dbgTraceIfShared" => own(|_, a, _| Ok(a[2])),
        "dbgSleep" => own(|rt, a, _| rt.apply(a[2], &[UNIT])),
        "dbgStackTrace" => own(|rt, a, _| rt.apply(a[1], &[UNIT])),
        "sorryAx" => p(|_, _, _| Err("executed `sorry`".to_string())),
        "Lean.Name.beq" => p(|rt, a, _| Ok(b(name_eq(rt, a[0], a[1])))),
        "mixHash" => p(|_, a, _| Ok(mix_hash(a[0], a[1]))),
        "mixHash32" => p(|_, a, _| {
            let (mut h, mut k) = (a[0] as u32, a[1] as u32);
            k = k.wrapping_mul(0xcc9e2d51);
            k ^= k >> 15;
            k = k.wrapping_mul(0x1b873593);
            h ^= k;
            h = h.rotate_left(13);
            Ok(h.wrapping_mul(5).wrapping_add(0xe6546b64) as u64)
        }),
        "strictAnd" => p(|_, a, _| Ok(b(a[0] != 0 && a[1] != 0))),
        "strictOr" => p(|_, a, _| Ok(b(a[0] != 0 || a[1] != 0))),
        "isExclusiveUnsafe" => p(|rt, a, _| Ok(b(rt.h.exclusive(a[1])))),
        "isScalarObj" => p(|_, a, _| Ok(b(is_scalar(a[1])))),
        "ptrAddrUnsafe" => p(|_, a, _| Ok(a[1])),
        "getObjTagNat" => p(|rt, a, _| {
            Ok(boxed(match rt.h.get(a[1]) {
                _ if is_scalar(a[1]) => a[1] >> 1,
                Obj::Ctor(t, ..) => *t as u64,
                _ => 0,
            }))
        }),
        "Runtime.markPersistent" | "Runtime.markMultiThreaded" => own(|_, a, _| Ok(a[1])),
        "System.Platform.getNumBits" => p(|_, _, _| Ok(boxed(64))),
        "System.Platform.getIsWindows" | "System.Platform.getIsEmscripten" => p(|_, _, _| Ok(0)),
        "System.Platform.getIsOSX" => p(|_, _, _| Ok(b(cfg!(target_os = "macos")))),
        "System.Platform.getIsLinux" => p(|_, _, _| Ok(b(cfg!(target_os = "linux")))),
        "System.Platform.Internal.getHardwareConcurrency" => p(|_, _, _| Ok(1)),
        "Lean.Internal.isStage0" | "Lean.Internal.hasLLVMBackend" => p(|_, _, _| Ok(0)),
        "Lean.version.getIsRelease" => p(|_, _, _| Ok(1)),
        "_private.Init.Meta.Defs.0.Lean.version.getMajor" => p(|_, _, _| Ok(boxed(4))),
        "_private.Init.Meta.Defs.0.Lean.version.getMinor" => p(|_, _, _| Ok(boxed(37))),
        "_private.Init.Meta.Defs.0.Lean.version.getPatch" => p(|_, _, _| Ok(boxed(1))),
        "Lean.version.getSpecialDesc" => p(|rt, _, _| Ok(rt.mk_str(String::new()))),
        "Lean.getGithash" => p(|rt, _, _| Ok(rt.mk_str(String::new()))),
        _ => None,
    }
}

// ------------------------------------------------------------------------------------------- helpers

fn small_or(rt: &Rt, v: u64, big: u64) -> u64 {
    if is_scalar(v) {
        v >> 1
    } else {
        rt.nat(v).small().unwrap_or(big)
    }
}

fn pos(rt: &Rt, v: u64) -> u64 {
    small_or(rt, v, u64::MAX >> 2)
}

fn gcd(mut x: u64, mut y: u64) -> u64 {
    while y != 0 {
        (x, y) = (y, x % y);
    }
    x
}

fn nat2(rt: &mut Rt, a: &[u64], small: fn(u64, u64) -> Option<u64>, big: fn(&Nat, &Nat) -> Nat) -> R<u64> {
    if is_scalar(a[0]) && is_scalar(a[1]) {
        if let Some(r) = small(a[0] >> 1, a[1] >> 1) {
            if r < 1 << 63 {
                return Ok(boxed(r));
            }
            return Ok(rt.mk_nat(Nat::Small(r)));
        }
    }
    let r = big(&rt.nat(a[0]), &rt.nat(a[1]));
    Ok(rt.mk_nat(r))
}

// `a[0] / a[1]` and `a[0] % a[1]` for a big number and a one-limb divisor. The last such division is kept: code that
// takes digits (`toDigits`, `repr`) asks for the quotient and the remainder of the same numbers in turn.
fn small_div(rt: &mut Rt, a: &[u64]) -> Option<(Nat, u64)> {
    if is_scalar(a[0]) || !is_scalar(a[1]) {
        return None;
    }
    let (x, d) = (rt.nat(a[0]), a[1] >> 1);
    if let (Nat::Big(v), Some((w, e, q, r))) = (&x, &rt.div_cache) {
        if *e == d && std::rc::Rc::ptr_eq(v, w) {
            return Some((q.clone(), *r));
        }
    }
    let (q, r) = by_small(&x, &Nat::Small(d))?;
    if let Nat::Big(v) = x {
        rt.div_cache = Some((v, d, q.clone(), r));
    }
    Some((q, r))
}

// A big number divided by a nonzero one-limb divisor (as `toDigits` does, digit by digit), by Möller and Granlund's
// division with a precomputed reciprocal ("Improved division by invariant integers", 2011, algorithm 4), as GMP does:
// a multiplication per limb instead of a division.
fn by_small(x: &Nat, y: &Nat) -> Option<(Nat, u64)> {
    let (v, d) = match (x, y.small()) {
        (Nat::Big(v), Some(d)) if d != 0 => (v, d),
        _ => return None,
    };
    let s = d.leading_zeros();
    let dn = d << s;
    let inv = (u128::MAX / dn as u128 - (1u128 << 64)) as u64;
    let n = v.len();
    let mut q = vec![0u64; n];
    let mut r = if s == 0 { 0 } else { v[n - 1] >> (64 - s) };
    for i in (0..n).rev() {
        let u0 = if s == 0 { v[i] } else { (v[i] << s) | if i > 0 { v[i - 1] >> (64 - s) } else { 0 } };
        let p = (inv as u128 * r as u128).wrapping_add(((r as u128) << 64) | u0 as u128);
        let mut q1 = ((p >> 64) as u64).wrapping_add(1);
        let mut rem = u0.wrapping_sub(q1.wrapping_mul(dn));
        if rem > p as u64 {
            q1 = q1.wrapping_sub(1);
            rem = rem.wrapping_add(dn);
        }
        if rem >= dn {
            q1 += 1;
            rem -= dn;
        }
        q[i] = q1;
        r = rem;
    }
    Some((crate::nat::from_limbs(q), r >> s))
}

fn nat_cmp(rt: &Rt, x: u64, y: u64) -> i32 {
    if is_scalar(x) && is_scalar(y) {
        return (x > y) as i32 - (x < y) as i32;
    }
    rt.nat(x).cmp(&rt.nat(y))
}

fn nat_log2(n: &Nat) -> u64 {
    match n {
        Nat::Small(0) => 0,
        Nat::Small(x) => 63 - x.leading_zeros() as u64,
        Nat::Big(v) => 64 * (v.len() as u64 - 1) + 63 - v[v.len() - 1].leading_zeros() as u64,
    }
}

// Integers: boxed when in [-2^62, 2^62), as (negative, magnitude) objects otherwise.
const INT_MAX: i128 = 1 << 62;

fn int(rt: &Rt, v: u64) -> (bool, Nat) {
    if is_scalar(v) {
        let i = (v as i64) >> 1;
        return (i < 0, Nat::Small(i.unsigned_abs()));
    }
    match rt.h.get(v) {
        Obj::Int(s, m) => (*s, m.clone()),
        _ => (false, Nat::Small(0)),
    }
}

fn small_int(v: u64) -> Option<i128> {
    if is_scalar(v) {
        Some(((v as i64) >> 1) as i128)
    } else {
        None
    }
}

pub fn mk_int(rt: &mut Rt, neg: bool, m: Nat) -> u64 {
    if let Some(k) = m.small() {
        let i = if neg { -(k as i128) } else { k as i128 };
        if (-INT_MAX..INT_MAX).contains(&i) {
            return ((i as i64 as u64) << 1) | 1;
        }
    }
    let neg = neg && !m.is_zero();
    rt.h.alloc(Obj::Int(neg, m))
}

fn mk_int_i128(rt: &mut Rt, i: i128) -> u64 {
    if (-INT_MAX..INT_MAX).contains(&i) {
        return ((i as i64 as u64) << 1) | 1;
    }
    let m = i.unsigned_abs();
    let n = crate::nat::from_limbs(vec![m as u64, (m >> 64) as u64]);
    rt.h.alloc(Obj::Int(i < 0, n))
}

fn int2(
    rt: &mut Rt,
    a: &[u64],
    small: fn(i128, i128) -> Option<i128>,
    big: fn((bool, Nat), (bool, Nat)) -> (bool, Nat),
) -> R<u64> {
    if let (Some(x), Some(y)) = (small_int(a[0]), small_int(a[1])) {
        if let Some(r) = small(x, y) {
            return Ok(mk_int_i128(rt, r));
        }
    }
    let (s, m) = big(int(rt, a[0]), int(rt, a[1]));
    Ok(mk_int(rt, s, m))
}

fn int_add(x: (bool, Nat), y: (bool, Nat)) -> (bool, Nat) {
    if x.0 == y.0 {
        return (x.0, x.1.add(&y.1));
    }
    if x.1.cmp(&y.1) >= 0 {
        (x.0, x.1.sub(&y.1))
    } else {
        (y.0, y.1.sub(&x.1))
    }
}

// Euclidean division: the remainder is in [0, |y|).
fn int_ediv(x: (bool, Nat), y: (bool, Nat)) -> (bool, Nat) {
    if y.1.is_zero() {
        return (false, Nat::Small(0));
    }
    let (q, r) = (x.1.div(&y.1), x.1.rem(&y.1));
    if !x.0 {
        (y.0, q)
    } else if r.is_zero() {
        (!y.0, q)
    } else {
        (!y.0, q.add(&Nat::Small(1)))
    }
}

fn int_emod(x: (bool, Nat), y: (bool, Nat)) -> (bool, Nat) {
    if y.1.is_zero() {
        return x;
    }
    let r = x.1.rem(&y.1);
    if !x.0 || r.is_zero() {
        (false, r)
    } else {
        (false, y.1.sub(&r))
    }
}

fn int_cmp(rt: &Rt, x: u64, y: u64) -> i32 {
    if let (Some(a), Some(b)) = (small_int(x), small_int(y)) {
        return (a > b) as i32 - (a < b) as i32;
    }
    let (a, b) = (int(rt, x), int(rt, y));
    let neg_a = a.0 && !a.1.is_zero();
    let neg_b = b.0 && !b.1.is_zero();
    match (neg_a, neg_b) {
        (false, true) => 1,
        (true, false) => -1,
        (false, false) => a.1.cmp(&b.1),
        (true, true) => b.1.cmp(&a.1),
    }
}

// Whether `p` (a borrowed closure) gives `want` on some character.
fn any_char(rt: &mut Rt, p: u64, cs: impl Iterator<Item = char>, want: bool) -> R<bool> {
    for c in cs {
        rt.h.inc(p);
        if (rt.apply(p, &[boxed(c as u64)])? == boxed(1)) == want {
            return Ok(true);
        }
    }
    Ok(false)
}

// A `Substring.Raw`: its string, start and stop byte positions.
fn substr(rt: &Rt, v: u64) -> (u64, usize, usize) {
    match rt.h.get(v) {
        Obj::Ctor(_, 3, w) => (w[0], pos(rt, w[1]) as usize, pos(rt, w[2]) as usize),
        _ => (v, 0, 0),
    }
}

fn mk_substr(rt: &mut Rt, s: u64, i: usize, j: usize) -> u64 {
    rt.h.inc(s);
    rt.h.alloc(Obj::Ctor(0, 3, vec![s, boxed(i as u64), boxed(j as u64)]))
}

// `s[i..j]`, clamped to the string and to character boundaries.
fn slice(s: &str, i: usize, j: usize) -> &str {
    let j = j.min(s.len());
    if i >= j || !s.is_char_boundary(i) {
        return "";
    }
    let mut j2 = j;
    while !s.is_char_boundary(j2) {
        j2 += 1;
    }
    &s[i..j2]
}

fn str_lt(x: &str, y: &str) -> bool {
    // Lean compares lists of characters, which for UTF-8 is the order of the bytes
    x.as_bytes() < y.as_bytes()
}

fn char_len(lead: u8) -> u64 {
    if lead < 0x80 {
        1
    } else if lead & 0xe0 == 0xc0 {
        2
    } else if lead & 0xf0 == 0xe0 {
        3
    } else if lead & 0xf8 == 0xf0 {
        4
    } else {
        1
    }
}

fn str_get(s: &str, i: u64) -> Option<char> {
    let i = i as usize;
    if i >= s.len() || !s.is_char_boundary(i) {
        return None;
    }
    s[i..].chars().next()
}

// `memcmpStr s t sOff tOff len`
fn memcmp(rt: &Rt, a: &[u64]) -> std::cmp::Ordering {
    let (s, t) = (rt.str(a[0]).as_bytes(), rt.str(a[1]).as_bytes());
    let (i, j, n) = (pos(rt, a[2]) as usize, pos(rt, a[3]) as usize, pos(rt, a[4]) as usize);
    let x = s.get(i..i.saturating_add(n)).unwrap_or(&[]);
    let y = t.get(j..j.saturating_add(n)).unwrap_or(&[]);
    x.cmp(y)
}

// MurmurHash64A, as Lean's runtime (`hash_str`).
pub fn hash_str(s: &[u8], seed: u64) -> u64 {
    let m: u64 = 0xc6a4a7935bd1e995;
    let r = 47;
    let mut h = seed ^ (s.len() as u64).wrapping_mul(m);
    let mut chunks = s.chunks_exact(8);
    for c in &mut chunks {
        let mut k = u64::from_le_bytes([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]]);
        k = k.wrapping_mul(m);
        k ^= k >> r;
        k = k.wrapping_mul(m);
        h ^= k;
        h = h.wrapping_mul(m);
    }
    let rest = chunks.remainder();
    if !rest.is_empty() {
        for (i, x) in rest.iter().enumerate() {
            h ^= (*x as u64) << (8 * i);
        }
        h = h.wrapping_mul(m);
    }
    h ^= h >> r;
    h = h.wrapping_mul(m);
    h ^= h >> r;
    h
}

// lean_name_eq: the hash Lean keeps in each name decides most comparisons.
fn name_eq(rt: &Rt, mut x: u64, mut y: u64) -> bool {
    while x != y {
        let (Obj::Ctor(t, 2, v), Obj::Ctor(u, 2, w)) = (rt.h.get(x), rt.h.get(y)) else { return false };
        if t != u || v.get(2) != w.get(2) {
            return false;
        }
        let same = if *t == 1 { rt.str(v[1]) == rt.str(w[1]) } else { nat_cmp(rt, v[1], w[1]) == 0 };
        if !same {
            return false;
        }
        (x, y) = (v[0], w[0]);
    }
    true
}

pub fn mix_hash(mut h: u64, mut k: u64) -> u64 {
    let m: u64 = 0xc6a4a7935bd1e995;
    k = k.wrapping_mul(m);
    k ^= k >> 47;
    k ^= m;
    h ^= k;
    h.wrapping_mul(m)
}

fn list(rt: &Rt, mut l: u64) -> Vec<u64> {
    let mut v = Vec::new();
    while !is_scalar(l) {
        match rt.h.get(l) {
            Obj::Ctor(1, 2, w) => {
                v.push(w[0]);
                l = w[1];
            }
            _ => break,
        }
    }
    v
}

fn arr(rt: &Rt, v: u64) -> &Vec<u64> {
    static EMPTY: Vec<u64> = Vec::new();
    match rt.h.get(v) {
        Obj::Array(a) => a,
        _ => &EMPTY,
    }
}

fn bytes(rt: &Rt, v: u64) -> &Vec<u8> {
    static EMPTY: Vec<u8> = Vec::new();
    match rt.h.get(v) {
        Obj::Bytes(a) => a,
        _ => &EMPTY,
    }
}

// The owned array `v`, or a copy of it if it is shared (the original released), to update in place.
fn unique_arr(rt: &mut Rt, v: u64) -> u64 {
    if rt.h.exclusive(v) {
        return v;
    }
    let a = arr(rt, v).clone();
    for x in &a {
        rt.h.inc(*x);
    }
    rt.h.dec(v);
    rt.h.alloc(Obj::Array(a))
}

fn unique_bytes(rt: &mut Rt, v: u64) -> u64 {
    if rt.h.exclusive(v) {
        return v;
    }
    let a = bytes(rt, v).clone();
    rt.h.dec(v);
    rt.h.alloc(Obj::Bytes(a))
}

fn unique_str(rt: &mut Rt, v: u64) -> u64 {
    if rt.h.exclusive(v) {
        return v;
    }
    let s = rt.str(v).to_string();
    rt.h.dec(v);
    rt.mk_str(s)
}

fn array_set(rt: &mut Rt, a: u64, i: usize, x: u64) -> R<u64> {
    if i >= arr(rt, a).len() {
        rt.h.dec(x);
        return Ok(a);
    }
    let v = unique_arr(rt, a);
    let old = match rt.h.get_mut(v) {
        Obj::Array(y) => std::mem::replace(&mut y[i], x),
        _ => UNIT,
    };
    rt.h.dec(old);
    Ok(v)
}

fn task_value(rt: &mut Rt, t: u64) -> u64 {
    let v = match rt.h.get(t) {
        Obj::Task(v) => *v,
        _ => UNIT,
    };
    rt.h.inc(v);
    rt.h.dec(t);
    v
}

fn ref_get(rt: &Rt, r: u64) -> u64 {
    match rt.h.get(r) {
        Obj::Ref(v) => *v,
        _ => UNIT,
    }
}

fn ref_replace(rt: &mut Rt, r: u64, x: u64) -> u64 {
    match rt.h.get_mut(r) {
        Obj::Ref(v) => std::mem::replace(v, x),
        _ => UNIT,
    }
}

fn std_handle(k: u32) -> Handle {
    match k {
        0 => Handle::Stdin,
        1 => Handle::Stdout,
        _ => Handle::Stderr,
    }
}

// `IO.getStdout` and the others: the current stream, at first the one of the process's handle.
fn stream(rt: &mut Rt, k: u32) -> R<u64> {
    let cur = match k {
        0 => rt.stdin,
        1 => rt.stdout,
        _ => rt.stderr,
    };
    let s = match cur {
        Some(s) => s,
        None => {
            let h = rt.h.alloc(Obj::Handle(std_handle(k)));
            let f = rt.fun_id("IO.FS.Stream.ofHandle");
            let s = rt.call(f, &[h])?;
            match k {
                0 => rt.stdin = Some(s),
                1 => rt.stdout = Some(s),
                _ => rt.stderr = Some(s),
            }
            s
        }
    };
    rt.h.inc(s);
    Ok(s)
}

fn io_unit(rt: &mut Rt, r: std::io::Result<()>) -> R<u64> {
    match r {
        Ok(()) => Ok(rt.io_ok(UNIT)),
        Err(e) => io_error(rt, e, None),
    }
}

// An `IO.Error` from an OS error, built by Lean's own functions as Lean's runtime does.
fn io_error(rt: &mut Rt, e: std::io::Error, file: Option<String>) -> R<u64> {
    let code = e.raw_os_error().unwrap_or(0) as u64;
    let mut details = e.to_string();
    if let Some(i) = details.find(" (os error") {
        details.truncate(i);
    }
    use std::io::ErrorKind as K;
    let (with_file, without) = match e.kind() {
        K::NotFound => ("IO.Error.mkNoFileOrDirectory", "IO.Error.mkNoFileOrDirectory"),
        K::PermissionDenied => ("IO.Error.mkPermissionDeniedFile", "IO.Error.mkPermissionDenied"),
        K::AlreadyExists => ("IO.Error.mkAlreadyExistsFile", "IO.Error.mkAlreadyExists"),
        K::InvalidInput => ("IO.Error.mkInvalidArgumentFile", "IO.Error.mkInvalidArgument"),
        _ => ("IO.Error.mkOtherError", "IO.Error.mkOtherError"),
    };
    let d = rt.mk_str(details);
    let err = match file {
        Some(f) if with_file != "IO.Error.mkOtherError" => {
            let f = rt.mk_str(f);
            let g = rt.fun_id(with_file);
            rt.call(g, &[f, code, d])?
        }
        _ => {
            let g = rt.fun_id(without);
            rt.call(g, &[code, d])?
        }
    };
    Ok(rt.io_err(err))
}

fn panic_msg(rt: &mut Rt, m: &str) {
    rt.flush();
    eprintln!("{}", m);
}

// ------------------------------------------------------------------------------------------- fixed-width integers

// `UInt8`...`UInt64`, `USize`, `Int8`...`Int64`, `ISize`: (bits, signed), and the operation, in `aux`.
const FAMILIES: [(&str, u32, bool); 10] = [
    ("UInt8", 8, false),
    ("UInt16", 16, false),
    ("UInt32", 32, false),
    ("UInt64", 64, false),
    ("USize", 64, false),
    ("Int8", 8, true),
    ("Int16", 16, true),
    ("Int32", 32, true),
    ("Int64", 64, true),
    ("ISize", 64, true),
];

const OPS: [&str; 33] = [
    "add",
    "sub",
    "mul",
    "div",
    "mod",
    "land",
    "lor",
    "xor",
    "shiftLeft",
    "shiftRight",
    "complement",
    "neg",
    "decEq",
    "decLt",
    "decLe",
    "ofNat",
    "ofNatLT",
    "ofBitVec",
    "ofInt",
    "toNat",
    "toBitVec",
    "toInt",
    "log2",
    "abs",
    "toFloat",
    "toFloat32",
    "mulMod",
    "repr",
    "ofNat32",
    "toNatClampNeg",
    "ofIntLE",
    "ofIntTruncate",
    "ofNatTruncate",
];

// conversions to another family: `toUInt8`, `toInt64`, `toUSize`...
fn fixed_lookup(name: &str) -> Option<Prim> {
    let (fam, op) = name.split_once('.')?;
    let fi = FAMILIES.iter().position(|f| f.0 == fam)? as u32;
    let oi = match OPS.iter().position(|o| *o == op) {
        Some(o) => o as u32,
        None => 64 + FAMILIES.iter().position(|f| op.strip_prefix("to") == Some(f.0))? as u32,
    };
    if matches!(op, "toNatClampNeg" | "ofIntLE" | "ofIntTruncate" | "ofNatTruncate") {
        return None;
    }
    Some(Prim { f: fixed, owns: false, aux: fi | (oi << 8) })
}

fn sext(x: u64, bits: u32) -> i64 {
    if bits == 64 {
        x as i64
    } else {
        ((x << (64 - bits)) as i64) >> (64 - bits)
    }
}

fn fixed(rt: &mut Rt, a: &[u64], aux: u32) -> R<u64> {
    let (_, bits, signed) = FAMILIES[(aux & 0xff) as usize];
    let op = aux >> 8;
    let mask = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
    let m = |x: u64| x & mask;
    let s = |x: u64| sext(x, bits);
    let x = a.first().copied().unwrap_or(0);
    let y = a.get(1).copied().unwrap_or(0);
    let shift = |y: u64| if signed { (s(y).rem_euclid(bits as i64)) as u32 } else { (y % bits as u64) as u32 };
    let cmp = |x: u64, y: u64| if signed { s(x).cmp(&s(y)) } else { m(x).cmp(&m(y)) };
    Ok(match op {
        0 => m(x.wrapping_add(y)),
        1 => m(x.wrapping_sub(y)),
        2 => m(x.wrapping_mul(y)),
        3 => {
            if m(y) == 0 {
                0
            } else if signed {
                m(s(x).wrapping_div(s(y)) as u64)
            } else {
                m(x) / m(y)
            }
        }
        4 => {
            if m(y) == 0 {
                m(x)
            } else if signed {
                m(s(x).wrapping_rem(s(y)) as u64)
            } else {
                m(x) % m(y)
            }
        }
        5 => x & y,
        6 => x | y,
        7 => x ^ y,
        8 => m(x << shift(y)),
        9 => {
            if signed {
                m((s(x) >> shift(y)) as u64)
            } else {
                m(x) >> shift(y)
            }
        }
        10 => m(!x),
        11 => m(x.wrapping_neg()),
        12 => b(m(x) == m(y)),
        13 => b(cmp(x, y) == std::cmp::Ordering::Less),
        14 => b(cmp(x, y) != std::cmp::Ordering::Greater),
        15..=17 | 28 => {
            // from a Nat: its value modulo 2^bits
            if is_scalar(x) {
                m(x >> 1)
            } else {
                match rt.nat(x) {
                    Nat::Big(v) => m(v[0]),
                    Nat::Small(k) => m(k),
                }
            }
        }
        18 => {
            let (neg, n) = int(rt, x);
            let low = match n {
                Nat::Big(v) => v[0],
                Nat::Small(k) => k,
            };
            m(if neg { low.wrapping_neg() } else { low })
        }
        19 | 20 => rt.mk_nat(Nat::Small(m(x))),
        21 => mk_int_i128(rt, s(x) as i128),
        22 => {
            if m(x) == 0 {
                0
            } else {
                63 - m(x).leading_zeros() as u64
            }
        }
        23 => m(s(x).wrapping_abs() as u64),
        24 => (if signed { s(x) as f64 } else { m(x) as f64 }).to_bits(),
        25 => (if signed { s(x) as f32 } else { m(x) as f32 }).to_bits() as u64,
        26 => {
            let n = a[2];
            if n == 0 {
                m(x.wrapping_mul(y))
            } else {
                ((x as u128 * y as u128) % n as u128) as u64
            }
        }
        27 => rt.mk_str(m(x).to_string()),
        _ if op >= 64 => {
            let (_, tb, _) = FAMILIES[(op - 64) as usize];
            let v = if signed { s(x) as u64 } else { m(x) };
            if tb == 64 {
                v
            } else {
                v & ((1u64 << tb) - 1)
            }
        }
        _ => return Err(format!("fixed-width operation {} not implemented", op)),
    })
}

// ------------------------------------------------------------------------------------------- floats

fn float_lookup(name: &str) -> Option<Prim> {
    let (fam, op) = name.split_once('.')?;
    let single = match fam {
        "Float" => false,
        "Float32" => true,
        _ => return None,
    };
    let oi = FLOAT_OPS.iter().position(|o| *o == op)? as u32;
    Some(Prim { f: float, owns: false, aux: oi | ((single as u32) << 8) })
}

const FLOAT_OPS: [&str; 57] = [
    "add",
    "sub",
    "mul",
    "div",
    "neg",
    "beq",
    "decLt",
    "decLe",
    "lt",
    "le",
    "sqrt",
    "abs",
    "floor",
    "ceil",
    "round",
    "sin",
    "cos",
    "tan",
    "asin",
    "acos",
    "atan",
    "atan2",
    "sinh",
    "cosh",
    "tanh",
    "asinh",
    "acosh",
    "atanh",
    "exp",
    "exp2",
    "log",
    "log2",
    "log10",
    "pow",
    "cbrt",
    "isNaN",
    "isFinite",
    "isInf",
    "toString",
    "ofBits",
    "toBits",
    "toUInt8",
    "toUInt16",
    "toUInt32",
    "toUInt64",
    "toUSize",
    "scaleB",
    "frExp",
    "toFloat",
    "toFloat32",
    "ofModel",
    "toModel",
    "toInt8",
    "toInt16",
    "toInt32",
    "toInt64",
    "toISize",
];

fn float(rt: &mut Rt, a: &[u64], aux: u32) -> R<u64> {
    let single = aux >> 8 == 1;
    let op = aux & 0xff;
    let get = |v: u64| if single { f32::from_bits(v as u32) as f64 } else { f64::from_bits(v) };
    let put = |x: f64| if single { (x as f32).to_bits() as u64 } else { x.to_bits() };
    let x = a.first().map(|v| get(*v)).unwrap_or(0.0);
    let y = a.get(1).map(|v| get(*v)).unwrap_or(0.0);
    Ok(match op {
        0 => put(x + y),
        1 => put(x - y),
        2 => put(x * y),
        3 => put(x / y),
        4 => put(-x),
        5 => b(x == y),
        6 | 8 => b(x < y),
        7 | 9 => b(x <= y),
        10 => put(x.sqrt()),
        11 => put(x.abs()),
        12 => put(x.floor()),
        13 => put(x.ceil()),
        14 => put(x.round()),
        15 => put(x.sin()),
        16 => put(x.cos()),
        17 => put(x.tan()),
        18 => put(x.asin()),
        19 => put(x.acos()),
        20 => put(x.atan()),
        21 => put(x.atan2(y)),
        22 => put(x.sinh()),
        23 => put(x.cosh()),
        24 => put(x.tanh()),
        25 => put(x.asinh()),
        26 => put(x.acosh()),
        27 => put(x.atanh()),
        28 => put(x.exp()),
        29 => put(x.exp2()),
        30 => put(x.ln()),
        31 => put(x.log2()),
        32 => put(x.log10()),
        33 => put(x.powf(y)),
        34 => put(x.cbrt()),
        35 => b(x.is_nan()),
        36 => b(x.is_finite()),
        37 => b(x.is_infinite()),
        38 => {
            let s = if x.is_nan() {
                "NaN".to_string()
            } else if x.is_infinite() {
                if x > 0.0 { "inf" } else { "-inf" }.to_string()
            } else {
                format!("{:.6}", x)
            };
            rt.mk_str(s)
        }
        39 => a[0],
        40 => a[0],
        41 => x as u8 as u64,
        42 => x as u16 as u64,
        43 => x as u32 as u64,
        44 | 45 => x as u64,
        46 => {
            let (neg, n) = int(rt, a[1]);
            let e = n.small().unwrap_or(1 << 20).min(1 << 20) as i64;
            put(scale_b(x, if neg { -e } else { e }))
        }
        47 => {
            let (m, e) = fr_exp(x);
            let e = mk_int_i128(rt, e as i128);
            let m = rt.h.alloc(Obj::Ctor(0, 0, vec![put(m)]));
            rt.h.alloc(Obj::Ctor(0, 2, vec![m, e]))
        }
        48 => (x).to_bits(),
        49 => (x as f32).to_bits() as u64,
        50 | 51 => a[0],
        52 => x as i8 as u8 as u64,
        53 => x as i16 as u16 as u64,
        54 => x as i32 as u32 as u64,
        55 | 56 => x as i64 as u64,
        _ => return Err(format!("float operation {} not implemented", op)),
    })
}

// x * 2^e, in steps that stay exact until the last
fn scale_b(mut x: f64, mut e: i64) -> f64 {
    while e > 1000 {
        x *= f64::from_bits(((1023 + 1000) as u64) << 52);
        e -= 1000;
    }
    while e < -1000 {
        x *= f64::from_bits(((1023 - 1000) as u64) << 52);
        e += 1000;
    }
    x * f64::from_bits(((1023 + e) as u64) << 52)
}

// C's frexp: x = m * 2^e with |m| in [0.5, 1)
fn fr_exp(x: f64) -> (f64, i64) {
    if x == 0.0 || !x.is_finite() {
        return (x, 0);
    }
    let mut e = ((x.to_bits() >> 52) & 0x7ff) as i64;
    let mut y = x;
    if e == 0 {
        y = x * f64::from_bits(((1023 + 64) as u64) << 52);
        e = ((y.to_bits() >> 52) & 0x7ff) as i64 - 64;
    }
    let m = f64::from_bits((y.to_bits() & !(0x7ffu64 << 52)) | (1022u64 << 52));
    (m, e - 1022)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn division_by_one_limb_agrees_with_nat() {
        let mut x: u64 = 0x2545_f491_4f6c_dd1d;
        let mut next = || {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x
        };
        for k in 0..2000 {
            let limbs: Vec<u64> = (0..2 + k % 9).map(|_| next()).collect();
            let a = crate::nat::from_limbs(limbs);
            let d = match k % 4 {
                0 => next(),
                1 => next() >> 40,
                2 => 10,
                _ => (next() >> 1) | 1 << 63,
            }
            .max(1);
            let (q, r) = by_small(&a, &Nat::Small(d)).unwrap();
            assert!(q.eq(&a.div(&Nat::Small(d))) && Nat::Small(r).eq(&a.rem(&Nat::Small(d))));
        }
    }
}
