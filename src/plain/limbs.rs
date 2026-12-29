// Written by scripts/plain.py from src/limbs.rt: edit that file instead.
// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// Limb arithmetic whose contracts Rattle proves. Little-endian u64 limbs stand for Σ limbᵢ · 2⁶⁴ⁱ, which
// `specs.value` defines. rustc reads `src/plain/limbs.rs`, this file without its contracts, which
// `scripts/plain.py` writes. The public functions are `#[inline]`: rustc then compiles each into its callers'
// codegen unit in nat.rs, as before they moved here, which keeps LLVM's code for nat.rs as fast as it was.

#[inline]
pub fn add_limbs(a: &[u64], b: &[u64]) -> Vec<u64> {
    if a.len() >= b.len() {
        add_long(a, b)
    } else {
        add_long(b, a)
    }
}

fn add_long(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = Vec::with_capacity(a.len() + 1);
    let mut carry = false;
    let mut i = 0;
    while i < a.len() {
        let y = if i < b.len() { b[i] } else { 0 };
        let (s1, c1) = a[i].overflowing_add(y);
        let (s2, c2) = s1.overflowing_add(carry as u64);
        out.push(s2);
        carry = c1 || c2;
        i += 1;
    }
    if carry {
        out.push(1);
    }
    out
}

// -1, 0 or 1 as a's number is below, equal to or above b's, for limbs with no zero on top (which a length compares).
#[inline]
pub fn cmp_limbs(a: &[u64], b: &[u64]) -> i32 {
    if a.len() != b.len() {
        return if a.len() < b.len() { -1 } else { 1 };
    }
    let mut i = a.len();
    while i > 0 {
        i -= 1;
        if a[i] != b[i] {
            return if a[i] < b[i] { -1 } else { 1 };
        }
    }
    0
}

// a -= b, when a's number is at least b's (so that b's limbs past a's length are zero).
#[inline]
pub fn sub_in_place(a: &mut [u64], b: &[u64]) {
    let mut borrow = false;
    let mut i = 0;
    while i < a.len() && (i < b.len() || borrow) {
        let y = if i < b.len() { b[i] } else { 0 };
        let (d1, b1) = a[i].overflowing_sub(y);
        let (d2, b2) = d1.overflowing_sub(borrow as u64);
        a[i] = d2;
        borrow = b1 || b2;
        i += 1;
    }
}

// Below this many limbs in the shorter factor, schoolbook multiplication is faster than Karatsuba.
const KARATSUBA: usize = 32;

// One limb's worth, 2⁶⁴: `t % BASE` is the low limb of a u128 (rustc compiles it to a plain truncation).
const BASE: u128 = 1 << 64;

// Drops the zero limbs on top, which leaves the number the same.
#[inline]
pub fn trim(v: &mut Vec<u64>) {
    while let Some(&0) = v.last() {
        v.pop();
    }
}

// acc += x · 2^(64·shift), when the sum fits in acc's limbs and x has no zero limb on top.
fn add_shifted(acc: &mut [u64], x: &[u64], shift: usize) {
    let mut carry = false;
    let mut i = 0;
    while i < x.len() || carry {
        let y = if i < x.len() { x[i] } else { 0 };
        let (s1, c1) = acc[shift + i].overflowing_add(y);
        let (s2, c2) = s1.overflowing_add(carry as u64);
        acc[shift + i] = s2;
        carry = c1 || c2;
        i += 1;
    }
}

// The product, in a.len() + b.len() limbs (with leading zeros).
#[inline]
pub fn mul_school(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = vec![0u64; a.len() + b.len()];
    let mut i = 0;
    while i < a.len() {
        let x = a[i] as u128;
        if x != 0 {
            let mut carry: u128 = 0;
            let mut j = 0;
            while j < b.len() {
                let t = x * (b[j] as u128) + (out[i + j] as u128) + carry;
                out[i + j] = (t % BASE) as u64;
                carry = t >> 64;
                j += 1;
            }
            out[i + b.len()] = carry as u64;
        }
        i += 1;
    }
    out
}

// The product, in a.len() + b.len() limbs (with leading zeros), or none if a factor has none.
#[inline]
pub fn mul_limbs(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    if b.is_empty() {
        return Vec::new();
    }
    if b.len() < KARATSUBA {
        return mul_school(a, b);
    }
    let mut out = vec![0u64; a.len() + b.len()];
    if a.len() >= 2 * b.len() {
        // unbalanced: a in pieces of b's size
        let mut i = 0;
        while i < a.len() {
            let end = if i + b.len() < a.len() { i + b.len() } else { a.len() };
            let mut p = mul_limbs(&a[i..end], b);
            trim(&mut p);
            add_shifted(&mut out, &p, i);
            i = end;
        }
        return out;
    }
    // Karatsuba: a = a1·B^m + a0 and b = b1·B^m + b0, with m < b.len()
    let m = a.len() / 2;
    let (a0, a1) = a.split_at(m);
    let (b0, b1) = b.split_at(m);
    let mut z0 = mul_limbs(a0, b0);
    let mut z2 = mul_limbs(a1, b1);
    let mut z1 = mul_limbs(&add_limbs(a0, a1), &add_limbs(b0, b1));
    trim(&mut z0);
    trim(&mut z2);
    sub_in_place(&mut z1, &z0);
    sub_in_place(&mut z1, &z2);
    trim(&mut z1);
    add_shifted(&mut out, &z0, 0);
    add_shifted(&mut out, &z1, m);
    add_shifted(&mut out, &z2, 2 * m);
    out
}

// (a / d, a % d) for a one-limb d != 0.
#[inline]
pub fn divmod_small(a: &[u64], d: u64) -> (Vec<u64>, u64) {
    let mut q = vec![0u64; a.len()];
    let mut r: u128 = 0;
    let mut i = a.len();
    while i > 0 {
        i -= 1;
        let cur = (r << 64) | (a[i] as u128);
        q[i] = (cur / d as u128) as u64;
        r = cur % d as u128;
    }
    (q, r as u64)
}

// a << s for s < 64, with the limb shifted out on top when `extra`.
#[inline]
pub fn shl_bits(a: &[u64], s: u32, extra: bool) -> Vec<u64> {
    let mut out = Vec::with_capacity(a.len() + 1);
    let mut carry = 0u64;
    for &x in a {
        out.push(if s == 0 { x } else { (x << s) | carry });
        carry = if s == 0 { 0 } else { x >> (64 - s) };
    }
    if extra {
        out.push(carry);
    }
    out
}

// (a / b, a % b) by Knuth's algorithm D (TAOCP vol. 2, 4.3.1), for b with no zero limb on top; (0, a) for an empty b.
#[inline]
pub fn divmod_limbs(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    if b.is_empty() || b[b.len() - 1] == 0 {
        return (Vec::new(), a.to_vec());
    }
    if cmp_limbs(a, b) < 0 {
        return (Vec::new(), a.to_vec());
    }
    if b.len() == 1 {
        let (q, r) = divmod_small(a, b[0]);
        return (q, vec![r]);
    }
    // normalize: the divisor's top limb gets its top bit set, which keeps each quotient estimate within 2 of the digit
    let s = b[b.len() - 1].leading_zeros();
    let bn = shl_bits(b, s, false);
    let mut an = shl_bits(a, s, true);
    let n = bn.len();
    let m = an.len() - n;
    let mut q = vec![0u64; m];
    let (btop, bnext) = (bn[n - 1] as u128, bn[n - 2] as u128);
    let base: u128 = 1 << 64;
    let mut j = m;
    while j > 0 {
        j -= 1;
        // estimate the quotient digit from the remainder's top two limbs, corrected with the divisor's second limb
        let num = ((an[j + n] as u128) << 64) | an[j + n - 1] as u128;
        let mut qhat = num / btop;
        let mut rhat = num % btop;
        while qhat >= base || qhat * bnext > ((rhat << 64) | an[j + n - 2] as u128) {
            qhat -= 1;
            rhat += btop;
            if rhat >= base {
                break;
            }
        }
        // an[j..=j+n] -= qhat * bn
        let mut borrow: u64 = 0;
        let mut carry: u128 = 0;
        let mut i = 0;
        while i < n {
            let p = qhat * bn[i] as u128 + carry;
            carry = p >> 64;
            let (d1, b1) = an[i + j].overflowing_sub((p % BASE) as u64);
            let (d2, b2) = d1.overflowing_sub(borrow);
            an[i + j] = d2;
            borrow = (b1 || b2) as u64;
            i += 1;
        }
        let (d1, b1) = an[j + n].overflowing_sub(carry as u64);
        let (d2, b2) = d1.overflowing_sub(borrow);
        an[j + n] = d2;
        if b1 || b2 {
            // the estimate was one too large: add the divisor back
            qhat -= 1;
            let mut c = false;
            let mut i = 0;
            while i < n {
                let (s1, c1) = an[i + j].overflowing_add(bn[i]);
                let (s2, c2) = s1.overflowing_add(c as u64);
                an[i + j] = s2;
                c = c1 || c2;
                i += 1;
            }
            an[j + n] = an[j + n].wrapping_add(c as u64);
        }
        q[j] = qhat as u64;
    }
    // the remainder is an[..n] >> s (an[n] is 0 now)
    let mut r = vec![0u64; n];
    let mut i = 0;
    while i < n {
        r[i] = if s == 0 { an[i] } else { (an[i] >> s) | (an[i + 1] << (64 - s)) };
        i += 1;
    }
    (q, r)
}
