// Written by scripts/plain.py from src/limbs.rt: edit that file instead.
// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// Limb arithmetic whose contracts Rattle proves. Little-endian u64 limbs stand for Σ limbᵢ · 2⁶⁴ⁱ, which
// `specs.value` defines. rustc reads `src/plain/limbs.rs`, this file without its contracts, which
// `scripts/plain.py` writes.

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
