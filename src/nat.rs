// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// Arbitrary-precision naturals. Values that fit in u64 stay in `Small`, without allocating; the others are
// little-endian u32 limbs with no trailing zeros, always greater than u64::MAX.

use std::rc::Rc;

#[derive(Clone)]
pub enum Nat {
    Small(u64),
    Big(Rc<Vec<u32>>),
}

fn limbs(n: &Nat) -> Vec<u32> {
    match n {
        Nat::Small(x) => {
            let mut v = Vec::new();
            let lo = (*x & 0xffff_ffff) as u32;
            let hi = (*x >> 32) as u32;
            if lo != 0 || hi != 0 {
                v.push(lo);
            }
            if hi != 0 {
                v.push(hi);
            }
            v
        }
        Nat::Big(v) => {
            let mut out = Vec::with_capacity(v.len());
            for x in v.iter() {
                out.push(*x);
            }
            out
        }
    }
}

fn from_limbs(mut v: Vec<u32>) -> Nat {
    while !v.is_empty() && v[v.len() - 1] == 0 {
        v.pop();
    }
    if v.len() <= 2 {
        let mut x: u64 = 0;
        if v.len() == 2 {
            x = (v[1] as u64) << 32;
        }
        if !v.is_empty() {
            x |= v[0] as u64;
        }
        Nat::Small(x)
    } else {
        Nat::Big(Rc::new(v))
    }
}

fn cmp_limbs(a: &[u32], b: &[u32]) -> i32 {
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

fn add_limbs(a: &[u32], b: &[u32]) -> Vec<u32> {
    let n = if a.len() > b.len() { a.len() } else { b.len() };
    let mut out = Vec::with_capacity(n + 1);
    let mut carry: u64 = 0;
    let mut i = 0;
    while i < n {
        let x = if i < a.len() { a[i] as u64 } else { 0 };
        let y = if i < b.len() { b[i] as u64 } else { 0 };
        let s = x + y + carry;
        out.push((s & 0xffff_ffff) as u32);
        carry = s >> 32;
        i += 1;
    }
    if carry != 0 {
        out.push(carry as u32);
    }
    out
}

// a - b, with a >= b.
fn sub_limbs(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len());
    let mut borrow: u64 = 0;
    let mut i = 0;
    while i < a.len() {
        let x = a[i] as u64;
        let y = (if i < b.len() { b[i] as u64 } else { 0 }) + borrow;
        if x >= y {
            out.push((x - y) as u32);
            borrow = 0;
        } else {
            out.push((x + (1u64 << 32) - y) as u32);
            borrow = 1;
        }
        i += 1;
    }
    out
}

fn mul_limbs(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::with_capacity(a.len() + b.len());
    let mut k = 0;
    while k < a.len() + b.len() {
        out.push(0);
        k += 1;
    }
    let mut i = 0;
    while i < a.len() {
        let mut carry: u64 = 0;
        let x = a[i] as u64;
        let mut j = 0;
        while j < b.len() {
            let t = x * (b[j] as u64) + (out[i + j] as u64) + carry;
            out[i + j] = (t & 0xffff_ffff) as u32;
            carry = t >> 32;
            j += 1;
        }
        let mut p = i + b.len();
        while carry != 0 {
            let t = (out[p] as u64) + carry;
            out[p] = (t & 0xffff_ffff) as u32;
            carry = t >> 32;
            p += 1;
        }
        i += 1;
    }
    out
}

fn shl1(v: &mut Vec<u32>, bit: u32) {
    let mut carry = bit;
    let mut i = 0;
    while i < v.len() {
        let x = v[i];
        v[i] = (x << 1) | carry;
        carry = x >> 31;
        i += 1;
    }
    if carry != 0 {
        v.push(carry);
    }
}

fn trim(v: &mut Vec<u32>) {
    while !v.is_empty() && v[v.len() - 1] == 0 {
        v.pop();
    }
}

// (a / b, a % b) with b != 0, by bitwise long division (only for numbers that do not fit in u64).
fn divmod_limbs(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
    let mut q: Vec<u32> = Vec::new();
    let mut k = 0;
    while k < a.len() {
        q.push(0);
        k += 1;
    }
    let mut r: Vec<u32> = Vec::new();
    let mut i = a.len() * 32;
    while i > 0 {
        i -= 1;
        let bit = (a[i / 32] >> (i % 32)) & 1;
        shl1(&mut r, bit);
        trim(&mut r);
        if cmp_limbs(&r, b) >= 0 {
            r = sub_limbs(&r, b);
            trim(&mut r);
            q[i / 32] |= 1u32 << (i % 32);
        }
    }
    (q, r)
}

impl Nat {
    pub fn zero() -> Nat {
        Nat::Small(0)
    }

    pub fn small(&self) -> Option<u64> {
        match self {
            Nat::Small(x) => Some(*x),
            Nat::Big(_) => None,
        }
    }

    pub fn is_zero(&self) -> bool {
        match self {
            Nat::Small(x) => *x == 0,
            Nat::Big(_) => false,
        }
    }

    pub fn cmp(&self, o: &Nat) -> i32 {
        match (self, o) {
            (Nat::Small(a), Nat::Small(b)) => {
                if *a < *b {
                    -1
                } else if *a > *b {
                    1
                } else {
                    0
                }
            }
            (Nat::Small(_), Nat::Big(_)) => -1,
            (Nat::Big(_), Nat::Small(_)) => 1,
            (Nat::Big(a), Nat::Big(b)) => cmp_limbs(a, b),
        }
    }

    pub fn eq(&self, o: &Nat) -> bool {
        self.cmp(o) == 0
    }

    pub fn le(&self, o: &Nat) -> bool {
        self.cmp(o) <= 0
    }

    pub fn add(&self, o: &Nat) -> Nat {
        if let (Nat::Small(a), Nat::Small(b)) = (self, o) {
            if let Some(s) = a.checked_add(*b) {
                return Nat::Small(s);
            }
        }
        from_limbs(add_limbs(&limbs(self), &limbs(o)))
    }

    pub fn succ(&self) -> Nat {
        self.add(&Nat::Small(1))
    }

    // Truncated subtraction, like `Nat.sub`.
    pub fn sub(&self, o: &Nat) -> Nat {
        if let (Nat::Small(a), Nat::Small(b)) = (self, o) {
            return Nat::Small(if *a > *b { *a - *b } else { 0 });
        }
        if self.cmp(o) <= 0 {
            return Nat::Small(0);
        }
        from_limbs(sub_limbs(&limbs(self), &limbs(o)))
    }

    pub fn pred(&self) -> Nat {
        self.sub(&Nat::Small(1))
    }

    pub fn mul(&self, o: &Nat) -> Nat {
        if let (Nat::Small(a), Nat::Small(b)) = (self, o) {
            if let Some(p) = a.checked_mul(*b) {
                return Nat::Small(p);
            }
        }
        from_limbs(mul_limbs(&limbs(self), &limbs(o)))
    }

    // Division and remainder as in `Nat.div` and `Nat.mod`: dividing by zero gives 0 and the number itself.
    pub fn div(&self, o: &Nat) -> Nat {
        if o.is_zero() {
            return Nat::Small(0);
        }
        if let (Nat::Small(a), Nat::Small(b)) = (self, o) {
            return Nat::Small(*a / *b);
        }
        let (q, _) = divmod_limbs(&limbs(self), &limbs(o));
        from_limbs(q)
    }

    pub fn rem(&self, o: &Nat) -> Nat {
        if o.is_zero() {
            return self.clone();
        }
        if let (Nat::Small(a), Nat::Small(b)) = (self, o) {
            return Nat::Small(*a % *b);
        }
        let (_, r) = divmod_limbs(&limbs(self), &limbs(o));
        from_limbs(r)
    }

    // Size in bytes of the number's limbs, as the bound on numerals the Lean kernel computes (LEAN_NAT_MAX_SIZE).
    pub fn size_bytes(&self) -> usize {
        match self {
            Nat::Small(_) => 8,
            Nat::Big(v) => v.len() * 4,
        }
    }

    fn bitwise(&self, o: &Nat, op: u32) -> Nat {
        if let (Nat::Small(a), Nat::Small(b)) = (self, o) {
            return Nat::Small(match op {
                0 => *a & *b,
                1 => *a | *b,
                _ => *a ^ *b,
            });
        }
        let (a, b) = (limbs(self), limbs(o));
        let n = if a.len() > b.len() { a.len() } else { b.len() };
        let mut out = Vec::with_capacity(n);
        let mut i = 0;
        while i < n {
            let x = if i < a.len() { a[i] } else { 0 };
            let y = if i < b.len() { b[i] } else { 0 };
            out.push(match op {
                0 => x & y,
                1 => x | y,
                _ => x ^ y,
            });
            i += 1;
        }
        from_limbs(out)
    }

    pub fn land(&self, o: &Nat) -> Nat {
        self.bitwise(o, 0)
    }

    pub fn lor(&self, o: &Nat) -> Nat {
        self.bitwise(o, 1)
    }

    pub fn xor(&self, o: &Nat) -> Nat {
        self.bitwise(o, 2)
    }

    pub fn shl(&self, k: u64) -> Nat {
        if self.is_zero() {
            return Nat::Small(0);
        }
        if let Nat::Small(a) = self {
            if k < 64 && (*a >> (63 - k)) >> 1 == 0 {
                return Nat::Small(*a << k);
            }
        }
        let a = limbs(self);
        let (w, b) = ((k / 32) as usize, (k % 32) as u32);
        let mut out: Vec<u32> = Vec::with_capacity(w + a.len() + 1);
        while out.len() < w {
            out.push(0);
        }
        let mut carry: u32 = 0;
        for x in &a {
            out.push(if b == 0 { *x } else { (*x << b) | carry });
            carry = if b == 0 { 0 } else { *x >> (32 - b) };
        }
        if carry != 0 {
            out.push(carry);
        }
        from_limbs(out)
    }

    pub fn shr(&self, o: &Nat) -> Nat {
        let k = match o.small() {
            Some(k) => k,
            None => return Nat::Small(0), // shifting by more than 2^64 bits clears any representable number
        };
        if let Nat::Small(a) = self {
            return Nat::Small(if k >= 64 { 0 } else { *a >> k });
        }
        let a = limbs(self);
        let (w, b) = ((k / 32) as usize, (k % 32) as u32);
        if w >= a.len() {
            return Nat::Small(0);
        }
        let mut out = Vec::with_capacity(a.len() - w);
        let mut i = w;
        while i < a.len() {
            let lo = a[i] >> b;
            let hi = if b == 0 || i + 1 >= a.len() { 0 } else { a[i + 1] << (32 - b) };
            out.push(lo | hi);
            i += 1;
        }
        from_limbs(out)
    }

    pub fn pow(&self, mut e: u64) -> Nat {
        let mut base = self.clone();
        let mut r = Nat::Small(1);
        while e > 0 {
            if e & 1 == 1 {
                r = r.mul(&base);
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(&base);
            }
        }
        r
    }

    pub fn gcd(&self, o: &Nat) -> Nat {
        let (mut a, mut b) = (self.clone(), o.clone());
        while !b.is_zero() {
            let r = a.rem(&b);
            a = b;
            b = r;
        }
        a
    }

    pub fn from_decimal(s: &str) -> Nat {
        let mut n = Nat::Small(0);
        let ten = Nat::Small(10);
        for c in s.chars() {
            let d = (c as u32 - '0' as u32) as u64;
            n = n.mul(&ten).add(&Nat::Small(d));
        }
        n
    }

    pub fn to_decimal(&self) -> String {
        if let Nat::Small(x) = self {
            return format!("{}", x);
        }
        // Repeated division by 10^9.
        let mut digits: Vec<String> = Vec::new();
        let mut cur = self.clone();
        let base = Nat::Small(1_000_000_000);
        while !cur.is_zero() {
            let r = cur.rem(&base);
            cur = cur.div(&base);
            let chunk = match r {
                Nat::Small(x) => x,
                Nat::Big(_) => 0,
            };
            digits.push(format!("{}", chunk));
        }
        let mut out = String::new();
        let mut i = digits.len();
        let mut first = true;
        while i > 0 {
            i -= 1;
            if first {
                out.push_str(digits[i].as_str());
                first = false;
            } else {
                let mut pad = 9 - digits[i].len();
                while pad > 0 {
                    out.push('0');
                    pad -= 1;
                }
                out.push_str(digits[i].as_str());
            }
        }
        out
    }
}
