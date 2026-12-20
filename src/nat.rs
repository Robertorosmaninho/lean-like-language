// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// Arbitrary-precision naturals, as the Lean kernel gets from GMP. Values that fit in u64 stay in `Small`, without
// allocating; the others are little-endian u64 limbs with no trailing zeros, always greater than u64::MAX.
//
// Multiplication is schoolbook below `KARATSUBA` limbs and Karatsuba above; division is Knuth's algorithm D
// (TAOCP vol. 2, 4.3.1). The tests below check them against each other and against the defining identities.

use std::rc::Rc;

#[derive(Clone)]
pub enum Nat {
    Small(u64),
    Big(Rc<Vec<u64>>),
}

// Below this many limbs in the shorter factor, schoolbook multiplication is faster than Karatsuba.
const KARATSUBA: usize = 32;

fn trim(v: &mut Vec<u64>) {
    while let Some(&0) = v.last() {
        v.pop();
    }
}

pub(crate) fn from_limbs(mut v: Vec<u64>) -> Nat {
    trim(&mut v);
    match v.len() {
        0 => Nat::Small(0),
        1 => Nat::Small(v[0]),
        _ => Nat::Big(Rc::new(v)),
    }
}

fn cmp_limbs(a: &[u64], b: &[u64]) -> i32 {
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

fn add_limbs(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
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

// a -= b, with a >= b as numbers (b's limbs past a's length are zero).
fn sub_in_place(a: &mut [u64], b: &[u64]) {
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

// acc += x << (64 * shift), where the sum fits in acc.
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

fn mul_school(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = vec![0u64; a.len() + b.len()];
    let mut i = 0;
    while i < a.len() {
        let x = a[i] as u128;
        if x != 0 {
            let mut carry: u128 = 0;
            let mut j = 0;
            while j < b.len() {
                let t = x * (b[j] as u128) + (out[i + j] as u128) + carry;
                out[i + j] = t as u64;
                carry = t >> 64;
                j += 1;
            }
            out[i + b.len()] = carry as u64;
        }
        i += 1;
    }
    out
}

// The product, in a.len() + b.len() limbs (with leading zeros).
fn mul_limbs(a: &[u64], b: &[u64]) -> Vec<u64> {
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
fn divmod_small(a: &[u64], d: u64) -> (Vec<u64>, u64) {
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
fn shl_bits(a: &[u64], s: u32, extra: bool) -> Vec<u64> {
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

// (a / b, a % b) with b != 0 and no leading zero limbs, by Knuth's algorithm D.
fn divmod_limbs(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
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
            let (d1, b1) = an[i + j].overflowing_sub(p as u64);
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
        matches!(self, Nat::Small(0))
    }

    fn limbs(&self) -> &[u64] {
        match self {
            Nat::Small(0) => &[],
            Nat::Small(x) => std::slice::from_ref(x),
            Nat::Big(v) => v,
        }
    }

    // A hash of the whole value (for the kernel's term hashes).
    pub fn hash64(&self) -> u64 {
        let mut h: u64 = self.limbs().len() as u64;
        for &x in self.limbs() {
            h = (h.rotate_left(26) ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        }
        h ^ (h >> 29)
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
        from_limbs(add_limbs(self.limbs(), o.limbs()))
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
        let mut v = self.limbs().to_vec();
        sub_in_place(&mut v, o.limbs());
        from_limbs(v)
    }

    pub fn pred(&self) -> Nat {
        self.sub(&Nat::Small(1))
    }

    pub fn mul(&self, o: &Nat) -> Nat {
        if let (Nat::Small(a), Nat::Small(b)) = (self, o) {
            let p = (*a as u128) * (*b as u128);
            return from_limbs(vec![p as u64, (p >> 64) as u64]);
        }
        from_limbs(mul_limbs(self.limbs(), o.limbs()))
    }

    // Division and remainder as in `Nat.div` and `Nat.mod`: dividing by zero gives 0 and the number itself.
    pub fn div(&self, o: &Nat) -> Nat {
        if o.is_zero() {
            return Nat::Small(0);
        }
        if let (Nat::Small(a), Nat::Small(b)) = (self, o) {
            return Nat::Small(*a / *b);
        }
        from_limbs(divmod_limbs(self.limbs(), o.limbs()).0)
    }

    pub fn rem(&self, o: &Nat) -> Nat {
        if o.is_zero() {
            return self.clone();
        }
        if let (Nat::Small(a), Nat::Small(b)) = (self, o) {
            return Nat::Small(*a % *b);
        }
        from_limbs(divmod_limbs(self.limbs(), o.limbs()).1)
    }

    // Size in bytes of the number's limbs, as the bound on numerals the Lean kernel computes (LEAN_NAT_MAX_SIZE;
    // GMP's limbs are 64 bits too).
    pub fn size_bytes(&self) -> usize {
        match self {
            Nat::Small(_) => 8,
            Nat::Big(v) => v.len() * 8,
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
        let (a, b) = (self.limbs(), o.limbs());
        // `and` is as long as the shorter operand, `or` and `xor` as the longer
        let n = if op == 0 { a.len().min(b.len()) } else { a.len().max(b.len()) };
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
        let (w, b) = ((k / 64) as usize, (k % 64) as u32);
        let mut out: Vec<u64> = vec![0; w];
        out.extend(shl_bits(self.limbs(), b, true));
        from_limbs(out)
    }

    pub fn shr(&self, o: &Nat) -> Nat {
        let k = match o.small() {
            Some(k) => k,
            None => return Nat::Small(0), // shifting by 2^64 bits or more clears any representable number
        };
        if let Nat::Small(a) = self {
            return Nat::Small(if k >= 64 { 0 } else { *a >> k });
        }
        let a = self.limbs();
        let (w, b) = ((k / 64) as usize, (k % 64) as u32);
        if w >= a.len() {
            return Nat::Small(0);
        }
        let mut out = Vec::with_capacity(a.len() - w);
        let mut i = w;
        while i < a.len() {
            let lo = a[i] >> b;
            let hi = if b == 0 || i + 1 >= a.len() { 0 } else { a[i + 1] << (64 - b) };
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

    // From decimal digits (only digits), 19 at a time.
    pub fn from_decimal(s: &str) -> Nat {
        let digits = s.as_bytes();
        let mut v: Vec<u64> = Vec::new();
        let mut i = 0;
        while i < digits.len() {
            let end = if i + 19 < digits.len() { i + 19 } else { digits.len() };
            let mut chunk: u64 = 0;
            let mut scale: u64 = 1;
            for &c in &digits[i..end] {
                chunk = chunk * 10 + (c - b'0') as u64;
                scale *= 10;
            }
            // v = v * scale + chunk
            let mut carry = chunk as u128;
            for x in v.iter_mut() {
                let t = (*x as u128) * (scale as u128) + carry;
                *x = t as u64;
                carry = t >> 64;
            }
            if carry != 0 {
                v.push(carry as u64);
            }
            i = end;
        }
        from_limbs(v)
    }

    pub fn to_decimal(&self) -> String {
        if let Nat::Small(x) = self {
            return format!("{}", x);
        }
        // repeated division by 10^19, which fits in one limb
        const CHUNK: u64 = 10_000_000_000_000_000_000;
        let mut cur = self.limbs().to_vec();
        let mut chunks: Vec<u64> = Vec::new();
        while !cur.is_empty() {
            let (q, r) = divmod_small(&cur, CHUNK);
            chunks.push(r);
            cur = q;
            trim(&mut cur);
        }
        let mut out = format!("{}", chunks[chunks.len() - 1]);
        let mut i = chunks.len() - 1;
        while i > 0 {
            i -= 1;
            out.push_str(&format!("{:019}", chunks[i]));
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // xorshift64*: deterministic numbers with the shapes that break carries (runs of all-ones and zeros)
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 >> 12;
            self.0 ^= self.0 << 25;
            self.0 ^= self.0 >> 27;
            self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
        }
        fn nat(&mut self, limbs: usize) -> Nat {
            let mut v = Vec::with_capacity(limbs);
            for _ in 0..limbs {
                v.push(match self.next() % 5 {
                    0 => u64::MAX,
                    1 => 0,
                    2 => 1 << (self.next() % 64),
                    _ => self.next(),
                });
            }
            from_limbs(v)
        }
    }

    fn check_divmod(a: &Nat, b: &Nat) {
        if b.is_zero() {
            return;
        }
        let (q, r) = (a.div(b), a.rem(b));
        assert!(r.cmp(b) < 0, "remainder not below the divisor");
        assert!(q.mul(b).add(&r).eq(a), "q * b + r != a");
    }

    #[test]
    fn karatsuba_agrees_with_schoolbook() {
        let mut g = Rng(0x9E37_79B9_7F4A_7C15);
        for &(x, y) in &[(32, 32), (33, 40), (64, 64), (100, 37), (257, 255), (300, 90), (1000, 1000)] {
            let (a, b) = (g.nat(x), g.nat(y));
            let mut k = mul_limbs(a.limbs(), b.limbs());
            let mut s = mul_school(a.limbs(), b.limbs());
            trim(&mut k);
            trim(&mut s);
            assert_eq!(k, s, "{}x{} limbs", x, y);
        }
    }

    #[test]
    fn division_identities() {
        let mut g = Rng(12345);
        for x in 0..40 {
            for y in [1usize, 2, 3, 5, 17, 40] {
                let (a, b) = (g.nat(x), g.nat(y));
                check_divmod(&a, &b);
                check_divmod(&a.mul(&b), &b);
                check_divmod(&a.mul(&b).add(&b.pred()), &b);
            }
        }
        // the add-back step: divisor with a top limb just over a power of two
        let b = from_limbs(vec![u64::MAX, 0, 1 << 63]);
        let a = from_limbs(vec![0, 0, 0, u64::MAX, u64::MAX - 1]);
        check_divmod(&a, &b);
    }

    #[test]
    fn decimal_round_trip_and_known_values() {
        let mut g = Rng(777);
        for x in 0..30 {
            let a = g.nat(x);
            assert!(Nat::from_decimal(&a.to_decimal()).eq(&a));
        }
        assert_eq!(Nat::Small(2).pow(64).to_decimal(), "18446744073709551616");
        assert_eq!(Nat::Small(10).pow(40).to_decimal(), format!("1{}", "0".repeat(40)));
        let f = Nat::from_decimal("340282366920938463463374607431768211455"); // 2^128 - 1
        assert!(f.eq(&Nat::Small(2).pow(128).pred()));
        assert!(f.add(&Nat::Small(1)).shr(&Nat::Small(128)).eq(&Nat::Small(1)));
        assert!(Nat::Small(1).shl(200).shr(&Nat::Small(199)).eq(&Nat::Small(2)));
        assert!(f.xor(&f).is_zero() && f.land(&Nat::Small(0)).is_zero() && f.lor(&Nat::Small(0)).eq(&f));
        assert!(Nat::Small(48).gcd(&Nat::Small(2).pow(100).mul(&Nat::Small(3))).eq(&Nat::Small(48)));
    }
}
