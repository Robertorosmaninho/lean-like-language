#!/usr/bin/env python3
# Copyright 2026 Roberto Rosmaninho
# SPDX-License-Identifier: Apache-2.0
"""Differential test of the kernel's native Nat arithmetic, with Python's integers as the oracle.

usage: scripts/nat-diff.py LLL [THEOREMS [SEED]]   (default 3000 theorems, a random seed)

Writes THEOREMS theorems `Nat.op a b = c` (add, sub, mul, div, mod, beq, ble) with c computed by Python, on numbers
of every size: zero, limb boundaries (2^64 ± 1, 2^128), a few limbs, and up to 40,000 bits, above the Karatsuba
threshold. lll must accept all of them, and must reject each of the one in ten that is made false. Exits 1 otherwise.
"""
import os
import random
import subprocess
import sys
import tempfile

# Python 3.11+ refuses to write integers of more than 4,300 digits unless told to; these go to 40,000 bits.
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)

lll = sys.argv[1]
n = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
seed = int(sys.argv[3]) if len(sys.argv) > 3 else int.from_bytes(os.urandom(4), 'little')
r = random.Random(seed)


def num():
    k = r.random()
    if k < 0.15:
        return r.choice([0, 1, 2, 2**63, 2**64 - 1, 2**64, 2**64 + 1, 2**128 - 1, 2**128, 2**192 - 1])
    bits = r.randrange(0, 70) if k < 0.45 else r.randrange(60, 260) if k < 0.75 else \
        r.randrange(260, 3000) if k < 0.95 else r.randrange(3000, 40000)
    x = r.getrandbits(bits) if bits else 0
    if bits and r.random() < 0.2:  # long runs of ones stress carries and borrows
        x = (1 << bits) - 1 - (r.getrandbits(bits) & r.getrandbits(bits) & r.getrandbits(bits))
    return x


ops = {'add': lambda a, b: a + b, 'sub': lambda a, b: max(0, a - b), 'mul': lambda a, b: a * b,
       'div': lambda a, b: a // b if b else 0, 'mod': lambda a, b: a % b if b else a}


def eq(i, op, a, b, c):
    return f'theorem t{i} : Eq.{{1}} Nat (Nat.{op} {a} {b}) {c} := Eq.refl.{{1}} Nat {c}\n'


def test(i, op, a, b, v):
    t = 'Bool.true' if v else 'Bool.false'
    return f'theorem t{i} : Eq.{{1}} Bool (Nat.{op} {a} {b}) {t} := Eq.refl.{{1}} Bool {t}\n'


good, bad = [], []
for i in range(n):
    op = r.choice(list(ops) + ['beq', 'ble'])
    a, b = num(), num()
    if op in ('div', 'mod') and a and r.random() < 0.5:  # divisors close to the dividend
        b = max(1, a // (num() % 1000 + 1) + r.randrange(-3, 4))
    if op == 'beq' and r.random() < 0.5:
        b = a
    if op in ('beq', 'ble'):
        v = a == b if op == 'beq' else a <= b
        good.append(test(i, op, a, b, v))
        if i % 10 == 0:
            bad.append(test(i, op, a, b, not v))
    else:
        c = ops[op](a, b)
        good.append(eq(i, op, a, b, c))
        wrong = r.choice([c + 1, c - 1 if c else 1, c ^ (1 << r.randrange(0, c.bit_length() + 1)), 2 * c + 1])
        if i % 10 == 0 and wrong != c:
            bad.append(eq(i, op, a, b, wrong))

fail = 0
with tempfile.TemporaryDirectory() as d:
    f = os.path.join(d, 'ok.core')
    open(f, 'w').write(''.join(good))
    p = subprocess.run([lll, 'core', f], capture_output=True, text=True)
    if p.returncode != 0:
        print('FAILED: a true theorem was rejected:', (p.stderr or p.stdout)[:500])
        fail = 1
    for k, t in enumerate(bad):
        f = os.path.join(d, 'bad%d.core' % k)
        open(f, 'w').write(t)
        p = subprocess.run([lll, 'core', f], capture_output=True, text=True)
        if p.returncode == 0 or 'has type' not in (p.stderr + p.stdout):
            print('FAILED: a false theorem was not rejected for its type:', t[:300], (p.stderr or p.stdout)[:300])
            fail = 1
print('seed %d: %d true theorems, %d false ones: %s' % (seed, len(good), len(bad), 'FAILED' if fail else 'ok'))
sys.exit(fail)
