#!/usr/bin/env python3
# Copyright 2026 Roberto Rosmaninho
# SPDX-License-Identifier: Apache-2.0
"""Differential mutation fuzzing of `lll export`, with Lean's own checker as the oracle.

usage: scripts/fuzz.py LLL OUTDIR SECONDS SEED... (files or directories of .ndjson / .ndjson.gz exports)
environment: ORACLE=path/to/leanchecker (optional), JOBS (default 4), TIMEOUT seconds (default 20), SEED

Each mutant is a seed export with one to three random edits that respect its JSON structure: a number or string
changed, lines swapped, deleted or duplicated, a declaration's kind changed, a field dropped, or the raw text damaged.
lll must give a verdict on every one (exit 0 accepts, 1 rejects) without crashing. With an oracle, each mutant is
also checked by `leanchecker --from-export`, and every disagreement is saved:

  soundness     lll accepts what Lean rejects   (the bug that matters most)
  completeness  lll rejects what Lean accepts
  crash         lll exited otherwise
  hang          lll ran past the timeout, and Lean did not (or there is no oracle). Seeds that take lll more
                than a quarter of the timeout as they are, are left out, and so are seeds on which Lean and lll
                already disagree (differences by design, listed in VERIFICATION.md).

Exits 1 if any was found. Some mutants are left out, where the checkers differ by design:

- Renaming a constant Lean's kernel knows by name (`Nat.add`, `Bool.true`, `Eq`...): Lean keeps computing with the
  name, so it rejects a consistent renaming of `Bool`; lll certifies those definitions by what they are.
- The meta line, which Lean ignores and lll reads for the format version; and the order of declarations, which Lean
  replays in the order of their dependencies and lll in file order (as `lean4export` writes them).
- A mutant on which lll says it unfolds a `Nat` operation that is not the standard definition, and runs out of time:
  lll does not compute natively with a definition it cannot certify, where Lean trusts the name.
"""
import concurrent.futures as cf
import gzip
import hashlib
import json
import os
import random
import subprocess
import sys
import time

lll, out, secs = sys.argv[1], sys.argv[2], float(sys.argv[3])
ORACLE = os.environ.get('ORACLE')
JOBS = int(os.environ.get('JOBS', '4'))
TIMEOUT = float(os.environ.get('TIMEOUT', '20'))
BAD = ('soundness', 'completeness', 'crash', 'hang')

paths = []
for p in sys.argv[4:]:
    if os.path.isdir(p):
        for d, _, fs in os.walk(p):
            paths += [os.path.join(d, f) for f in sorted(fs) if f.endswith(('.ndjson', '.ndjson.gz'))]
    else:
        paths.append(p)
seeds = []
for p in sorted(paths):
    if os.path.getsize(p) > 4 << 20:
        continue  # big exports make slow mutants: the small ones cover the same rules
    try:
        text = (gzip.open(p, 'rt', encoding='utf-8') if p.endswith('.gz') else open(p, encoding='utf-8')).read()
        seeds.append((os.path.basename(p).split('.ndjson')[0], [json.loads(l) for l in text.splitlines() if l.strip()]))
    except ValueError:
        pass  # an arena test of malformed JSON: nothing to mutate
if not seeds:
    sys.exit('no seeds')
# the constants Lean's kernel refers to by name, and their prefixes
KNOWN = set()
for n in ('Nat.zero Nat.succ Nat.add Nat.sub Nat.mul Nat.div Nat.mod Nat.gcd Nat.beq Nat.ble Nat.land Nat.lor Nat.xor '
          'Nat.shiftLeft Nat.shiftRight Nat.pow Nat.log2 Bool.true Bool.false Eq.refl Quot.mk Quot.lift Quot.ind '
          'String.mk String.ofList Char.ofNat List.nil List.cons ByteArray.mk UInt8.ofNat Array.mk').split():
    parts = n.split('.')
    KNOWN.update('.'.join(parts[:k]) for k in range(1, len(parts) + 1))


def table(lines):
    names = {0: ''}
    for o in lines:
        if 'in' in o:
            x = o.get('str') or o.get('num') or {}
            pre = names.get(x.get('pre'), '?')
            names[o['in']] = (pre + '.' if pre else '') + str(x.get('str', x.get('i')))
    return names


seeds = [(n, lines, table(lines)) for n, lines in seeds]
for d in BAD + ('tmp',):
    os.makedirs(os.path.join(out, d), exist_ok=True)


def leaves(x, path=()):
    if isinstance(x, dict):
        for k, v in x.items():
            yield from leaves(v, path + (k,))
    elif isinstance(x, list):
        for i, v in enumerate(x):
            yield from leaves(v, path + (i,))
    elif isinstance(x, (int, str)) and not isinstance(x, bool):
        yield path, x


def put(x, path, v):
    for k in path[:-1]:
        x = x[k]
    x[path[-1]] = v


def mutate(lines, names, r):
    lines = json.loads(json.dumps(lines))
    damage = False
    for _ in range(r.randint(1, 3)):
        op, i = r.random(), r.randrange(len(lines))
        if names.get(lines[i].get('in')) in KNOWN or 'meta' in lines[i]:
            continue  # the meta line: Lean ignores it, lll needs its format version
        if op < 0.55:
            fs = list(leaves(lines[i]))
            if not fs:
                continue
            path, v = r.choice(fs)
            if isinstance(v, int):
                nv = r.choice([v + 1, v - 1, 0, r.randrange(max(1, v + 2)), v * 2, -1, 2**31, 2**64])
            elif v.isdigit():
                nv = r.choice([str(int(v) + 1), str(max(0, int(v) - 1)), '0', str(int(v) * 7 + 3), '1' + '0' * 40])
            else:
                nv = r.choice(['', v + 'x', 'default', 'implicit', 'instImplicit', 'strictImplicit', v[:len(v) // 2]])
            put(lines[i], path, nv)
        elif op < 0.65:
            j = r.randrange(len(lines))
            if not ({'in', 'il', 'ie'} & set(lines[i]) and {'in', 'il', 'ie'} & set(lines[j])):
                continue  # lll checks declarations in file order, Lean's replay in the order of their dependencies
            lines[i], lines[j] = lines[j], lines[i]
        elif op < 0.72:
            del lines[i]
            if not lines:
                break
        elif op < 0.77:
            lines.insert(r.randrange(len(lines) + 1), json.loads(json.dumps(lines[i])))
        elif op < 0.87:
            o = lines[i]
            ks = [k for k in o if k in ('thm', 'axiom', 'def', 'defn', 'opaque')]
            if ks:
                o[r.choice(['thm', 'axiom', 'def', 'opaque'])] = o.pop(ks[0])
        elif op < 0.95:
            o = lines[i]
            k = r.choice(list(o))
            if isinstance(o[k], dict) and o[k]:
                del o[k][r.choice(list(o[k]))]
            else:
                del o[k]
        else:
            damage = True
    return lines, damage


def run(cmd):
    try:
        p = subprocess.run(cmd, capture_output=True, timeout=TIMEOUT)
        return p.returncode, (p.stderr or p.stdout).decode(errors='replace')[-400:]
    except subprocess.TimeoutExpired as e:
        return None, (e.stderr or b'').decode(errors='replace')[-400:]


def one(n):
    r = random.Random(n)
    name, lines, names = seeds[r.randrange(len(seeds))]
    m, damage = mutate(lines, names, r)
    # ASCII with escapes: a seed may hold a lone surrogate, which only an escape can write
    text = ''.join(json.dumps(l, separators=(',', ':')) + '\n' for l in m)
    if damage and text.count('\n') > 1:
        k = r.randrange(text.find('\n') + 1, len(text))  # not in the meta line
        text = text[:k] + r.choice(['', '{', '}', '"', ',', '9' * 30, '\\u0000']) + text[k + 1:]
    f = os.path.join(out, 'tmp', '%d.ndjson' % n)
    with open(f, 'w', encoding='utf-8') as fh:
        fh.write(text)
    code, msg = run([lll, 'export', f])
    mine = {0: 'accept', 1: 'reject', None: 'hang'}.get(code, 'crash')
    if mine == 'hang' and 'is not the standard definition' in msg:
        mine = 'slow-nonstandard-nat'
    kind = mine if mine in ('crash', 'hang') and not ORACLE else 'fine'
    if ORACLE and mine != 'crash':
        lcode, lmsg = run([ORACLE, '--from-export', f])
        lean = 'hang' if lcode is None else 'accept' if lcode == 0 else 'reject'
        msg = 'lll: %s\nleanchecker: %s' % (msg, lmsg)
        kind = {('accept', 'reject'): 'soundness', ('reject', 'accept'): 'completeness',
                ('hang', 'accept'): 'hang', ('hang', 'reject'): 'hang'}.get((mine, lean), 'fine')
    elif mine == 'crash':
        kind = 'crash'
    if kind == 'fine':
        os.remove(f)
        return mine
    h = hashlib.sha1(text.encode()).hexdigest()[:12]
    dst = os.path.join(out, kind, '%s.%s.ndjson' % (name, h))
    os.replace(f, dst)
    with open(dst[:-len('.ndjson')] + '.txt', 'w') as fh:
        fh.write('seed %s, mutant %d\n%s\n' % (name, n, msg))
    return kind




def quick(i):
    # Why a seed is left out, if it is: one that is slow as it is makes mutants that time out on a slow machine, and
    # one on which Lean and lll already disagree (a difference by design, as a forged prelude Lean trusts) makes
    # mutants that disagree for the same reason.
    f = os.path.join(out, 'tmp', 'seed%d.ndjson' % i)
    with open(f, 'w', encoding='utf-8') as fh:
        fh.write(''.join(json.dumps(l, separators=(',', ':')) + '\n' for l in seeds[i][1]))
    t = time.time()
    code, _ = run([lll, 'export', f])
    why = 'slow' if code is None or time.time() - t >= TIMEOUT / 4 else None
    if why is None and ORACLE and (run([ORACLE, '--from-export', f])[0] == 0) != (code == 0):
        why = 'differ'
    os.remove(f)
    return why


with cf.ThreadPoolExecutor(JOBS) as ex:
    why = list(ex.map(quick, range(len(seeds))))
left = {w: why.count(w) for w in ('slow', 'differ')}
for (name, _, _), w in zip(seeds, why):
    if w == 'differ':
        print('left out, Lean and lll disagree on it as it is:', name)
seeds = [s for s, w in zip(seeds, why) if w is None]
start = int(os.environ.get('SEED', int.from_bytes(os.urandom(4), 'little')))
print('fuzzing %d seeds (left out: %d slower than %g s, %d on which Lean and lll disagree) from mutant %d for %g s, '
      'oracle: %s' % (len(seeds), left['slow'], TIMEOUT / 4, left['differ'], start, secs, ORACLE or 'none'), flush=True)
t0, n, counts = time.time(), start, {}
with cf.ThreadPoolExecutor(JOBS) as ex:
    while time.time() - t0 < secs:
        for k in ex.map(one, range(n, n + 8 * JOBS)):
            counts[k] = counts.get(k, 0) + 1
        n += 8 * JOBS
print(', '.join('%s %d' % kv for kv in sorted(counts.items())), flush=True)
found = sum(counts.get(k, 0) for k in BAD)
if found:
    print('%d findings in %s' % (found, out))
sys.exit(1 if found else 0)
