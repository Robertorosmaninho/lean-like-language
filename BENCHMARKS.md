# Benchmarks

Every lll number here was measured with commit ef1fb61, the proved Rattle build at `-O3`, on one machine: Intel
i9-13900K, Ubuntu 24.04, every run pinned to the P-cores (`taskset -c 0-15`) with nothing else running. Times are
CPU time (user) unless marked wall; memory is peak resident memory. Both come from GNU `time`. Lean is the release
each workload pins.

- [Re-checking real libraries](#re-checking-real-libraries)
- [The Lean Kernel Arena](#the-lean-kernel-arena)
- [Proofs by computation: van der Waerden numbers](#proofs-by-computation-van-der-waerden-numbers)
- [smalltt's conversion benchmarks, with AnTT](#smalltts-conversion-benchmarks-with-antt)
- [Front end and native code](#front-end-and-native-code)
- [Memory](#memory)
- [Reproducing](#reproducing)

## Re-checking real libraries

Every declaration is re-checked from scratch, on one thread each, by the official checker of the same Lean
release (`leanchecker`) and by `lll export`:

| Library (Lean release) | Declarations | `leanchecker` | lll | | lll `-j 8` (wall) |
|---|---:|---:|---:|---:|---:|
| `Init` (4.38.0-rc1) | 69,956 | 21.3 s, 0.46 GB | **10.4 s**, 0.47 GB | 2.1× | 3.8 s, 3.7 GB |
| `Std` (4.38.0-rc1) | 117,797 | 33.6 s, 0.73 GB | **17.2 s**, 0.77 GB | 1.9× | 6.9 s, 5.9 GB |
| All of Mathlib (4.33.1) ¹ | 707,508 | 956 s, 10.1 GB | **477 s**, 11.5 GB | 2.0× | |
| Anthropic's VP ≠ VNP (4.33.1) | 719,880 | 986 s, 10.4 GB | **491 s**, 11.8 GB | 2.0× | |
| The Lean proof of the Riemann hypothesis, compact edition (4.35.0) | 770,254 | 1,710 s, 11.6 GB | **873 s**, 14.7 GB | 2.0× | |

- **The gap is smaller on Mathlib for Lean 4.38.0-rc1** (838,926 declarations): 656 s of CPU and 6.0 GB for
  `leanchecker --from-export`, 455 s and 22.7 GB for lll, so 1.4×. Both read the same export through a pipe; one run
  each, on December 20, 2026.
- For `Init` and `Std`, `leanchecker --from-export` reads the same export as lll. For the others, Lean's
  `leanchecker --fresh` replays the library from Lean's `.olean` files, and lll checks the same
  environment exported by lean4export through a pipe. lll's time is that of the checker alone.
- [VP ≠ VNP](https://github.com/anthropics/formal-math/tree/main/vp-vnp) is a proof written by an internal Claude
  model: 324 files, 72,932 lines. Lean 4.33.1's `leanchecker --fresh Solution` replays everything the solution
  depends on from Lean's `.olean` files; lll checks the same environment exported with lean4export v4.33.0. Lean's
  own build of the project, elaboration included, takes 182 s on 32 threads (1,612 s of CPU). The closure of its
  five main theorems alone (63,236 declarations) takes lll 20.9 s and 0.75 GB, or 8.5 s and 5.8 GB with `-j 8`.
  lll's axiom report agrees with Lean's `#print axioms`.
- [The proof of the Riemann hypothesis](https://github.com/lsernau/grh-lean) (and of GRH for Dirichlet
  L-functions) is the compact edition, about 76,000 lines, of Levent Alpöge's proof with Claude, shortened at
  Anthropic. Lean 4.35.0's `leanchecker --fresh Main` replays everything its five main theorems depend on, Mathlib
  included; lll checks the same environment exported with lean4export built for 4.35.0. lll's axiom report agrees
  with Lean's `#print axioms` on all five: `propext`, `Classical.choice` and `Quot.sound`. Lean's own build of the
  project takes about an hour on 32 threads, with Mathlib from its cache.
- `-j N` checks the proofs of theorems on N threads. Each thread builds the environment itself, so memory grows
  N-fold.

¹ The Mathlib that VP ≠ VNP pins, with Lean 4.33.1: all of its 8,311 modules.

## The Lean Kernel Arena

The [Lean Kernel Arena](https://arena.lean-lang.org) collects kernel exports that every Lean kernel should accept
(`good/`) or reject (`bad/`). They cover tricky corners of the type theory, malformed declarations and performance
tests. Its 444 tests of Lean 4.38.0-rc1, one process per test:

| | `leanchecker` | lll |
|---|---:|---:|
| Expected verdicts | 443 of 444 ² | **444 of 444** |
| Total CPU time | 406.7 s | **36.6 s** (11.1×) |
| Tests where it is faster than the other | 0 | **439** (5 ties) |
| Sum of peak memories | 69.2 GB | **18.0 GB** |

² `leanchecker` accepts `bad-prelude/nat-add-native`, a prelude whose `Nat.add` is not addition. By design it
trusts the prelude's `Nat` operations. lll computes natively only with operations it has certified, and rejects it.

These are the slowest tests, for either checker. lll's peak memory is higher on 14 tests, which are mostly these
evaluation-heavy ones:

| Test | `leanchecker` | lll | |
|---|---:|---:|---:|
| `perf/discarded-argument-chain` | 324.5 s, 1.53 GB | **4.09 s**, 1.93 GB | 79× |
| `perf/loop-unfolded-once-bad` | 4.40 s, 0.12 GB | **0.07 s**, 0.01 GB | 63× |
| `perf/magma-list-pair-n21` | 9.42 s, 3.99 GB | **0.57 s**, 0.46 GB | 17× |
| `perf/gf3-matrix-product` | 1.38 s, 4.27 GB | **0.24 s**, 0.01 GB | 5.8× |
| `perf/magma-list-deep-n36` | 13.16 s, 3.92 GB | **2.70 s**, 0.01 GB | 4.9× |
| `perf/grind-field-kernel-cancel` | 1.56 s, 0.13 GB | **0.31 s**, 0.01 GB | 5.0× |
| `perf/unfold-before-literal` | 5.74 s, 0.76 GB | **3.15 s**, 0.95 GB | 1.8× |
| `perf/ite-taken-branch` | 6.55 s, 1.15 GB | **4.10 s**, 1.55 GB | 1.6× |
| `perf/short-circuit-and` | 7.67 s, 0.99 GB | **5.78 s**, 2.40 GB | 1.3× |

## Proofs by computation: van der Waerden numbers

This and the front-end tables were measured with commit 38a87e3. The commits since then change only the export
reader, which these do not use.

This is a table of van der Waerden numbers proved by exhaustive search in **4,366 lemmas** of the form
`… := by decide +kernel` (`W(3,3) = 27`, `w(2;3,7) = 46`, `w(2;4,5) = 55`, and five more). Lean 4.37.1 checks it
with `lean VanDerWaerden.lean`, elaboration included; lll checks it with its own front end (`lll check`):

| | Lean 4.37.1 | lll | |
|---|---:|---:|---:|
| Check the whole file | 3 h 25 min, **and 10 lemmas fail** ³ | **23.9 min**, all 4,366 proved | **> 8.5×** |
| Peak memory | 25.6 GB | **102 MB** | 250× less |

³ `(kernel) deterministic timeout`: Lean's kernel gives up on 10 of the lemmas at its default `maxHeartbeats`, so
Lean's time is a lower bound for checking the whole file. Lean's side was measured once, since it takes hours.

## smalltt's conversion benchmarks, with AnTT

[smalltt](https://github.com/AndrasKovacs/smalltt)'s `conv_eval` benchmarks stress conversion checking with Church
encodings. Rattle's [AnTT](https://github.com/anthropics/rattle/tree/main/antt) is a cubical type theory that checks
Lean's libraries by translating them, and it ships these as a cross-system benchmark. We ran AnTT's own harness
(Lean 4.38, timing the whole `lean` process), then exported the same terms from Lean and added `leanchecker` and
lll. Medians of three runs:

| Case | AnTT | Lean 4.38 (`lean`) | `leanchecker` | lll |
|---|---:|---:|---:|---:|
| NatConv 1M | < 0.01 s | 17.5 s, 6.3 GB | 0.01 s | **< 0.01 s** |
| TreeConv 23 | < 0.01 s | 0.09 s | 0.01 s | **< 0.01 s** |
| ForceTree 18 | 0.03 s | 0.73 s | 0.44 s | 0.04 s |
| ForceTree 21 | 0.18 s, 0.22 GB | 5.1 s | 3.30 s, 0.11 GB | 0.35 s, 0.17 GB |
| ForceTree 23 | **0.70 s**, 0.82 GB | 20.0 s, 0.38 GB | 13.1 s, 0.11 GB | 1.38 s, 0.66 GB |

AnTT is a plain release build here; its own table uses a PGO build. On ForceTree, lll's call-by-need machine is 10×
faster than Lean's kernel but still about 2× slower than AnTT's normalization by evaluation. Most of lll's time
there goes to allocating and freeing thunks.

## Front end and native code

lll's front end elaborates a subset of Lean into the terms Lean produces, and `lll c` compiles them to C the way
Lean's compiler does. The first table is `tests/Example.lean`, a small program with five theorems, against Lean
4.37.1:

| | Lean 4.37.1 | lll | |
|---|---:|---:|---:|
| Check, theorems included | 2.59 s, 1.15 GB | **0.13 s**, 22 MB | 19× |
| Source to native executable (`lean -c` + `leanc` / `lll c` + `lllc`) | 2.85 s | **0.20 s** | 14× |
| Native run | 31.5 ms, 9.3 MB | **23.6 ms**, 1.4 MB | 1.3× |

The second table is the van der Waerden file's definitions, whose native `main` redoes each search:

| | Lean 4.37.1 | lll | |
|---|---:|---:|---:|
| Compile to C (`lean -c` / `lll c`) | 409 ms | **3.0 ms** | |
| Run the native search | 5.44 s, 9.2 MB | **4.70 s**, 1.4 MB | 1.16×, same output |

Lean also loads its whole standard library (≈ 400 ms) and generates auxiliary definitions that lll does not. So the
front-end rows say more about start-up than about elaboration.

## Memory

On the standard library, lll's peak memory is within a few percent of `leanchecker`'s. On larger environments it is
higher (VP ≠ VNP: 11.8 GB against 10.4 GB): lll's term nodes take 48 bytes to Lean's 32, and lll keeps the export's
terms while it checks. Proofs by computation are the opposite, because the call-by-need machine shares what Lean
copies. The van der Waerden table takes 25.6 GB for Lean and 102 MB for lll.

## Reproducing

```sh
rustc --edition 2021 -O src/main.rs -o lll                      # or the proved build: bazel build //:lll
LEAN_PATH=$(lean --print-libdir) leanexport Init > init.ndjson
/usr/bin/time -v leanchecker --from-export init.ndjson
/usr/bin/time -v lll export init.ndjson
scripts/arena.sh "$PWD/lll"                                     # the whole Lean Kernel Arena
```

CI runs the arena on every change. On every pull request it also compares the instruction counts of
`scripts/bench.sh` against the base branch.
