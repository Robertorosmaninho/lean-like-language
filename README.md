<div align="center">

# lll

### Lean 4, rewritten in Rust. Same proofs, checked faster.

**lll** (lean-like-language) is an experimental reimplementation of Lean 4: elaborator, type-checking kernel and
native compiler, written in Rust and compiled by [Rattle](https://github.com/anthropics/rattle), which proves the
whole binary free of memory errors and undefined behavior.

[![CI](https://github.com/Robertorosmaninho/lean-like-language/actions/workflows/ci.yml/badge.svg)](https://github.com/Robertorosmaninho/lean-like-language/actions/workflows/ci.yml)
![status: experimental](https://img.shields.io/badge/status-experimental-orange)
![written in Rust](https://img.shields.io/badge/written%20in-Rust-b7410e)
![proved memory-safe](https://img.shields.io/badge/proved-memory--safe-2ea44f)
[![License: Apache 2.0](https://img.shields.io/badge/license-Apache%202.0-blue)](LICENSE)

</div>

---

```lean
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

theorem fib_20 : fib 20 = 6765 := by decide +kernel
```

```console
$ lll check Fib.lean
ok: 1 definitions checked, 1 theorems proved
```

## Why lll?

- ⚡ **Fast proof checking.** On proofs by computation, lll's kernel checks the same terms as Lean's several times
  faster, with a fraction of the memory.
- 🛡️ **A kernel you can trust, built by a compiler that proves it.** Rattle proves lll itself memory-safe and free of
  undefined behavior. The kernel follows Lean's type theory, and every speed-up comes with a written soundness
  argument and a test that would catch it breaking.
- 📚 **Checks real libraries.** `lll export` reads the kernel export format of Lean's `leanexport` and re-checks
  every declaration, inductive types and recursors included: Lean's `Init` and `Std`, **all of Mathlib** (838,926
  declarations) and Anthropic's [VP ≠ VNP](https://github.com/anthropics/formal-math/tree/main/vp-vnp) formalization
  pass, 1.4–2.1× faster than Lean's own `leanchecker`. It also passes all 444 tests of the
  [Lean Kernel Arena](https://arena.lean-lang.org) (Lean 4.38), the bad ones included, 10× faster.
- 🎯 **Honest comparisons.** lll elaborates your file into the same kernel terms Lean 4.37 produces (`casesOn`,
  `brecOn`, `Decidable` instances…) and checks them the same way. No shortcuts: if the proof is false, the kernel
  rejects it.
- 🔧 **Native code too.** `lll c` compiles programs to C the way Lean's compiler does: reference counting with
  in-place reuse, borrow inference, and unboxed small `Nat`s with GMP for big ones.

## Benchmarks

Intel i9-13900K, Ubuntu 24.04, all runs pinned to the P-cores; Lean 4.37.1 for the van der Waerden table, the
release each library pins otherwise. lll is the proved Rattle build at `-O3`.

**A real proof workload:** a table of van der Waerden numbers, proved by exhaustive search in **4,366 lemmas** of
the form `… := by decide +kernel` (`W(3,3) = 27`, `w(2;3,7) = 46`, `w(2;4,5) = 55`, and five more).

| | Lean 4.37.1 | lll | |
|---|---|---|---|
| Check the whole file | 3 h 25 min, **and 10 lemmas fail** ¹ | **24.8 min**, all 4,366 proved | **> 8.3× faster** |
| Peak memory | 25.6 GB | **113 MB** | 227× less |
| Compile the definitions to C (`lean -c` / `lll c`) | 409 ms | **2.5 ms** | |
| Run the native search (`main`) | 5.44 s, 9.2 MB | **4.71 s**, 1.4 MB | 1.16× faster, same output |

¹ `(kernel) deterministic timeout`: Lean's kernel gives up on 10 of the lemmas at its default `maxHeartbeats`, so
Lean's time is a lower bound for checking the whole file.

**Re-checking real libraries.** Every declaration re-checked from scratch, one thread each, by the official checker
of the same Lean release and by `lll export` (CPU time; peak memory):

| Library (Lean release) | Declarations | `leanchecker` | lll | |
|---|---|---|---|---|
| `Init` (4.38.0-rc1) | 69,956 | 21.4 s, 0.47 GB | **10.6 s**, 0.47 GB | 2.0× faster |
| `Std` (4.38.0-rc1) | 117,797 | 33.9 s, 0.74 GB | **17.4 s**, 0.77 GB | 1.9× faster |
| All of Mathlib (4.38.0-rc1) | 838,926 | 656 s, 6.0 GB | **455 s**, 22.7 GB ³ | 1.4× faster |
| Anthropic's VP ≠ VNP ² (4.33.1) | 719,880 | 986 s, 10.4 GB | **490 s**, 11.8 GB | 2.0× faster |

`leanchecker --from-export` reads the same export as lll (Mathlib's comes through a pipe from `leanexport`, hence CPU
time). ² [`anthropics/formal-math/vp-vnp`](https://github.com/anthropics/formal-math/tree/main/vp-vnp), a proof
written by an internal Claude model: 324 files, 72,932 lines. Lean 4.33.1's `leanchecker --fresh Solution` replays
everything the solution depends on from Lean's `.olean` files; lll checks the same environment exported with
lean4export v4.33.0. Lean's own build of the project, elaboration included, takes 182 s on 32 threads (1,612 s of
CPU). The closure of its five main theorems alone (63,236 declarations) takes lll 21 s and 0.75 GB, or 8.8 s and 5.9 GB with `-j 8`, and
lll's axiom report agrees with Lean's `#print axioms`.

³ Measured before lll kept universe parameters by name: that halved its memory on the other rows (Init 0.81 GB,
Std 1.6 GB, VP ≠ VNP 21.3 GB before) at the same speed; Mathlib was not measured again, its build no longer fitting
on the machine's disk. lll's nodes take 48 bytes to Lean's 32, which is most of what remains.

**The Lean Kernel Arena** (444 tests, Lean 4.38.0-rc1, same machine): lll answers all 444 as expected, Lean's
`leanchecker` 443 (it accepts `bad-prelude/nat-add-native`: by design it trusts the prelude's `Nat` operations). On
the 443 both get right, lll takes 40.2 s to `leanchecker`'s 413.6 s and is faster on each of the 26 tests that take
either more than 0.2 s (`perf/discarded-argument-chain`: 324.6 s against 4.5 s); the sum of peak memories is
18.8 GB against 71.5 GB, though lll takes more on 14 tests.

**Where the speed comes from.** Proofs by computation (`decide`, kernel reduction) are where lll's kernel differs
most from Lean's (a call-by-need evaluator, native big numbers, memoized calls): 1.2–73× faster in the arena's
performance tests, and 8× on the van der Waerden table, where Lean's time also includes elaboration. Ordinary library proofs are mostly type inference and
unfolding, where Lean's C++ kernel is already lean: there lll is 1.4–2× faster.

**A small program with five theorems** (`tests/Example.lean`), measured before lll's call-by-need fast path
(lll is faster than this today):

| | Lean 4.37.1 | lll | |
|---|---|---|---|
| Check, theorems included | 2.97 s | **370 ms** | **8.0× faster** |
| Source → native executable | 3.46 s | **0.43 s** | **8.1× faster** |
| Native run | 31.1 ms | **23.7 ms** | 1.3× faster |
| Peak memory while checking | 1.18 GB | **222 MB** | 5.3× less |

What is and is not compared: Lean also loads its whole standard library (≈ 400 ms) and generates auxiliary
definitions that lll does not. Where Lean still wins (a `fib` micro-benchmark, by about 1 ms), we treat it as a bug
to investigate.

## Quick start

lll builds with a plain Rust compiler; you do not need Bazel or Rattle to try it.

```sh
git clone https://github.com/Robertorosmaninho/lean-like-language && cd lean-like-language
rustc --edition 2021 -O src/main.rs -o lll
./lll check tests/Example.lean
```

```sh
lll check FILE.lean [--no-proofs]  # like `lean FILE.lean`: elaborate and check everything, theorems included
lll run FILE.lean                  # like `lean --run`: check everything, then interpret `main`
lll c FILE.lean OUT.c              # like `lean -c`: check everything, then emit C
scripts/lllc OUT.c -o prog         # like `leanc`: compile the C with lll's runtime (needs GMP)
lll core FILE.core                 # check declarations written directly in the kernel language
lll export FILE.ndjson [-j N]      # re-check a Lean environment exported by `leanexport` (Lean's NDJSON format)
lll export FILE.ndjson --axioms NAME...  # then report the axioms NAME depends on, as Lean's `#print axioms`
lll export FILE.ndjson --axioms    # then list every axiom, with how many theorems depend on it
```

`-j N` checks the proofs of theorems on N threads. Each thread reads the export and builds the environment itself, so
memory grows N-fold: on the corpora below, `-j 8` is 2.3–2.6× faster than one thread and takes 8× the memory.

To check a Lean library with lll, export it with the `leanexport` that ships with the Lean toolchain:

```sh
LEAN_PATH=$(lean --print-libdir) leanexport Init > init.ndjson   # all of Init, and everything it depends on
lll export init.ndjson
```

## How it works

The pipeline mirrors Lean 4.37's:

1. **Parser** (`lex.rs`, `syntax.rs`).
2. **Elaborator** (`elab.rs`). Produces the terms Lean produces: `match` becomes `casesOn` trees, structural
   recursion becomes `brecOn` with `below`, operators go through `HAdd`/`OfNat`/`BEq`, `if` through `ite`/`dite`, and
   `by decide` becomes `of_decide_eq_true` over a `Decidable` instance.
3. **Kernel** (`kernel.rs`, `inductive.rs`). A port of Lean 4.37's kernel: universes, mutual and nested inductive
   types with their recursors (generated and checked as Lean does), the quotient, projections, lazy delta reduction
   with Lean's reducibility hints, eta for functions and structures, proof irrelevance, K-like reduction, string
   literals, and GMP-accelerated `Nat` literals with the same operations as Lean. Universe constraints are decided
   exactly. The prelude (`prelude.rs`) is written in the kernel language and checked on every run.
4. **Lean export reader** (`export.rs`). Reads `leanexport`'s NDJSON and replays every declaration through the
   kernel in order. For an inductive block, lll generates the recursors itself and checks they match Lean's.
   Exports in format 3.2.0 are checked with Lean 4.38's kernel: inductive types carry flags (impredicative, K,
   projections, eta, large elimination) that the kernel checks rather than derives, `Quot` lives in
   `Sort (max 1 u)`, unit-like types may have fields, and strings are taken apart into byte arrays.
5. **Call-by-need fast path** (`machine.rs`). Proofs by `decide` end in equalities between closed terms. Lean
   reduces them by substitution; lll evaluates them with a lazy Krivine machine, in the spirit of Coq's lazy
   reduction and of normalization by evaluation in [smalltt](https://github.com/AndrasKovacs/smalltt):
   - each definition is compiled once;
   - every argument is evaluated at most once;
   - the continuation lives on the heap, so a million-level recursion checks fine where a recursive kernel
     overflows its stack.
6. **C backend** (`codegen.rs`, `runtime/lll.h`). A-normal-form IR, closed-term extraction, borrow inference,
   reference counting with reset/reuse, and tail calls as loops. `lllc` uses the same clang, sysroot and flags as
   `leanc` when a Lean toolchain is installed, so both compilers are measured with the same C compiler.
7. **Interpreter** (`interp.rs`), for `lll run`.

## Soundness

A proof checker is only as good as its "no". lll's rules:

- **The fast path never weakens the kernel.** It says "equal" only when both sides reduce to the same literal or to
  the same constructor with equal fields. It says "different" only for distinct literals, or distinct constructors
  of a type outside `Prop`, where proof irrelevance cannot make them equal. Anything else goes to the full kernel.
- **Native arithmetic only for the real operations.** The kernel computes `Nat.add 2 2` with big-number arithmetic
  rather than unfolding it, which is only sound if the definition called `Nat.add` is addition. `primitive.rs`
  certifies each operation when it is declared: the structural ones by their recurrence equations, checked
  definitionally on variables; the well-founded ones (`div`, `mod`, `gcd`, bitwise) by a SHA-256 fingerprint of
  the definition and everything it depends on, against Lean releases. Anything else is unfolded like any definition.
- **Every rule has a test that must fail.** `tests/core/neg` and `tests/neg` hold false theorems, ill-typed terms
  and non-terminating definitions, all of which must be rejected. For example, two proofs in `Prop` built with
  different constructors must be accepted as equal, while the same shape in `Type` must be rejected.
- **The checker itself is proved memory-safe** by Rattle, end to end: parser, kernel, code generator and
  interpreter.

Found a way to make lll accept something false? That is the most valuable bug you can report: see
[SECURITY.md](SECURITY.md).

## What works today

lll is a **subset** of Lean 4, growing toward real-world files.

- ✅ `def` with parameters and pattern-matching equations, `if`, `match`, `do` blocks with `IO.println`.
- ✅ `Nat` (arbitrary precision), `Bool`, `List α`, `IO Unit`.
- ✅ `theorem … := by decide +kernel | by decide | by rfl | rfl`.
- ✅ Structural recursion on `Nat` and `List`, checked for termination.
- ✅ Checking Lean's own output: every declaration of Lean's `Init`, exported with `leanexport`, including mutual and
  nested inductive types, the quotient, well-founded recursion, `omega` and `simp` proofs.
- 🚧 Well-founded recursion and `mutual` blocks in `.lean` files (the kernel checks them; the elaborator does not
  produce them yet).
- 🚧 User-defined `structure`, `inductive` and `class` declarations in `.lean` files.
- 🚧 Tactics beyond `decide` and `rfl`.
- ✅ `unsafe` and `partial` declarations in exports, checked with the rules of Lean's kernel.
- ✅ All of Mathlib through `lll export` (Lean 4.38.0-rc1), and exports of Lean 4.33 to 4.38.

Known differences from Lean: structural recursion only; `Nat.le` is a definition (`Nat.ble n m = true`) rather
than an inductive; `IO`, `String` and `toString` are kernel axioms; numeric patterns go up to 64; Lean's auxiliary
definitions (`match_1`, `eq_1`, `sizeOf`) are not generated.

## Building the proved binary

The real build runs Rattle's proofs. It needs Linux x86-64 and Rattle cloned next to this repository
(`../rattle`, see Rattle's README):

```sh
bazel build //:lll               # proved, -O3
scripts/build-unproved.sh -O3    # Rattle without proofs, for quick iterations (needs RATTLE_LIB)
```

## Tests

```sh
tests/run.sh "$PWD/lll"
LLL_TEST_CFLAGS="-fsanitize=address,undefined" tests/run.sh "$PWD/lll"   # with sanitizers
```

The suite checks:
- the prelude;
- the core tests: `tests/core/ok` must pass and `tests/core/neg` must be rejected;
- the `.lean` programs and their negative counterparts;
- a Lean export (`tests/export`): mutual and nested inductive types, structure eta, the quotient, string literals,
  `Nat` operations and K-like reduction must check, and tampered copies (a wrong value, a wrong recursor) must be
  rejected;
- Lean 4.38 exports from the Lean Kernel Arena (`tests/arena`), one per mistake lll made on the way to passing all
  of it; `scripts/arena.sh "$PWD/lll"` runs the whole arena;
- that every native binary prints exactly what `lll run` prints, using a debug runtime that fails on leaked memory.

## Contributing

Issues and pull requests are welcome; read [CONTRIBUTING.md](CONTRIBUTING.md) first. Good first areas: a missing
Lean feature from the list above, a benchmark where Lean wins, or a new negative test.

## License

lll is licensed under the [Apache License 2.0](LICENSE), the same license as Lean 4 and Rattle. Redistributions
and derived works must keep the copyright and attribution notices in [NOTICE](NOTICE).

Copyright 2026 Roberto Rosmaninho.

## Acknowledgments

lll stands on the shoulders of [Lean 4](https://lean-lang.org) and its kernel,
[Rattle](https://github.com/anthropics/rattle), Coq's lazy reduction machine, András Kovács'
[smalltt](https://github.com/AndrasKovacs/smalltt), and the independent Lean checkers
[nanoda](https://github.com/ammkrn/nanoda_lib) and [lean4lean](https://github.com/digama0/lean4lean).

lll is an independent project and is not affiliated with or endorsed by the Lean FRO.
