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
- 🎯 **Honest comparisons.** lll elaborates your file into the same kernel terms Lean 4.37 produces (`casesOn`,
  `brecOn`, `Decidable` instances…) and checks them the same way. No shortcuts: if the proof is false, the kernel
  rejects it.
- 🔧 **Native code too.** `lll c` compiles programs to C the way Lean's compiler does: reference counting with
  in-place reuse, borrow inference, and unboxed small `Nat`s with GMP for big ones.

## Benchmarks

Intel i9-13900K, Ubuntu 24.04, Lean 4.37.1, all runs pinned to the P-cores. lll is the proved Rattle build at `-O3`.

**A real proof workload:** a table of van der Waerden numbers, proved by exhaustive search in **4,366 lemmas** of
the form `… := by decide +kernel` (`W(3,3) = 27`, `w(2;3,7) = 46`, `w(2;4,5) = 55`, and five more).

| | Lean 4.37.1 | lll |
|---|---|---|
| Check the whole file | *running now* (≈ 2.9 h, estimated from a 1-in-50 sample) | **24.8 min** |
| Peak memory | *running now* (10.6 GB on the sample) | **113 MB** |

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
```

## How it works

The pipeline mirrors Lean 4.37's:

1. **Parser** (`lex.rs`, `syntax.rs`).
2. **Elaborator** (`elab.rs`). Produces the terms Lean produces: `match` becomes `casesOn` trees, structural
   recursion becomes `brecOn` with `below`, operators go through `HAdd`/`OfNat`/`BEq`, `if` through `ite`/`dite`, and
   `by decide` becomes `of_decide_eq_true` over a `Decidable` instance.
3. **Kernel** (`kernel.rs`). Dependent type theory with universes, inductive types and recursors, projections, lazy
   delta reduction, eta and proof irrelevance, and GMP-accelerated `Nat` literals as in Lean. The prelude
   (`prelude.rs`) is written in the kernel language and checked on every run.
4. **Call-by-need fast path** (`machine.rs`). Proofs by `decide` end in equalities between closed terms. Lean
   reduces them by substitution; lll evaluates them with a lazy Krivine machine, in the spirit of Coq's lazy
   reduction and of normalization by evaluation in [smalltt](https://github.com/AndrasKovacs/smalltt):
   - each definition is compiled once;
   - every argument is evaluated at most once;
   - the continuation lives on the heap, so a million-level recursion checks fine where a recursive kernel
     overflows its stack.
5. **C backend** (`codegen.rs`, `runtime/lll.h`). A-normal-form IR, closed-term extraction, borrow inference,
   reference counting with reset/reuse, and tail calls as loops. `lllc` uses the same clang, sysroot and flags as
   `leanc` when a Lean toolchain is installed, so both compilers are measured with the same C compiler.
6. **Interpreter** (`interp.rs`), for `lll run`.

## Soundness

A proof checker is only as good as its "no". lll's rules:

- **The fast path never weakens the kernel.** It says "equal" only when both sides reduce to the same literal or to
  the same constructor with equal fields. It says "different" only for distinct literals, or distinct constructors
  of a type outside `Prop`, where proof irrelevance cannot make them equal. Anything else goes to the full kernel.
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
- 🚧 Well-founded recursion, `mutual` blocks.
- 🚧 User-defined `structure`, `inductive` and `class` declarations in `.lean` files (the kernel already checks
  inductive types and structures written in `.core` files).
- 🚧 Tactics beyond `decide` and `rfl`.
- 🔭 Reading `.olean` files and checking real libraries.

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
