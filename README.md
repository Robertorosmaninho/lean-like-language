# lean-like-language (`lll`)

A subset of Lean 4, written in [Rattle](https://github.com/anthropics/rattle). Rattle proves `lll` itself
safe (no memory errors and no undefined behavior) when it compiles it.

The goal is to accept the same `.lean` files of the subset and do the same work on them that Lean does:
elaborate, check types, termination and proofs in a kernel, compile to native C and run. That makes the
performance comparison fair.

## Usage

```sh
lll check FILE.lean [--no-proofs]  # like `lean FILE.lean`: elaborates and checks everything in the kernel, theorems included
lll c FILE.lean OUT.c              # like `lean -c`: checks everything and only then emits C
scripts/lllc OUT.c -o prog         # like `leanc`: compiles the C with the runtime (runtime/lll.h)
lll run FILE.lean                  # like `lean --run`: checks everything and interprets `main`
lll core FILE.core                 # checks declarations written directly in the kernel language
lll prelude                        # only checks the prelude
```

## How it works

The pipeline follows Lean 4.37's:

1. **Lexer and parser** (`lex.rs`, `syntax.rs`).
2. **Elaborator** (`elab.rs`). Produces the same terms as Lean:
   - `match` becomes trees of `casesOn`.
   - Structural recursion becomes `brecOn`, with `below` built from `PProd`.
   - Operators go through the classes (`HAdd.hAdd Nat Nat Nat (instHAdd …)`, `OfNat.ofNat`, `BEq` via `instBEqOfDecidableEq`).
   - `if` goes through `ite` and `dite`.
   - `by decide` becomes `of_decide_eq_true` over the `Decidable` instance, which is a structure as in Lean 4.37.
3. **Kernel** (`kernel.rs`). This is what checks everything:
   - Dependent type theory with universes and inductives, with recursors and `casesOn`.
   - Projections, `whnf` reduction and definitional equality with lazy unfolding.
   - Eta and proof irrelevance.
   - `Nat` literals with arbitrary-precision arithmetic (`nat.rs`), accelerated as in Lean's kernel.
   - The prelude (`prelude.rs`) is written in the kernel language and checked on every run.
   - Fast path for equalities between closed terms, such as those from `decide` (`machine.rs`). It is a
     call-by-need machine with environments and an explicit stack, like Coq's lazy reduction, which Lean does not
     have. It only answers "equal" when both sides reduce to the same value, and "different" when they reduce to
     different literals or constructors of a type outside `Prop`. Otherwise the kernel decides.
4. **C backend** (`codegen.rs`, `runtime/lll.h`). Follows Lean's compiler:
   - IR in A-normal form; `&&`/`||` do not evaluate the second operand unless needed.
   - Closed top-level terms of each function are computed only once.
   - Borrowed-parameter inference.
   - Reference counting with cell reset/reuse.
   - Tail calls become loops.
   - Unboxed small Nats, GMP for big ones.
   - `lllc` uses the same clang, sysroot and flags as `leanc` when the Lean toolchain is installed.
5. **Interpreter** (`interp.rs`), for `lll run`.

## The subset

- `def` with parameters and equations (`| p, q => e`).
- `theorem name : a = b := by decide +kernel | by decide | by rfl | rfl`.
- The types `Nat`, `Bool`, `List T` and `IO Unit`.
- `if`, `match`, and `do` with `IO.println (toString e)`.

## Remaining differences from Lean

They do not change the work done on the example, but they exist:

- **Recursion:** structural only (`brecOn`). There is no well-founded recursion; the example uses fuel where it would need it.
- **`Nat.le`:** defined as `Nat.ble n m = true`. In Lean it is an inductive; `decide` ends up at the same `Nat.ble`.
- **IO:** `String`, `IO`, `IO.println` and `toString` are axioms in the kernel. `do` becomes `IO.seq`, and there is no `EStateM` monad.
- **No Lean auxiliaries:** the auxiliary `match` definitions (`match_1`), the equation lemmas (`eq_1`…) and `sizeOf` are not generated.
- **Patterns:** literals up to 64 in patterns.
- **Output and memory:** the binary writes directly with `write`; Lean uses `IO` streams. The runtime has no threads and no objects shared between threads (Lean uses atomic reference counting for those).

## Building

Requires Linux x86-64 and a built `rattle` in `../rattle` (see Rattle's README).

```sh
bazel build //:lll               # with proofs and O3 (the real build)
scripts/build-unproved.sh -O3    # fast, without proofs, for development (needs RATTLE_LIB)
```

## Tests

```sh
tests/run.sh ABSOLUTE_PATH_TO_LLL
```

The tests cover:

- The prelude and the files in `tests/core/ok` must pass; those in `tests/core/neg` (ill-typed terms) must be rejected by the kernel.
- `tests/Example.lean` and `tests/big.lean` must be checked, proofs included; every file in `tests/neg/` must be rejected.
- For `Example.lean`, `big.lean` and `tests/c/*.lean`, the native binary must print the same as `lll run`. It is compiled with the runtime in debug mode (`-DLLL_DEBUG`), which reports leaked memory blocks.

`LLL_TEST_CFLAGS="-fsanitize=address,undefined"` also enables the sanitizers.
