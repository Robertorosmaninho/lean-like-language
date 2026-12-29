# How lll is verified

lll is correct if it gives the verdict of Lean's kernel on every export: it accepts what Lean accepts, and above all
it never accepts what Lean rejects. A checker that says "ok" to a false theorem is worse than no checker. This page
says how that is tested, what the tests have found, where lll and Lean differ on purpose, and what is not proven.

- [Agreement with Lean](#agreement-with-lean)
- [Differential fuzzing against Lean's checker](#differential-fuzzing-against-leans-checker)
- [Native arithmetic against Python's integers](#native-arithmetic-against-pythons-integers)
- [Fair comparison: no work is skipped](#fair-comparison-no-work-is-skipped)
- [Differences by design](#differences-by-design)
- [What is proven, and what is not](#what-is-proven-and-what-is-not)

## Agreement with Lean

| Test | Result |
|---|---|
| [Lean Kernel Arena](https://arena.lean-lang.org), Lean 4.38.0-rc1 | **444 of 444** expected verdicts (Lean's `leanchecker`: 443) |
| Lean's `Init` and `Std`, all of Mathlib (707,508 declarations), Anthropic's VP ≠ VNP (719,880), the Lean proof of the Riemann hypothesis, compact edition (770,254) | every declaration accepted, as by Lean |
| The axioms of VP ≠ VNP and of the Riemann hypothesis's five main theorems | the same report as Lean's `#print axioms` |
| `tests/run.sh` | 49 files and tampered exports that must be rejected, each for its reason |

CI runs the whole arena and the suite on every change, on Linux and macOS, and again with overflow checks and debug
assertions on.

## Differential fuzzing against Lean's checker

`scripts/fuzz.py` takes real exports (the arena's tests and lll's own) and makes mutants: one to three edits that
respect the JSON structure. It changes a number or a string, swaps, deletes or duplicates lines, changes a
declaration's kind, drops a field, or damages the raw text. Each mutant is checked by lll and by Lean's
`leanchecker --from-export`. lll must not crash and must not hang where Lean does not, and the two verdicts must
agree.

| Campaign | Oracle | Mutants | lll accepts a mutant Lean rejects | Other disagreements |
|---|---|---:|---:|---|
| lll's own tests, before the fixes below | `leanchecker` 4.37.1 | | 180 | |
| The same, 10 min, after them | `leanchecker` 4.37.1 | 9,744 | **0** | 153, all differences by design |
| Arena, 30 min | `leanchecker` 4.38 | 58,800 | **0** | 3 slow rejections, 1 omitted recursor (both fixed below); 76 by design |
| Arena, 20 min, release build (ef1fb61) | `leanchecker` 4.38 | 36,176 | **0** | 2, in the meta line, by design |

Every earlier disagreement was replayed on the release build: the 180 accepted mutants are now rejected, and of the
2,485 kept by the first arena campaigns one remains, the renamed `Bool` of the table below.

What the fuzzing found, all fixed:

- **An export claiming no format version was read as the oldest format**, with that kernel's rules (1fc4dfb). The
  version must now come first, and be one lll knows.
- **lll's reader was more lenient than Lean's** (9bf8533). It ignored what it did not need: binder names and
  annotations, unknown keys, the redundant fields of inductive blocks (`induct`, `all`), and the names of a
  recursor's universes. It also compared recursors up to definitional equality. Lean rejected 919 such mutants that
  lll accepted. None made lll accept a false theorem, since lll checks with the recursors it generates itself. But
  the verdicts differed, so lll now reads the format with Lean's schema and compares as Lean's replay does.
- **An index past 32 bits was truncated** (9bf8533): term `4294967297` silently meant term `1`. It is now an error.
- **A numeric name component past 64 bits was refused** (480de68). Lean reads any natural number there.
- **Rejecting a term with much sharing could take minutes** (b66d51b): lll wrote the whole ill-typed term into its
  message, and a DAG can be exponentially large as text. Messages now stop after 4,000 nodes; such mutants are
  rejected in 0.8 s, where Lean takes 1 s.
- **An inductive block had to list its recursors** (ef1fb61). Lean's replay adds those the kernel generates; lll
  now does too, and still checks that each one listed is one of them.

CI fuzzes for 5 minutes on every change and for 50 minutes every week, with Lean 4.38's `leanchecker` as the oracle.
Any disagreement, crash or hang fails the build and keeps the mutants.

## Native arithmetic against Python's integers

The kernel computes `Nat` operations on literals natively (`src/nat.rs`: base-2⁶⁴ limbs, Karatsuba
multiplication, long division). `scripts/nat-diff.py` writes thousands of theorems `Nat.op a b = c`, with `c` from
Python's integers. The numbers go from 0 and the limb boundaries (2⁶⁴ ± 1, 2¹²⁸) to 40,000 bits, with long runs of
ones for carries and borrows. lll must accept every one, and must reject each one made false, for its type.
33,000 true and 3,300 false theorems pass; CI runs 3,000 more on every change.

## Fair comparison: no work is skipped

The speed comparisons in [BENCHMARKS.md](BENCHMARKS.md) are only fair if lll does all the work Lean does:

- **Every declaration is checked, in file order, every time.** There are no caches across runs and no files besides
  the export. Parsing is included in lll's time, as it is in `leanchecker`'s.
- **`-j N` partitions work; it never skips it.** Thread *k* checks the proofs of the theorems numbered *k* modulo *N*.
  Every thread checks every other declaration, and the type of every theorem, since the environment must be the same.
  Single-threaded runs, which all comparisons use unless marked, check every proof.
- **Faster means smarter, never less.** The call-by-need machine says "equal" only when both sides reduce to the
  same data, and "different" only when proof irrelevance cannot make them equal. Anything else goes to the full
  kernel. Native arithmetic is used only for definitions certified to be the standard ones (see below).
- **Both checkers read the same file** where both can: `leanchecker --from-export` and `lll export` get the same
  export.

## Differences by design

| Where | Lean | lll |
|---|---|---|
| A prelude whose `Nat.add` is not addition (arena `bad-prelude/nat-add-native`) | accepts: computes `Nat.add` by name | rejects: it certifies the definition before computing with it |
| Literals in a prelude whose `Nat` or `String` is not the standard type (arena `bad-prelude/*-lit`) | accepts: trusts the prelude | rejects: before the first literal of each kind, checks that `Nat`, `String`, `ByteArray`, `List` and the constants literals unfold to have Lean's shapes |
| `Bool` renamed consistently, with `Nat.beq` used | rejects: its `Nat.beq` produces `Bool.true` by name | accepts, as the environment is well-typed |
| A `Nat` operation that is not the standard definition | computes by name | unfolds the definition, which can take very long |
| `unsafe` and `partial` declarations | `leanchecker` skips them | checks them, in unsafe mode |
| The first line's format version | ignored | required: it decides which kernel rules apply |
| Declarations out of dependency order | replayed in dependency order | checked in file order, as `lean4export` writes them |

In each row lll takes the more conservative choice. The fuzzer does not count these: it skips seeds and renames of
the names Lean's kernel trusts, and it does not count a mutant on which lll announced a non-standard `Nat`
definition and then ran out of time.

## What is proven, and what is not

- **Memory safety is proven.** The release binary is built by [Rattle](https://github.com/anthropics/rattle), which
  proves the whole program memory-safe. lll has no `unsafe` code and no dependencies.
- **The type checker's soundness is not proven.** No proof says lll accepts only well-typed terms. The evidence is
  the testing above, and that lll follows the rules of Lean's kernel, which is itself unproven. The
  [lean4lean](https://github.com/digama0/lean4lean) project is working on such a proof for Lean's own kernel.
- **Big-number arithmetic on limbs is proven correct.** The limb functions behind the kernel's natural numbers past
  64 bits are in `src/limbs.rt`, each with a contract that Rattle proves for every input (`specs/Lib.antt` defines
  `value`, the number little-endian base-2⁶⁴ limbs stand for, and `trimmed`, no zero limb on top):
  - `add_limbs`: `value result = value a + value b`.
  - `cmp_limbs`: for trimmed limbs, -1, 0 or 1 as `value a` is below, equal to or above `value b`.
  - `sub_in_place`: when `value b ≤ value a`, `a` ends holding `value a - value b`.
  - `mul_limbs` (schoolbook below 32 limbs, Karatsuba above) and `mul_school`: `value result = value a * value b`.
  - `divmod_limbs` (Knuth's algorithm D) and `divmod_small`: `value a = value q * value b + value r` with
    `value r < value b`, for trimmed `a` and nonzero trimmed `b`.

  They are the same algorithms as before; the only change to the code is a one-limb check at the start of
  `divmod_limbs`. The proofs are in `proofs/`. rustc reads `src/plain/limbs.rs`, the file without its contracts,
  which `scripts/plain.py` writes and `scripts/lint.sh` keeps in step.
- **The `Nat` code around them is not proven.** `src/nat.rs` calls these functions from ordinary Rust, which
  Rattle checks for memory safety only. The one-word fast paths, the truncation of `a - b` to 0 when `a < b`, the
  trimming that `cmp_limbs` and `divmod_limbs` count on, and the bitwise operations, shifts and powers are tested,
  not proven. The same goes for the preconditions of `divmod_small` (`d ≠ 0`) and `shl_bits`
  (`s < 64`) at the places where `nat.rs` calls them.
- **Next: functional proofs of the rest, with Rattle's contracts.** The `Nat` operations in `src/nat.rs`, then the
  decision procedure for universe levels, then freedom from panics.
