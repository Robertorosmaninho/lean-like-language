# Lean Kernel Arena regressions

A few tests of the [Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena) (Apache License 2.0), each
a Lean 4.38 kernel export (format 3.2.0): `good/` must be accepted and `bad/` rejected. One per mistake lll made
before passing the whole arena:

- `renovation/*`: the per-type flags of Lean 4.38 inductives (impredicative, K, projections, eta, large
  elimination), checked rather than derived; Quot, unit-like types, byte arrays, eta for recursors.
- `nat-add-native`: a prelude whose `Nat.add` is not addition, which the kernel must not compute natively.
- `nat-pow-huge`: `2 ^ 2^64 = 0`, which the kernel refuses to compute and so rejects.
- `nat-*-lit`, `str-*-lit`: literals typed in a prelude whose `Nat` or `String` is not the standard one (no
  constructors, swapped ones, a nullary one), two of them ending in a proof of `False`.
- `nested-index-type-param`: a nested inductive whose container's indices range over the block.
- `names-same-spelling`: `«a.b»` and `a.b` are different names.
- `proj-app-lazy-delta`: took minutes while structural hashes of long chains collided.
- `level-max-imax`: did not finish while each parameter under an `imax` was split into zero and nonzero.
- `shared-type-nested`: did not finish while a type of 2^60 leaves and 60 distinct subterms was walked as a tree.
- `let-fold`: checked the body of a `let` with its value substituted, so arithmetic on the variable evaluated it.

Found by `scripts/fuzz.py` (mutants of arena tests):

- `nested-ctor-other-name`: a nested occurrence of a type whose constructor is not named under it (`α.nil` of
  `NList`), which Lean refuses and lll accepted, or crashed on if the name was shorter than the type's.
- `quot-line-twice`: the line of `Quot.lift` twice, which Lean refuses as it does any repeated declaration.
- `level-param-repeated-name`: the file declares one name twice, and a universe parameter is used by both numbers.

And `152`/`155`, `ByteArray.getAsNat!` past the end (0), which the kernel computes natively since Lean 4.38.

`scripts/arena.sh` runs the whole arena.
