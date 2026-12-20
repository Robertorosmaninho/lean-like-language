# Reading `.olean` files

`lll olean` checks a Lean environment from the `.olean` files Lean writes, as `leanchecker --fresh` does, so
`lean4export` is no longer in the trusted chain and the comparison with Lean is like for like:

```
LEAN_PATH=$(lean --print-libdir) lll olean Init          # a module and everything it imports
lake env lll olean Mathlib                               # lake sets LEAN_PATH
lll olean path/to/Module.olean [-j N] [--axioms [NAME...]]
```

Modules are found in `LEAN_PATH`, as Lean finds them (`A.B.C` is `DIR/A/B/C.olean` in the first directory that has
it). `-j` and `--axioms` are those of `lll export`. The reader is `src/olean.rs`; this note is what it relies on,
from Lean's own sources: `src/library/module.cpp` (the file), `src/runtime/compact.cpp` (the compacted region),
`src/include/lean/lean.h` (objects), `src/Lean/Environment.lean` (`ModuleData`, the parts, the import order),
`src/Lean/Declaration.lean`, `Expr.lean`, `Level.lean`, `Init/Prelude.lean` (`Name`), `src/Lean/Replay.lean`
(what `leanchecker` does with the constants). The format is the same on every platform for one Lean version.

## The file (Lean 4.38.0-rc1, `.olean` version 5)

| offset | size | field |
|---|---|---|
| 0 | 5 | `olean` |
| 5 | 1 | version: 5 |
| 6 | 1 | flags: 0 (bit 0 was "big numbers are GMP's" up to version 4) |
| 7 | 33 | Lean's version, `\0`-padded (`4.38.0-rc1`) |
| 40 | 40 | githash, `\0`-padded |
| 80 | 8 | base address: the address the file's first byte had when written |
| 88 | 8 | `data_size` |
| 96 | `data_size` | the compacted data |
| ... | 4 + 8n | `n`, then the data offsets of the closures' code pointers (`m_fun`) |
| ... | 4 + ... | the libraries that code is in: count, then each one's address (8), name length (4) and name; the file ends here |

All numbers are little-endian. Pointers in the data are addresses: the object at file offset `o` has address
`base + o`. The first word of the data is the root: a pointer to the `ModuleData`. Objects follow, each 8-byte aligned,
**children before parents**: the compactor writes an object's fields first, and shares objects that are equal
(byte for byte, so whole subterms) by writing them once. lll relies on this: every pointer in an object must be below
the object, so no walk can loop.

A module of the module system (`module` at the top of the file, as all of `Init` and `Std` are) has three parts,
written by one compactor: `M.olean` (the exported view), `M.olean.server`, `M.olean.private`. Each part has its own
header and base address (the bases follow each other, so the ranges do not overlap), and may point into the earlier
parts. The last part's `ModuleData` has every constant of the module (Lean: "the most private part subsumes all prior
ones"); `leanchecker` and lll use it. `isModule` (in the first part) says whether the other two exist.

### Objects (`lean.h`)

Every object starts with an 8-byte header: `m_rc` (4 bytes, 0 in a compacted region), `m_cs_sz` (2: the object's
size for small objects), `m_other` (1: the number of pointer fields of a constructor, the element size of a scalar
array), `m_tag` (1).

| tag | object | layout after the header |
|---|---|---|
| 0–243 | constructor `tag` | `m_other` pointers, then the scalar fields: 8-byte ones, then 4, 2, 1-byte ones, each group in declaration order |
| 245 | closure | code pointer, arity (2 bytes), number of fixed arguments `k` (2), padding, `k` pointers |
| 246 | `Array` | size, capacity, pointers |
| 248 | scalar array (`ByteArray`) | size, capacity, bytes |
| 249 | `String` | size in bytes with the final `\0`, capacity, length in characters, bytes |
| 250 | big number, GMP's (version ≤ 4, flags bit 0 set) | `int alloc, int size, limb *d`, then `size` 64-bit limbs |
| 250 | big number, Lean's own (version ≤ 4, flags bit 0 clear) | `bool sign` (padded to 8), `size_t size`, `uint32 *digits`, then `size` 32-bit digits |

A field whose value has bit 0 set is a boxed scalar, `v >> 1`: small `Nat`s (below 2^63), and the constructors with
no fields of an inductive type some of whose constructors have fields (`List.nil` is `1`, the scalar 0; `Option.none`,
`Name.anonymous`, `ReducibilityHints.opaque` too). A `Bool`, an enumeration (`DefinitionSafety`, `QuotKind`,
`BinderInfo`) is a scalar byte of its structure. A `Nat` past 2^63 is an object: from version 5 a `ByteArray` of
little-endian 64-bit digits (`Init.Data.Nat.BigRuntime`; it may end in one more byte, the sign of a big `Int`),
before that an object of tag 250: GMP's in official builds, Lean's own (`src/runtime/mpz.h`) in a build without GMP.

Closures are only in files saved with `allowClosures` (never by Lean for a module, but a program may save one). No
closure can be in a declaration; lll checks that each offset of the trailer is at a closure of the data and that the
library table ends the file, and reads on (a closure where a declaration's object should be is an error, as any
object of the wrong kind).

### `ModuleData` and the declarations

Pointer fields in order, then scalars. `[data]` is the computed hash field (a `UInt64`) that `Name`, `Level` and
`Expr` carry in every constructor; lll ignores it.

| type | constructors (tag: pointer fields; scalars) |
|---|---|
| `ModuleData` | 0: imports, constNames, constants, extraConstNames, entries, constTrie?, extraConstTrie?; isModule |
| `Import` | 0: module; importAll, isExported, isMeta |
| `Name` | anonymous = scalar 0; 1 `str`: prefix, String; [data] — 2 `num`: prefix, Nat; [data] |
| `Level` | 0 zero; 1 succ: l; 2 max: a, b; 3 imax: a, b; 4 param: Name; 5 mvar — all with [data] |
| `Expr` | 0 bvar: Nat; 1 fvar; 2 mvar; 3 sort: Level; 4 const: Name, List Level; 5 app: f, a; 6 lam and 7 forallE: binder name, type, body; [data], BinderInfo; 8 letE: name, type, value, body; [data], nondep; 9 lit: Literal; 10 mdata: MData, Expr; 11 proj: type name, Nat, Expr |
| `Literal` | 0 natVal: Nat; 1 strVal: String; 2 byteArrayVal: ByteArray (from 4.38) |
| `ConstantInfo` | 0 axiom, 1 defn, 2 thm, 3 opaque, 4 quot, 5 induct, 6 ctor, 7 rec: one field, the value below |
| `ConstantVal` | name, levelParams (List Name), type |
| `AxiomVal` | ConstantVal; isUnsafe |
| `DefinitionVal` | ConstantVal, value, hints, all; safety (0 unsafe, 1 safe, 2 partial) |
| `ReducibilityHints` | opaque = scalar 0, abbrev = scalar 1, 2 regular: no pointers; UInt32 |
| `TheoremVal` | ConstantVal, value, all |
| `OpaqueVal` | ConstantVal, value, all; isUnsafe |
| `QuotVal` | ConstantVal; kind (0 type, 1 ctor, 2 lift, 3 ind) |
| `InductiveVal` | ConstantVal, numParams, numIndices, all, ctors, numNested; isRec, isUnsafe, isImpredicative, isK, hasProjections, hasEta, hasLargeElim |
| `ConstructorVal` | ConstantVal, induct, cidx, numParams, numFields; isUnsafe |
| `RecursorVal` | ConstantVal, all, numParams, numIndices, numMotives, numMinors, rules; k, isUnsafe |
| `RecursorRule` | ctor, nfields, rhs |
| `List` | nil = scalar 0; 1 cons: head, tail |

lll reads the imports, `constNames` (each must be the name of its constant), `constants` and `isModule`. It does not
read the environment extension entries, `extraConstNames` (auxiliary names of the code generator, not constants) or
the prefix trees; nor binder names (the annotation must be one of the four), metadata (dropped, as by `leanexport`
without `--export-mdata`) or the cached `[data]` fields.

### Earlier versions

| Lean | `.olean` version | differences from 4.38 |
|---|---|---|
| 4.33 – 4.36 | 2, 3 | version 2: the data follows the 88-byte header directly, to the end of the file (no `data_size`, no trailer); version 3, written only with closures: the framing of version 5. `ModuleData` has no prefix trees (5 pointer fields) |
| 4.37 | 4 | the framing of version 5 |
| ≤ 4.37 | 2, 3, 4 | big numbers are tag-250 objects, GMP's (flags bit 0 set, as in official builds) or Lean's own (bit 0 clear); `InductiveVal` has `isRec, isUnsafe, isReflexive` instead of the five flags (export format 3.1 against 3.2); no `byteArrayVal` literal |

lll reads versions 2 to 5, and picks the kernel's rules from the version as `lll export` does from the export
format: version 5 is Lean 4.38's kernel (format 3.2, inductive flags as inputs), 2 to 4 the earlier one (format 3.1).
Every module of a run must have the same version and flags.

## How lll checks the modules

1. **Import order.** From each target, depth first: a module's imports (in their order), then the module, as Lean's
   `importModules` does. A module seen twice is read once; an import cycle is an error.
2. **The constants of a module**, from the last part, go to the export loader (`export.rs`): names, universe levels and
   terms into its tables (a term is built once per object, so the compactor's sharing is kept), each declaration as the
   record an export would hold (`{"thm": {...}}`, `{"inductive": {"types", "ctors", "recs"}}`, ...). From there they
   take the same code paths as `lll export`: the same checks of every field, the same kernel, the comparison of the
   generated recursors and quotient with Lean's.
3. **Order within a module**, as Lean's `replay`: a constant comes after the constants its terms use (`getUsedConstants`,
   plus the type names of projections, plus what literals reduce to: `Nat` for numbers, `String`, `ByteArray`,
   `UInt8.ofNat`, `Char.ofNat`, `String.ofList` for strings, as `leanexport` orders them), depth first with an explicit
   stack. `String`, `ByteArray` and `UInt8.ofNat` go first, as in `replay`. An inductive type comes with its whole block:
   the types of its `all`, their constructors, and the recursors whose `all` names one of them (the auxiliary recursors
   of nested types included). The quotient's four constants come together, after `Eq`.
4. **What is checked**: every constant but the unsafe and partial ones, which Lean's `replay` and `leanexport` leave out
   too. A safe constant that uses one is then an error (an unknown constant), as in Lean.
5. **The same constant in two modules** is accepted where Lean's import accepts it (`subsumesInfo`): with the same name,
   universe parameters and type, a theorem for a theorem with the same `all` (the proofs may differ), a theorem for an
   axiom of its own name (either first), an axiom for an axiom whose type is plainly a proposition (`isPropCheap`:
   `∀ ..., p xs...` with `p : ∀ args..., Prop`, as many `args` as `xs`). The first module's constant is kept: where Lean
   would put a later theorem in place of an axiom, lll does not check that theorem's proof, and still counts the axiom
   (`--axioms`). Any other name declared twice is an error.
6. **An inductive type's constructors and recursors** must be in its module: Lean adds them with the type (one
   `addDecl`), so a file with a recursor elsewhere is not one Lean writes, and lll refuses it.

### Malformed files

The file is not trusted. Every read is bounds-checked; every object must have the shape its type gives it (tag, number
of pointer fields, size); every pointer must point into a part of the module, aligned, and below the object holding it;
strings must be UTF-8 with their final `\0`; Bools 0 or 1; counts below 2^64; levels at most 10,000 deep (terms and names
are walked with explicit stacks). Anything else is an error, never a panic, an out-of-bounds read or a loop. The test
suite damages each fixture in a few ways; a scratch fuzzer (1,500 random mutations of `Fix.olean`, 1,500 of each of
the two `Small` fixtures, 300 of a 4.38 module of three parts: truncations, bytes, bit flips in pointers, header fields,
the trailer) found no crash and no hang.

## Validation

| | `lll olean` | `lll export` | |
|---|---|---|---|
| Init, 4.38.0-rc1 | 69,956 declarations, ok | 69,956 (the arena's Init export), ok | the same names |
| Std, 4.38.0-rc1 | 117,797, ok | 117,797, ok | the same count |
| Init, 4.37.1 | 68,748, ok | 62,454, ok (`leanexport Init`) | the export's names are a subset; the 6,294 others are all internal (a component starting with `_`), which 4.37's `leanexport` skips unless used |
| Init and Std, 4.38.0-rc1 | 123,818, ok | | |
| Init and Std, 4.37.1 | 121,204, ok | | |
| Init, 4.38.0-rc2 | 69,956, ok | | |
| Init, 4.35.0 | 65,371, ok | | version 2 |
| Init, 4.33.1 | 65,396, ok | | version 2 |
| `tests/olean/Fix.olean` | 140, ok | 137 (`leanexport Fix`) | the 3 others are internal `_flat_ctor` definitions |
| `tests/olean/SmallNoGmp.olean`, `SmallClosure.olean` | 18 each, ok | | Lean's own big numbers; a closure in the trailer |
| `tests/olean/Dup.tar.gz` (`Dup.C`, `Dup.D`) | 12, ok | | the duplicates Lean's import accepts, in both orders; with another theorem of the same name, an error |

The fixtures' big literals (2^64 - 1, 2^64) are checked by a theorem that adds across 64-bit digits; changing a digit
in the file makes it fail (in `SmallNoGmp`, across 32-bit digits).

## Measurements

Apple M1 Pro (10 cores, 16 GB), macOS, single-threaded, `/usr/bin/time -l` (user CPU time, peak resident memory). Lean
4.37.1 is the toolchain installed on this Mac, so `leanchecker --fresh` is measured on 4.37.1; for 4.38.0-rc1 the
`.olean` files were copied from the benchmark host and there is no 4.38 `leanchecker` on the Mac.

Best of two runs each. Both checkers check the module and everything it imports (Std includes Init).

| Target | Command | Declarations | Time (real / user) | Peak memory |
|---|---|---:|---:|---:|
| Init 4.37.1 | `leanchecker --fresh Init` | (not printed) | 44.91 s / 41.33 s | 0.60 GB |
| Init 4.37.1 | `lll olean Init` | 68,748 | 27.50 s / 26.80 s | 0.57 GB |
| Init 4.38.0-rc1 | `lll olean Init` | 69,956 | 29.50 s / 28.46 s | 0.61 GB |
| Init 4.38.0-rc1 | `lll export Init.ndjson` (reference) | 69,956 | 29.69 s / 28.89 s | 0.50 GB |
| Init 4.37.1 | `lll export Init.ndjson` (reference) | 62,454 | 26.97 s / 26.45 s | 0.47 GB |
| Std 4.37.1 | `leanchecker --fresh Std` | (not printed) | 71.73 s / 66.74 s | 0.96 GB |
| Std 4.37.1 | `lll olean Std` | 116,216 | 48.01 s / 46.16 s | 1.12 GB |
| Std 4.38.0-rc1 | `lll olean Std` | 117,797 | 49.05 s / 47.07 s | 1.14 GB |

On 4.37.1, `lll olean` is 1.6× faster than `leanchecker --fresh` on Init and 1.5× on Std (wall clock). Reading the
`.olean` files costs about as much as parsing the export: on 4.38 Init, `lll olean` and `lll export` take the same
time, and almost all of it is the kernel. Memory is the same as `leanchecker` on Init and 17 % higher on Std, because
lll keeps every module's file in memory and its own copy of the terms. The 4.37.1 `lll olean` run checks 6,294 more
declarations than the 4.37.1 export, which skips internal names (see Validation).

On Linux (i9-13900K, one P-core, Lean 4.38.0-rc2 Init), the same plain `rustc -O` build takes the same time either way:
18.90 s task-clock for `lll olean Init`, 19.03 s for `lll export` of the Init export. About 35 % of it is glibc's
allocator (`malloc`, `_int_malloc`, `_int_free`, `malloc_consolidate`), so plain-rustc numbers on Linux are
allocator-bound; the benchmark build (Bazel) is faster, and is the one to compare with `leanchecker`.

## What is missing

- **Other Lean versions**: 4.34 and 4.36 are not tested (4.33 and 4.35, version 2 like them, are). No Lean release
  writes big numbers without GMP or closures in a module, so those two are tested on files made from Lean 4.37.1's
  (`tests/olean/Small.lean` says how), not on files of such a build. Versions after 4.38 will need their changes added.
- **A theorem that Lean's import puts in place of an axiom** is not checked (see 5. above).
- **`LEAN_PATH`** must be set: lll does not look for Lean's own library the way `leanchecker` does (`lean
  --print-prefix`).
- **Memory**: terms are not shared across modules (each module's are shared within it, by the compactor). Sharing
  them by structure, as an export does, cost more time and memory than it saved (Init: 31.1 s and 1.12 GB against 29.4 s
  and 0.61 GB), so lll does not. With `-j N` each thread reads the files itself.
- Environment extensions are not read: lll checks the kernel declarations, as `leanchecker` does, nothing else.
