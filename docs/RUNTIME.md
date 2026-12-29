# Running Lean programs from their `.olean` files

`lll run` runs the `main` of a compiled Lean module with no Lean binary: it reads the IR that Lean's compiler stores
next to the declarations, and interprets it with reference counting, as Lean's own runtime does.

```
lean -o Hello.olean Hello.lean                         # Lean 4.37.1, once
LEAN_PATH=$(lean --print-libdir):. lll run Hello.olean a "b c"
lll run --primitives Hello.olean                       # the primitives the program can reach, + or - each
lll run --ir Hello.olean main                          # the IR of some declarations, as lll decoded it
```

The program sees its arguments as `main`'s `List String`; the exit code is `main`'s `UInt32`, else 0; an uncaught
`IO` error prints `uncaught exception: …` to stderr and exits with 1, as Lean does. `lll run FILE.lean` is unchanged:
it runs a file of lll's own language.

The code: `src/oleanir.rs` (finds and decodes the IR, a child of the `.olean` reader `src/olean.rs`),
`src/leanrt.rs` (the heap, the interpreter), `src/leanprim.rs` (the `@[extern]` primitives, in Rust). All of it is
plain safe Rust with no dependencies, so the proved Bazel build can take it in.

## Where the IR is (Lean 4.37.1)

Lean's compiler keeps one `Lean.IR.Decl` per compiled declaration in the environment extension `Lean.IR.declMapExt`;
the module's entries for it are an array of `Decl`, sorted by name, in `ModuleData.entries` (field 4: an array of
pairs, extension name and its entries). `[init]` declarations are the entries of `Lean.regularInitAttr`, pairs of
the declaration and its initialising `IO` action.

- A module outside the module system (a user's `Hello.lean`) keeps its full IR in its `.olean`.
- A module of the module system (all of `Init`, `Std`, `Lean` in 4.37) has only opaque stubs in its `.olean`; its IR
  is in `M.ir`, a compacted region of two parts, `M.ir.sig` then `M.ir`, whose `ModuleData` copies the header
  (imports). lll reads `.ir.sig` + `.ir` when they exist and never the `.olean`: the IR of all 2,654 modules of
  `Lean` is 450 MB, their `.olean` files 1.4 GB.

Modules load depth first, imports before importers, as Lean orders them; the first module that declares a name
wins. Declarations are decoded lazily, the first time they are called, and indexed by the hash Lean keeps in each
`Name` object (so loading the IR of `Lean` takes 0.4 s).

### Encoding

The IR types are ordinary inductives, stored as Lean stores any object (see `OLEAN.md`): constructor tags in
declaration order, nullary constructors of types with fields as boxed scalars (`(n << 1) | 1`), single-field
structures unboxed (`VarId`, `JoinPointId` are bare `Nat`).

| type | constructors, by tag |
|---|---|
| `Decl` | `fdecl f xs ty body info`, `extern f xs ty ext` |
| `IRType` | `float u8 u16 u32 u64 usize erased object tobject float32 struct union tagged void` |
| `Expr` | `ctor reset reuse proj uproj sproj fap pap ap box unbox lit isShared` |
| `FnBody` | `vdecl jdecl set setTag uset sset inc dec del case ret jmp unreachable` |
| `Arg` | `var x`, `erased` (boxed 1) |
| `LitVal` | `num n`, `str s` |

4.37 IR inlines reset/reuse: a `case` on `isShared` with `proj`, `dec`, and a jump with `◾` arguments; an object
may be reused for a constructor of another shape of the same allocation size, so `set`/`sset` may grow an object.
`del ◾` happens and does nothing.

### Calling conventions in 4.37

- `IO α` and `EIO ε α` return `EST.Out`: tag 0 `ok a`, tag 1 `error e`. The world is a `void` parameter (box 0).
- `BaseIO α` and `ST σ α` return `a` itself, with no wrapper.
- Scalars (`UInt8` … `Float`) are unboxed in IR parameters and returns, boxed in objects and closures.

## The runtime

- **Heap**: a vector of cells (reference count, object), freed cells reused; a value is a word, odd for a boxed
  scalar, `index << 1` for an object. Constructor field vectors are pooled by size. `dec` frees with a work list, so
  long lists free without recursion.
- **Objects**: constructors (objects then scalar words), closures, arrays, byte arrays, strings, `Nat` and `Int` big
  numbers (`src/nat.rs`), thunks, `ST` refs, tasks, file handles.
- **Interpreter**: a value stack with one frame per call; arguments are written straight into the callee's frame;
  tail calls (`let x := f ys; ret x`, and `jmp`) reuse the frame; `apply` follows `lean_apply` (under, exact and over
  application; an exclusive closure is extended in place). Nullary declarations are computed once and kept, as Lean's
  `_closed` constants are; `[init]` ones run their initialiser.
- **Depth**: 1,250,000 nested calls, then a clean `stack overflow` error (`lean --run` crashes between 1 and 3 million).
- **Errors** name the functions that were running (`in f`, innermost first, 12 at most).

### Primitives

`lll run --primitives M` lists every `@[extern]` declaration `M` can reach and whether lll has it. Init 4.37.1
declares 692; lll implements 609 (88 %). A program that imports `Lean` reaches 1,050, of which 610.

| family | covered | missing |
|---|---|---|
| `Nat`, `Int` | arithmetic, division, `gcd`, bitwise, shifts, `pow`, `log2`, comparisons | `divExact`, `extendedGcd`, `powMod`, `trailingZeros`, 2 of `Int` |
| `UInt8..64`, `USize`, `Int8..64`, `ISize` | all 33 operations each, conversions, as `lean.h` (division by 0 is 0) | `Bool.toUIntN`, `Bool.toIntN` |
| `Float` | 57 operations, `toString` as Lean prints it, `frExp`, `scaleB` | `fma`, `minimum`/`maximum` (and `Float32`'s) |
| `FloatArray` | none | all 14 |
| `String`, `Substring`, `Char` | all of `Init` that is `@[extern]`: positions, iterators, `Internal.*`, hashing | |
| `Array`, `ByteArray` | all, in place when exclusive | |
| `Thunk`, `Task`, `IO.Promise` | thunks; tasks run when spawned, on one thread | `IO.Promise`, `IO.waitAny` |
| `ST.Ref` | all | |
| `IO` | stdout, stderr, stdin as streams; `Handle` (open, read, getLine, write, flush); clock; env; exit; `removeFile`, `createDir` | `Process.spawn` and children, most of `IO.FS` (rename, temp files, locks, `readDir`, `metadata`), `appPath`, current dir |
| misc | `panic`, `dbgTrace`, `mixHash`, `ptrAddrUnsafe`, `Runtime.mark*`, platform, version, `Lean.Name.beq` | `ShareCommon`, `timeit`, `allocprof` |

Shortcuts, marked `shortcut:` in the code: tasks run synchronously when spawned; `IO.getRandomBytes` is not
cryptographic.

## Tests

`tests/run/*.lean` are compared with `lean --run` byte for byte (stdout, stderr, exit code), by `tests/run.sh` when
the `lean` on the path is 4.37.1 (CI has none and skips them): pure functions and big `Nat` (`Basics`), structures,
inductives, arrays, lists, `HashMap`, `Except` (`Data`), arguments, exit code, stderr (`Effects`), fixed-width and
`Float` (`Scalars`), strings (`Strings`), a million-deep non-tail and tail recursion (`TailRec`), an uncaught error
(`Uncaught`), and a program that imports `Lean`: `Json`, `Name`, `Format` (`LeanLib`).

## Speed

M1 Pro, best of 3, wall time and maximum RSS. `lean --run` elaborates the file before it interprets it, so part of
its time is not the program's; the compiled binary is `lean -c` + `leanc -O3`.

| program (`tests/run/bench`) | `lll run` | `lean --run` | compiled |
|---|---|---|---|
| `Hello` | 0.06 s, 30 MB | 0.22 s, 234 MB | 0.00 s, 3 MB |
| `Fib 32` (naive, `Nat`) | 0.94 s, 31 MB | 1.55 s, 239 MB | 0.01 s, 3 MB |
| `NatLoop 10000000` (sum loop) | 1.44 s, 30 MB | 1.95 s, 239 MB | 0.06 s, 3 MB |
| `Tree 20` (binary trees, allocation) | 0.90 s, 135 MB | 2.01 s, 278 MB | 0.06 s, 35 MB |
| `ArraySort 300000` (`qsort`) | 1.28 s, 33 MB | 1.99 s, 244 MB | 0.05 s, 6 MB |
| `HashMapStr 200000` (`Std.HashMap String Nat`) | 0.38 s, 81 MB | 0.58 s, 293 MB | 0.02 s, 4 MB |
| `BigNat 20000` (factorial, `toString`) | 1.33 s, 40 MB | 1.96 s, 242 MB | 1.73 s, 7 MB |

lll is faster than `lean --run` on all of them, also after taking away the 0.2 s `lean --run` spends before
`main` (`Hello`), and uses less memory. `LeanLib`, which imports `Lean`: 0.39 s, `lean --run` 0.9 s. A compiled binary is 20 to 80 times faster than
either interpreter, except on big numbers, where lll's division by one limb (Möller–Granlund, with the last divisor's
reciprocal kept) beats GMP's `toString` path as Lean calls it.

## Stage 2: Lean's frontend on this runtime

The goal: `lll lean FILE.lean [-o FILE.olean]`, which runs `Lean.Elab.Frontend` (what `lean FILE` runs) on this
runtime, with no Lean binary, and writes the `.olean` Lean would write. The IR of the whole frontend is in
`Lean/**/*.ir` already, and `lll run` loads it in 0.4 s. What is missing, by what it takes:

1. **`@[export]` targets** (small). Many of the 440 missing primitives of `Lean` are not C: they are Lean functions
   declared `@[extern "lean_whnf"] opaque whnf` and defined elsewhere with `@[export lean_whnf]` (`Meta.whnf`,
   `inferType`, `isExprDefEqAux`, `simp`, `instantiateMVars`, `Environment.addDeclCheck`, …). Resolve an extern's
   symbol through the `exportAttr` entries of the loaded modules; about 60 primitives.
2. **The C++ of Lean's runtime that the frontend calls** (medium). `Expr`: `instantiate*`, `abstract*`,
   `hasLooseBVar`, `liftLooseBVars`, `lowerLooseBVars`, `replaceImpl`, `findImpl?`, `equal`, `eqv`, `lt`,
   `quickLt`, `mkData`, `mkAppData`; `Level.mkData`, `Level.beq`; `instantiateLevelParams`; `Literal.natHash`;
   `FloatArray`; `IO.Promise`; mutexes and condition variables (no-ops on one thread); the `IO.FS` and
   `IO.Process` calls `lean FILE` makes. Each is a few dozen lines over the runtime's objects; the hashes must equal
   Lean's, because they are stored in `.olean` files.
3. **The kernel** (medium). `Kernel.Environment.addDeclCore`, `Kernel.check`, `Kernel.isDefEq`, `Kernel.whnf` are
   Lean's C++ kernel. lll is a kernel: these become a translation from runtime `Expr` objects to lll's terms and back
   (`src/olean.rs` already translates the `.olean` form), then lll's checker.
4. **Importing** (medium). `importModules` reads `.olean` files with `readModuleData` (C++: maps the compacted
   region). lll must turn the regions into runtime objects: either copy them into the heap, or (faster, the real fix)
   let the heap refer to read-only file data so imported objects cost nothing until touched, as Lean's mmap does.
5. **Writing `.olean`** (medium). `saveModuleData` compacts the `ModuleData` object graph: object order, sharing,
   alignment and the base address are Lean's (`src/runtime/compact.cpp`); byte-identical output is likely within
   reach, since compaction is deterministic. Until it is, the oracle is `lll olean` on both files (same
   declarations) and Lean's `leanchecker`.
6. **Initialisation** (unknown size, the real risk). Lean's frontend starts by running thousands of
   `builtin_initialize` actions (attributes, parsers, elaborators); in the `lean` binary they are native. Here they
   are interpreted at every start.

Order of work: `#eval 1+1` in a small file, then a file with `def`/`theorem`/`structure`/`inductive`, then one
module of `Init`, then all of `Init` and `Std` compared declaration by declaration, then a slice of Mathlib on the
benchmark host. Estimate: items 1–5 are one to two weeks of focused work; item 6 and the debugging of the whole
frontend on a new runtime are the part that cannot be estimated well before the first small file elaborates.

**Speed (stage 3).** The `lean` binary runs its frontend as native code; this interpreter is 20 to 80 times slower
than native code on the benchmarks above. Interpreting the frontend will not beat `lean`. The plan that can: compile
the frontend's IR ahead of time to plain safe Rust (as Lean compiles it to C), built into `lll`, so the proved build
covers it, with the interpreter kept for user code and as the oracle for the generated code.
