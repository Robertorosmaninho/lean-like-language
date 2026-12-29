<div align="center">

# lll

### A second kernel for Lean 4. Faster than the first.

**lll** re-checks Lean 4 proofs with its own type-checking kernel, written from scratch in Rust and compiled by
[Rattle](https://github.com/anthropics/rattle), which proves the whole binary free of memory errors and undefined
behavior. Give it any Lean environment and it returns Lean's verdict, 2× faster on real libraries and 11× faster on
the Lean Kernel Arena.

[![CI](https://github.com/Robertorosmaninho/lean-like-language/actions/workflows/ci.yml/badge.svg)](https://github.com/Robertorosmaninho/lean-like-language/actions/workflows/ci.yml)
![Lean Kernel Arena: 444/444](https://img.shields.io/badge/Lean%20Kernel%20Arena-444%2F444-2ea44f)
![proved memory-safe](https://img.shields.io/badge/proved-memory--safe-2ea44f)
![dependencies: 0](https://img.shields.io/badge/dependencies-0-blue)
[![License: Apache 2.0](https://img.shields.io/badge/license-Apache%202.0-blue)](LICENSE)

</div>

```console
$ lake env leanexport Mathlib | lll export /dev/stdin
ok: 707508 declarations checked
```

## Why a second kernel?

Every Lean proof, however it was found (by a person, a tactic or an AI), is only as trustworthy as the kernel that
checks it. A second kernel, written independently in another language, turns "trust Lean's kernel" into "trust
that two independent kernels made the same mistake". lll is that second kernel, and checking twice costs you less
than checking once:

- 📚 **All of Mathlib**, 707,508 declarations, re-checked 2× faster than Lean's `leanchecker`.
- ⚡ **2× faster** on Lean's standard library and on Anthropic's [VP ≠ VNP](https://github.com/anthropics/formal-math/tree/main/vp-vnp)
  formalization (719,880 declarations).
- 🔢 **The Lean proof of the Riemann hypothesis**, [compact edition](https://github.com/lsernau/grh-lean)
  (770,254 declarations with its part of Mathlib), re-checked independently in 873 s against Lean's 1,710 s, with
  the same three axioms.
- 🏟️ **444 of 444** on the [Lean Kernel Arena](https://arena.lean-lang.org), 11× faster than `leanchecker`,
  and never slower on any test. It also rejects the one bad test `leanchecker` accepts by design: a prelude whose
  `Nat.add` is not addition.
- 🧮 **Up to 79× faster on proofs by computation** (`decide`, kernel reduction): lll evaluates closed terms
  with a call-by-need machine where Lean substitutes.
- 🛡️ **Proved memory-safe.** Rattle proves the compiled binary free of memory errors and undefined behavior: no
  segfault, no buffer overflow, no use-after-free, by proof rather than by testing. No `unsafe`, no dependencies.
  Its big-number addition is proved correct too, for every input: the first of the kernel's functional proofs.

| Lean's own checker vs lll (same machine, one thread) | `leanchecker` | lll | |
|---|---:|---:|---:|
| All of Mathlib (Lean 4.33.1; [1.4× on 4.38.0-rc1](BENCHMARKS.md#re-checking-real-libraries)) | 956 s | **477 s** | 2.0× |
| Lean's `Init` + `Std` | 54.9 s | **27.6 s** | 2.0× |
| Anthropic's VP ≠ VNP | 986 s | **491 s** | 2.0× |
| The Riemann hypothesis, compact edition | 1,710 s | **873 s** | 2.0× |
| Lean Kernel Arena, 444 tests | 407 s, 443 right | **37 s, 444 right** | 11.1× |

CPU time on an Intel i9-13900K. Every number, how it was measured and how to
reproduce it: **[BENCHMARKS.md](BENCHMARKS.md)**.

## Try it

lll builds with a plain Rust compiler, in seconds, with no dependencies:

```sh
rustc --edition 2021 -O src/main.rs -o lll
```

Export a Lean environment with the `leanexport` of your Lean toolchain, then check it:

```sh
LEAN_PATH=$(lean --print-libdir) leanexport Init > init.ndjson    # Lean's Init and everything it depends on
lll export init.ndjson                                             # ok: 69956 declarations checked
lake env leanexport MyProject | lll export /dev/stdin              # your own project, without a file in between
lll export init.ndjson -j 8                                        # proofs on 8 threads
lll export init.ndjson --axioms Nat.add_comm                       # the axioms a theorem depends on
```

lll reads exports of Lean 4.33 to 4.38, tested up to 4.38.0-rc2. The proved binary is built with Bazel and Rattle on Linux x86-64:
`bazel build //:lll`, with Rattle cloned next to this repository.

## Why should you trust it?

A proof checker is only as good as its "no".

- **Lean's type theory, checked independently.** Universes, mutual and nested inductive types (lll generates their
  recursors itself and checks they match Lean's), the quotient, eta for functions and structures, proof
  irrelevance, K-like reduction, and Lean 4.38's inductive flags, checked rather than trusted.
- **Speed never comes from skipping work.** The call-by-need machine says "equal" only when both sides reduce to the
  same data and "different" only when proof irrelevance cannot make them equal; anything else goes to the full
  kernel. Native `Nat` arithmetic is used only for definitions certified to be the real operations.
- **Every rule has a test that must fail.** False theorems, ill-typed terms, tampered exports and the arena's bad
  tests must all be rejected, on every change, by [CI](.github/workflows/ci.yml).
- **Fuzzed against Lean's own checker.** Over 100,000 mutated exports, each checked by lll and by Lean's
  `leanchecker`. Each one that lll accepted and Lean rejected showed a bug, now fixed; what still differs is
  documented, by design. Native arithmetic is checked against Python's integers up to 40,000 bits.
- **A binary proved memory-safe**, end to end, by Rattle.

How all of this is tested, what it found, and what is not proven: **[VERIFICATION.md](VERIFICATION.md)**.

Found a way to make lll accept something false? That is the most valuable bug you can report: see
[SECURITY.md](SECURITY.md).

## Beyond the kernel

lll also has a small Lean front end (`lll check FILE.lean`: definitions by pattern matching, structural recursion,
`decide` and `rfl` proofs) and a native compiler (`lll c`, reference counting with in-place reuse, like Lean's).
They grow over time, but the focus is the kernel: for full Lean, use Lean to elaborate and lll to check.

## Contributing

Pull requests are welcome against `development`; read [CONTRIBUTING.md](CONTRIBUTING.md). The most valuable
contributions: a declaration lll rejects that Lean accepts (or the reverse), a workload where Lean is faster, and
new tests that must fail.

## License

[Apache License 2.0](LICENSE), the same license as Lean 4 and Rattle. Redistributions and derived works must keep
the notices in [NOTICE](NOTICE).

Copyright 2026 Roberto Rosmaninho.
