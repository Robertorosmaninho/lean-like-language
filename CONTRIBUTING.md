# Contributing to lll

Thanks for helping! lll is an independent kernel for Lean 4 that aims to be faster than Lean's own and never accept
a false proof, so changes are judged on three things, in this order: **soundness**, **speed**, and **fairness of the
comparison with Lean**.

## Getting started

```sh
rustc --edition 2021 -O src/main.rs -o lll   # quick build with stock Rust
tests/run.sh "$PWD/lll"                      # must print "all tests passed"
scripts/lint.sh                              # rustfmt, clippy, no unsafe, license headers
scripts/arena.sh "$PWD/lll"                  # all of the Lean Kernel Arena (downloads its tests)
```

The C tests need GMP (`libgmp-dev` on Debian/Ubuntu, `brew install gmp` on macOS). The proved build
(`bazel build //:lll`) runs Rattle's proofs; maintainers run it on Linux x86-64 before merging.

## Ground rules

- **Soundness first.** A change to the kernel or to `machine.rs` must explain in a comment why it cannot make lll
  accept something Lean rejects, and must come with tests: one that has to pass in `tests/core/ok` or `tests/`, and
  one that has to fail in `tests/core/neg` or `tests/neg`.
- **Same work as Lean.** The elaborator produces the terms Lean 4.37 produces. A speed-up that skips checking work
  Lean does is not a speed-up; an optimization Lean lacks is welcome when it is correct.
- **Measure.** Performance changes include before/after numbers and the command that produced them. If something
  is slower than Lean, open an issue: we treat that as a bug.
- **Keep it Rattle-friendly.** lll must stay buildable by both `rustc` and Rattle: no external crates, and no
  `unsafe`. Code with contracts lives in `.rt` files (`src/limbs.rt`), with its specifications in `specs/` and its
  proofs in `proofs/`; after editing one, run `scripts/plain.py src/NAME.rt > src/plain/NAME.rs` for rustc.
- **Small, focused commits** with messages that say what changed and why.

## Branches and pull requests

- `development` is where work lands; `main` holds releases and moves only by a pull request from `development`.
- Both are protected: changes arrive only through pull requests, which need the CI to pass and the approval of the
  maintainer (see [CODEOWNERS](.github/CODEOWNERS)).

1. Fork, branch off `development`, make your change.
2. Run `tests/run.sh` and `scripts/lint.sh` (and, if you touched the runtime or codegen, `tests/run.sh` with
   `LLL_TEST_CFLAGS="-fsanitize=address,undefined"`).
3. Open the pull request against `development` and fill in the template.

### What the CI checks

| Job | What must hold |
|---|---|
| Style | `scripts/lint.sh`: rustfmt, clippy with warnings as errors, no `unsafe`, license headers |
| Tests (Linux, macOS) | unit tests; `tests/run.sh`; again with sanitizers on the generated C; again with overflow checks |
| Tests: arithmetic | `scripts/nat-diff.py`: thousands of `Nat` equations checked against Python's integers, false ones rejected |
| Lean Kernel Arena | every test of the latest [arena](https://arena.lean-lang.org) gets the expected verdict |
| Fuzzing | `scripts/fuzz.py`: mutants of every arena test, each checked by lll and by Lean's `leanchecker`; any disagreement, crash or hang fails (5 minutes per change, 50 every week) |
| Performance | `scripts/bench.sh` on the pull request and its base: no case may run 1 % more instructions (counted by valgrind, so the result does not depend on the machine's load) or take 10 % more memory |

A regression the change needs (a soundness fix, say) is accepted by labeling the pull request
`perf-regression-ok` and explaining it in the description.

## Reporting a soundness bug

If lll accepts a false theorem, please do **not** open a public issue: follow [SECURITY.md](SECURITY.md).

## License of contributions

lll is licensed under the Apache License 2.0. Unless you state otherwise, any contribution you submit is licensed
under the same terms (section 5 of the license). You keep the copyright on your contributions, and git history
credits you as their author.

Keep the existing copyright and SPDX lines at the top of each file, and the [NOTICE](NOTICE) file. A new source file
starts with an SPDX line and your own copyright line:

```
// Copyright 2026 Your Name
// SPDX-License-Identifier: Apache-2.0
```

By participating you agree to follow the [Code of Conduct](CODE_OF_CONDUCT.md).
