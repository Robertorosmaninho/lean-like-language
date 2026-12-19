# Contributing to lll

Thanks for helping! lll aims to be a faster Lean 4 checker that never accepts a false proof, so changes are judged
on three things, in this order: **soundness**, **speed**, and **fairness of the comparison with Lean**.

## Getting started

```sh
rustc --edition 2021 -O src/main.rs -o lll   # quick build with stock Rust
tests/run.sh "$PWD/lll"                      # must print "all tests passed"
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
  `unsafe`.
- **Small, focused commits** with messages that say what changed and why.

## Pull requests

1. Fork, create a branch, make your change.
2. Run `tests/run.sh` (and, if you touched the runtime or codegen, also with
   `LLL_TEST_CFLAGS="-fsanitize=address,undefined"`).
3. Open the pull request and fill in the template.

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
