#!/usr/bin/env bash
# Copyright 2026 Roberto Rosmaninho
# SPDX-License-Identifier: Apache-2.0
# The style checks CI runs: `scripts/lint.sh`. Formatting (rustfmt.toml), clippy with warnings as errors, and the
# rules that keep lll buildable by Rattle: no `unsafe` (-F unsafe_code), no external crates, and a license header on every source file.
set -u
cd "$(dirname "$0")/.."
fail=0
rustfmt --check --edition 2021 src/main.rs || { echo "run: rustfmt --edition 2021 src/main.rs"; fail=1; }
# Lints we do not follow: they would make the kernel's loops and tables harder to read, not more correct.
allow="while_let_loop type_complexity wrong_self_convention comparison_chain explicit_counter_loop map_entry
  only_used_in_recursion mem_replace_with_default match_like_matches_macro
  manual_is_multiple_of chunks_exact_to_as_chunks"  # these two ask for APIs newer than Rust 1.85 and Rattle's std;
# an older clippy does not know them, hence -A unknown_lints
# shellcheck disable=SC2046
clippy-driver --edition 2021 src/main.rs -o "${TMPDIR:-/tmp}/lll-clippy.$$" -F unsafe_code -D warnings -A unknown_lints \
  $(printf -- '-A clippy::%s ' $allow) || fail=1
rm -f "${TMPDIR:-/tmp}/lll-clippy.$$"
if grep -nE '^\s*(extern crate|use (serde|regex|rayon|libc)\b)' src/*.rs; then echo "no external crates"; fail=1; fi
for f in src/*.rt; do  # src/plain/ holds them without their contracts, for rustc
  python3 scripts/plain.py "$f" | cmp -s - "src/plain/$(basename "${f%.rt}").rs" || { echo "run: scripts/plain.py $f > src/plain/$(basename "${f%.rt}").rs"; fail=1; }
done
for f in src/*.rs src/*.rt specs/*.antt proofs/*.antt runtime/* scripts/* tests/run.sh .github/workflows/*.yml BUILD.bazel MODULE.bazel rustfmt.toml; do
  grep -q 'SPDX-License-Identifier: Apache-2.0' "$f" || { echo "$f: missing the SPDX license line"; fail=1; }
done
[ $fail = 0 ] && echo "lint ok"
exit $fail
