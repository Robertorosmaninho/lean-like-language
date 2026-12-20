#!/usr/bin/env bash
# Copyright 2026 Roberto Rosmaninho
# SPDX-License-Identifier: Apache-2.0
# Measures lll on a fixed set of checks: usage `scripts/bench.sh LLL_PATH ARENA_DIR > OUT.tsv`.
# ARENA_DIR is the unpacked Lean Kernel Arena (see scripts/arena.sh). Prints `case instructions peak_kb`, where
# instructions come from valgrind (deterministic, unlike time on a shared CI machine) and peak_kb from GNU time.
# Each check must also give its expected verdict.
set -u
lll=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
arena=$(cd "${2:?usage: scripts/bench.sh LLL_PATH ARENA_DIR}" && pwd)
cd "$(dirname "$0")/../tests"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
gzip -dc export/feat.ndjson.gz >"$tmp/feat.ndjson"
cases=(
  "prelude|prelude"
  "check Example.lean|Example.lean"
  "check big.lean|big.lean"
  "export $tmp/feat.ndjson|feat-export"
)
for t in beta-ladder church-numerals folded-constant-first gf3-matrix-product grind-field-kernel-cancel let-ladder \
  loop-unfolded-once magma-list-deep-n21 magma-list-pair-n7 magma-string-n4; do
  cases+=("export $arena/good/perf/$t.ndjson|perf/$t")
done
fail=0
for c in "${cases[@]}"; do
  args=${c%|*} name=${c#*|}
  # shellcheck disable=SC2086
  ir=$(valgrind --tool=cachegrind --cache-sim=no --cachegrind-out-file=/dev/null "$lll" $args 2>&1 >/dev/null |
    awk '/I *refs:/ {gsub(",", "", $NF); print $NF}')
  # shellcheck disable=SC2086
  kb=$(/usr/bin/time -f %M "$lll" $args 2>&1 >/dev/null | tail -1)
  if [ -z "$ir" ] || ! "$lll" $args >/dev/null 2>&1; then echo "FAILED: $name" >&2; fail=1; continue; fi
  printf '%s\t%s\t%s\n' "$name" "$ir" "$kb"
done
exit $fail
