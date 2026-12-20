#!/usr/bin/env bash
# Copyright 2026 Roberto Rosmaninho
# SPDX-License-Identifier: Apache-2.0
# Runs the Lean Kernel Arena's tests (https://arena.lean-lang.org): usage `scripts/arena.sh LLL_PATH [DIR]`.
# DIR holds the unpacked https://arena.lean-lang.org/lean-arena-tests.tar.gz (fetched into a temporary directory
# when omitted). Prints each test whose outcome differs from the expected one, then the totals.
set -u
lll=$(cd "$(dirname "${1:?usage: scripts/arena.sh LLL_PATH [DIR]}")" && pwd)/$(basename "$1")
dir=${2:-}
if [ -z "$dir" ]; then
  dir=$(mktemp -d); trap 'rm -rf "$dir"' EXIT
  curl -fsSL https://arena.lean-lang.org/lean-arena-tests.tar.gz | tar xz -C "$dir" || exit 2
  [ -d "$dir/good" ] || dir=$(dirname "$(find "$dir" -type d -name good | head -1)")
fi
jobs=${ARENA_JOBS:-4}
export lll
one() { # file: prints `ok|FAIL expected got seconds test`
  local f=$1 want got t0 t1
  case $f in */good/*) want=accept ;; *) want=reject ;; esac
  t0=${EPOCHREALTIME:-$(date +%s)}
  timeout "${ARENA_TIMEOUT:-300}" "$lll" export "$f" >/dev/null 2>&1
  case $? in 0) got=accept ;; 1) got=reject ;; 124) got=timeout ;; *) got=crash ;; esac
  t1=${EPOCHREALTIME:-$(date +%s)}
  local name=${f#*/good/}; name=${name#*/bad/}
  printf '%s %s %s %.2f %s\n' "$([ $want = $got ] && echo ok || echo FAIL)" $want $got "$(echo "$t1 - $t0" | bc)" "${name%.ndjson}"
}
export -f one
find "$dir/good" "$dir/bad" -name '*.ndjson' | sort | xargs -P "$jobs" -I{} bash -c 'one "$1"' _ {} >"${TMPDIR:-/tmp}/arena.$$"
grep '^FAIL' "${TMPDIR:-/tmp}/arena.$$"
awk '{n++; if ($1 == "ok") k++} END {printf "%d tests, %d as expected, %d not\n", n, k, n - k; exit (n == k ? 0 : 1)}' "${TMPDIR:-/tmp}/arena.$$"
r=$?; rm -f "${TMPDIR:-/tmp}/arena.$$"; exit $r
