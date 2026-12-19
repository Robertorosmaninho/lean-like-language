#!/usr/bin/env bash
# Copyright 2026 Roberto Rosmaninho
# SPDX-License-Identifier: Apache-2.0
# Runs the suite: usage `tests/run.sh LLL_PATH`. Positive tests must pass; negative tests must be rejected.
set -u
lll=${1:?usage: tests/run.sh LLL_PATH}
cd "$(dirname "$0")"
fail=0
check() { # expected(ok|error) description command...
  local want=$1 what=$2; shift 2
  if "$@" >/dev/null 2>&1; then got=ok; else got=error; fi
  if [ "$got" != "$want" ]; then echo "FAILED ($got, expected $want): $what"; fail=1; fi
}
check ok prelude "$lll" prelude
for f in core/ok/*.core; do check ok "$f" "$lll" core "$f"; done
for f in core/neg/*.core; do check error "$f" "$lll" core "$f"; done
for f in Example.lean big.lean; do check ok "$f" "$lll" check "$f"; done
check ok "big.lean (run)" "$lll" run big.lean
for f in neg/*.lean; do check error "$f" "$lll" check "$f"; done

# C backend: the native binary (runtime in debug mode, which reports leaks) must print the same as
# `lll run`. LLL_TEST_CFLAGS adds flags, for example -fsanitize=address,undefined.
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
for f in Example.lean big.lean c/*.lean; do
  if ! "$lll" run "$f" >"$tmp/want" 2>&1; then echo "FAILED (lll run): $f"; fail=1; continue; fi
  # shellcheck disable=SC2086
  if "$lll" c "$f" "$tmp/t.c" && ../scripts/lllc -DLLL_DEBUG ${LLL_TEST_CFLAGS:-} "$tmp/t.c" -o "$tmp/t" &&
     "$tmp/t" >"$tmp/got" 2>&1 && cmp -s "$tmp/want" "$tmp/got"; then :; else echo "FAILED (native): $f"; fail=1; fi
done
check error "neg/big_false.lean (c)" "$lll" c neg/big_false.lean "$tmp/n.c"
[ $fail = 0 ] && echo "all tests passed"
exit $fail
