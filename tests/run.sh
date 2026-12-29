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

# Lean kernel exports (tests/export/Feat.lean says how feat.ndjson.gz is made): every declaration must check, and each
# tampered copy must be rejected.
gzip -dc export/feat.ndjson.gz >"$tmp/feat.ndjson"
check ok "export/feat" "$lll" export "$tmp/feat.ndjson"
check ok "export/feat (-j 3)" "$lll" export "$tmp/feat.ndjson" -j 3
same() { # description file: `-j 2` and `-j 5` give the verdict and message of one thread
  local j
  "$lll" export "$2" >"$tmp/out1" 2>&1
  for j in 2 5; do
    "$lll" export "$2" -j $j >"$tmp/outj" 2>&1
    cmp -s "$tmp/out1" "$tmp/outj" || { echo "FAILED (-j $j differs): $1"; fail=1; }
  done
}
same "export/feat" "$tmp/feat.ndjson"
# the axiom report, in the words of Lean's `#print axioms`, and the same with threads
want="ok: 751 declarations checked
'fib_ten' does not depend on any axioms
'propext' depends on axioms: [propext]
'Classical.choice' depends on axioms: [Classical.choice]"
for j in 1 3; do
  got=$("$lll" export "$tmp/feat.ndjson" -j $j --axioms fib_ten propext Classical.choice 2>&1)
  [ "$got" = "$want" ] || { echo "FAILED (-j $j): export/feat --axioms"; fail=1; }
done
check error "export/feat --axioms (unknown constant)" "$lll" export "$tmp/feat.ndjson" --axioms nope
tamper() { # sed-expression description
  sed "$1" "$tmp/feat.ndjson" >"$tmp/bad.ndjson"
  check error "export/feat ($2)" "$lll" export "$tmp/bad.ndjson"
  same "export/feat ($2)" "$tmp/bad.ndjson"
}
tamper 's/"natVal":"55"/"natVal":"56"/' "fib 10 = 56"
tamper '1s/"format":{"version":"[^"]*"}/"format":{"version":"9.9.9"}/' "unknown export format"
tamper '1d' "no meta line"
tamper '1h;3G' "second meta line"
tamper 's/"natVal":"125"/"natVal":"126"/' "1000 >>> 3 = 126"
tamper 's/"strVal":"hi"/"strVal":"ho"/' "string literal"
tamper 's/"k":true/"k":false/' "recursor without K"
tamper 's/"nfields":2/"nfields":3/' "recursor rule"
tamper 's/"levelParams":\[6\],"name":27,/"levelParams":[],"name":27,/' "definition with an undeclared universe"
tamper 's/"levelParams":\[6,32\],"name":433,/"levelParams":[6],"name":433,/' "theorem with an undeclared universe"
# what Lean's reader and replay refuse though lll would not need it: records with other keys, binder annotations,
# the redundant fields of inductive blocks and the names of the universes of recursors and quotients
tamper '9s/"binderInfo":"default"/"binderInfo":"sloppy"/' "unknown binderInfo"
tamper '9s/"binderInfo":"default",//' "binder without binderInfo"
tamper '3258s/"nondep":false/"nondep":false,"extra":0/' "unknown key"
tamper '51s/"induct":1,/"induct":2,/' "constructor of another type"
tamper '1468s/"kind":"ctor"/"kind":"lift"/' "quotient constant of another kind"
tamper 's/"in":6,"str":{"pre":0,"str":"u"}/"in":6,"str":{"pre":0,"str":"uu"}/' "universe of a recursor renamed"
tamper 's/"app":{"arg":1,"fn"/"app":{"arg":01,"fn"/' "number with a leading zero"
tamper 's/"app":{"arg":1,"fn"/"app":{"arg":4294967297,"fn"/' "term index past 32 bits"
tamper 's/"sort":1}/"sort":4294967297}/' "level index past 32 bits"
# an export may leave out a recursor (`Nat.rec`): as in Lean's replay, the kernel adds the one it generates
perl -pe 's/"recs":\[.*\],"types"/"recs":[],"types"/ if $. == 51' "$tmp/feat.ndjson" >"$tmp/norec.ndjson"
check ok "export/feat (Nat.rec left out)" "$lll" export "$tmp/norec.ndjson"
# a numeric name component past 64 bits is a name like any other
sed 's/"num":{"i":1007480251,/"num":{"i":18446744073709551617,/' "$tmp/feat.ndjson" >"$tmp/big.ndjson"
check ok "export/feat (name component past 64 bits)" "$lll" export "$tmp/big.ndjson"
# unsafe declarations (export/Unsafe.lean): accepted as unsafe; as safe ones, not (self-reference, negative occurrence)
gzip -dc export/unsafe.ndjson.gz >"$tmp/feat.ndjson"
check ok "export/unsafe" "$lll" export "$tmp/feat.ndjson"
tamper 's/"safety":"unsafe"/"safety":"safe"/g' "unsafe definitions taken as safe"
tamper 's/"isUnsafe":true/"isUnsafe":false/g' "unsafe inductive taken as safe"
# Lean 4.38 exports from the Lean Kernel Arena (arena/README.md)
for f in arena/good/*.ndjson.gz arena/bad/*.ndjson.gz; do
  gzip -dc "$f" >"$tmp/arena.ndjson"
  case $f in arena/good/*) want=ok ;; *) want=error ;; esac
  check $want "$f" "$lll" export "$tmp/arena.ndjson"
  same "$f" "$tmp/arena.ndjson"
done

# .olean files (tests/olean/Fix.lean and Small.lean say how they are made, with Lean 4.37.1): every constant must check, and
# each damaged copy must be an error (never a crash).
gzip -dc olean/Fix.olean.gz >"$tmp/Fix.olean"
for j in 1 3; do
  got=$("$lll" olean "$tmp/Fix.olean" -j $j 2>&1)
  [ "$got" = "ok: 140 declarations checked" ] || { echo "FAILED (-j $j): olean/Fix ($got)"; fail=1; }
done
check error "olean: unknown module" env LEAN_PATH="$tmp" "$lll" olean Nope.Fix
src=Fix
damage() { # description: copies $src.olean to bad.olean, then runs the remaining command on it
  local what=$1; shift
  cp "$tmp/$src.olean" "$tmp/bad.olean"
  "$@"
  check error "olean/$src ($what)" "$lll" olean "$tmp/bad.olean"
}
poke() { printf "$2" | dd of="$tmp/bad.olean" bs=1 seek="$1" conv=notrunc 2>/dev/null; } # offset, byte
damage "2^64 read as 2^65" poke 85792 '\002'
damage "not an .olean" poke 0 'x'
damage "unknown version" poke 5 '\011'
damage "data past the end of the file" poke 95 '\001'
cut_at() { head -c "$1" "$tmp/$src.olean" >"$tmp/bad.olean"; }
for n in 50 4096 85800 237786; do damage "cut at $n bytes" cut_at $n; done
damage "version 2: unframed" poke 5 '\002'
# Big numbers in Lean's own encoding (32-bit digits), as before 4.38 without GMP; closures, in the trailer.
for src in SmallNoGmp SmallClosure; do
  gzip -dc "olean/$src.olean.gz" >"$tmp/$src.olean"
  check ok "olean/$src" "$lll" olean "$tmp/$src.olean"
done
src=SmallNoGmp
damage "2^64 read as 2^65" poke 5040 '\002'
damage "negative" poke 5008 '\001'
damage "digits past the end of the file" poke 5023 '\177'
damage "GMP's flag" poke 6 '\001'
src=SmallClosure
cp "$tmp/SmallClosure.olean" "$tmp/v3.olean"
printf '\003' | dd of="$tmp/v3.olean" bs=1 seek=5 conv=notrunc 2>/dev/null
check ok "olean/SmallClosure (version 3, as Lean 4.33 to 4.36 with closures)" "$lll" olean "$tmp/v3.olean"
damage "closure offset not at a closure" poke 29308 '\020'
damage "closure offset out of the data" poke 29313 '\001'
damage "two closures" poke 29304 '\002'
damage "no library" poke 29316 '\000'
damage "library name past the end" poke 29328 '\005'
damage "a byte after the trailer" eval 'printf x >>"$tmp/bad.olean"'
for n in 29300 29310 29330; do damage "cut at $n bytes" cut_at $n; done
# The same constant in two modules (tests/olean/Dup): accepted where Lean accepts it, whichever comes first.
mkdir "$tmp/dup" "$tmp/dup/bad" "$tmp/dup/bad/Dup"
tar -xzf olean/Dup.tar.gz -C "$tmp/dup"
check ok "olean/Dup.C, Dup.D" env LEAN_PATH="$tmp/dup" "$lll" olean Dup.C Dup.D
for m in Base A C; do cp "$tmp/dup/Dup/$m.olean" "$tmp/dup/bad/Dup/"; done
cp "$tmp/dup/Dup/BadB.olean" "$tmp/dup/bad/Dup/B.olean"
check error "olean/Dup.C (two theorems \`same\` of different types)" env LEAN_PATH="$tmp/dup/bad" "$lll" olean Dup.C
# The .olean files of a Lean toolchain, when there is one: Init.Prelude, a module of the module system (three parts).
if lib=$(lean --print-libdir 2>/dev/null) && [ -f "$lib/Init/Prelude.olean" ]; then
  check ok "olean: Init.Prelude ($lib)" env LEAN_PATH="$lib" "$lll" olean Init.Prelude
else
  echo "skipped: olean Init.Prelude (no Lean toolchain on PATH)"
fi
# `lll run`: the programs of tests/run, compiled by Lean 4.37.1, must print what Lean prints (NAME.out: stdout and the
# exit code, NAME.err: stderr, both from `lean --run NAME.lean a "b c"`). lll then reads the compiled code of Init from the
# toolchain's .ir files, so this needs that toolchain (on PATH, or LLL_LEAN=path/to/lean).
lean=${LLL_LEAN:-lean}
if "$lean" --version 2>/dev/null | grep -q "version 4.37.1"; then
  lib=$("$lean" --print-libdir)
  for f in run/*.lean; do
    n=$(basename "$f" .lean)
    "$lean" -o "$tmp/$n.olean" "$f" >/dev/null 2>&1 || { echo "FAILED (lean -o): $f"; fail=1; continue; }
    (cd "$tmp" && LEAN_PATH="$lib:$tmp" "$lll" run "$n.olean" a "b c" >"$tmp/out" 2>"$tmp/err"; echo "exit $?" >>"$tmp/out")
    cmp -s "$tmp/out" "run/$n.out" || { echo "FAILED (lll run, stdout): $f"; fail=1; }
    if [ -f "run/$n.err" ]; then want="run/$n.err"; else want=/dev/null; fi
    cmp -s "$tmp/err" "$want" || { echo "FAILED (lll run, stderr): $f"; fail=1; }
  done
else
  echo "skipped: lll run tests/run/*.lean (no Lean 4.37.1 on PATH or in LLL_LEAN)"
fi
[ $fail = 0 ] && echo "all tests passed"
exit $fail
