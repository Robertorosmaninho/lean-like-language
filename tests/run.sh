#!/usr/bin/env bash
# Roda a suíte: uso `tests/run.sh CAMINHO_DO_LLL`. Positivos precisam passar; negativos precisam ser rejeitados.
set -u
lll=${1:?uso: tests/run.sh CAMINHO_DO_LLL}
cd "$(dirname "$0")"
fail=0
check() { # esperado(ok|erro) descrição comando...
  local want=$1 what=$2; shift 2
  if "$@" >/dev/null 2>&1; then got=ok; else got=erro; fi
  if [ "$got" != "$want" ]; then echo "FALHOU ($got, esperava $want): $what"; fail=1; fi
}
check ok prelude "$lll" prelude
for f in core/ok/*.core; do check ok "$f" "$lll" core "$f"; done
for f in core/neg/*.core; do check erro "$f" "$lll" core "$f"; done
for f in Example.lean big.lean; do check ok "$f" "$lll" check "$f"; done
check ok "big.lean (run)" "$lll" run big.lean
for f in neg/*.lean; do check erro "$f" "$lll" check "$f"; done

# Backend C: o binário nativo (runtime em modo de depuração, que acusa vazamentos) tem de imprimir o mesmo que
# `lll run`. LLL_TEST_CFLAGS acrescenta flags, por exemplo -fsanitize=address,undefined.
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
for f in Example.lean big.lean c/*.lean; do
  if ! "$lll" run "$f" >"$tmp/want" 2>&1; then echo "FALHOU (lll run): $f"; fail=1; continue; fi
  # shellcheck disable=SC2086
  if "$lll" c "$f" "$tmp/t.c" && ../scripts/lllc -DLLL_DEBUG ${LLL_TEST_CFLAGS:-} "$tmp/t.c" -o "$tmp/t" &&
     "$tmp/t" >"$tmp/got" 2>&1 && cmp -s "$tmp/want" "$tmp/got"; then :; else echo "FALHOU (nativo): $f"; fail=1; fi
done
check erro "neg/big_false.lean (c)" "$lll" c neg/big_false.lean "$tmp/n.c"
[ $fail = 0 ] && echo "todos os testes passaram"
exit $fail
