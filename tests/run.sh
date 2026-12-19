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
[ $fail = 0 ] && echo "todos os testes passaram"
exit $fail
