#!/usr/bin/env bash
# Compila o lll com o Rattle sem provas (rápido, para desenvolver). O build de verdade, com provas, é o do Bazel:
# `bazel build //:lll`. Uso: scripts/build-unproved.sh [-O3]; precisa de RATTLE_LIB (bazel-bin/external/rattle+/library).
set -euo pipefail
cd "$(dirname "$0")/.."
R=${RATTLE_LIB:?defina RATTLE_LIB}
RATTLE=${RATTLE:-$HOME/rattle/rattle/build/rattle}
libs=(); for c in core os access heap global alloc std; do libs+=("$c=$R/$c/$c.rti"); done
opt=(); out=out/lll-unproved
if [ "${1:-}" = "-O3" ]; then opt=(-O3); out=out/lll-unproved-O3; fi
mkdir -p out
exec "$RATTLE" build --unproved "${opt[@]}" --crate-name lll --output "$out" \
  --library-crates core,os,access,heap,global,alloc,std "${libs[@]}" lll=src/main.rs,core,std
