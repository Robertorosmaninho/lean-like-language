#!/usr/bin/env bash
# Copyright 2026 Roberto Rosmaninho
# SPDX-License-Identifier: Apache-2.0
# Builds lll with Rattle without proofs (fast, for development). The real build, with proofs, is the Bazel one:
# `bazel build //:lll`. Usage: scripts/build-unproved.sh [-O3]; requires RATTLE_LIB (bazel-bin/external/rattle+/library).
set -euo pipefail
cd "$(dirname "$0")/.."
R=${RATTLE_LIB:?set RATTLE_LIB}
RATTLE=${RATTLE:-$HOME/rattle/rattle/build/rattle}
libs=(); for c in core os access heap global alloc std; do libs+=("$c=$R/$c/$c.rti"); done
opt=(); out=out/lll-unproved
if [ "${1:-}" = "-O3" ]; then opt=(-O3); out=out/lll-unproved-O3; fi
mkdir -p out
exec "$RATTLE" build --unproved "${opt[@]}" --crate-name lll --output "$out" \
  --library-crates core,os,access,heap,global,alloc,std "${libs[@]}" lll=src/main.rs,core,std
