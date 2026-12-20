#!/usr/bin/env bash
# Copyright 2026 Roberto Rosmaninho
# SPDX-License-Identifier: Apache-2.0
# Compares two outputs of scripts/bench.sh: usage `scripts/bench-compare.sh BASE.tsv HEAD.tsv`. Prints a Markdown
# table and fails when a case runs more than MAX_INSTR % more instructions (default 1) or takes more than MAX_MEM %
# more memory (default 10; peaks under 20 MB are noise and are not judged).
set -u
awk -F'\t' -v mi="${MAX_INSTR:-1}" -v mm="${MAX_MEM:-10}" '
  NR == FNR { bi[$1] = $2; bm[$1] = $3; next }
  FNR == 1 { print "| Case | Instructions | Δ | Peak memory | Δ |"; print "|---|---:|---:|---:|---:|" }
  {
    di = ($1 in bi) ? 100 * ($2 - bi[$1]) / bi[$1] : 0
    dm = ($1 in bm && bm[$1] > 0) ? 100 * ($3 - bm[$1]) / bm[$1] : 0
    flag = ""
    if (di > mi) { flag = " ❌"; bad = 1 }
    if (dm > mm && $3 > 20000) { flag = " ❌"; bad = 1 }
    if (di < -mi) flag = flag " 🚀"
    printf "| `%s`%s | %.1f M | %+.2f%% | %.1f MB | %+.1f%% |\n", $1, flag, $2 / 1e6, di, $3 / 1024, dm
  }
  END { exit bad }' "$1" "$2"
