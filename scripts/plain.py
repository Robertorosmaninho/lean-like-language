#!/usr/bin/env python3
# Copyright 2026 Roberto Rosmaninho
# SPDX-License-Identifier: Apache-2.0
"""Write a Rattle `.rt` file without its contracts, for rustc: `scripts/plain.py src/limbs.rt > src/plain/limbs.rs`.

The result goes through rustfmt.

Drops the lines that hold a `requires { .. }` or `ensures { .. }` clause, a `prove! { .. };` or `#[total]`.
`scripts/lint.sh` checks that each file in `src/plain/` is up to date.
"""
import re
import subprocess
import sys

CONTRACT = re.compile(r'^\s*(requires|ensures)\b.*\}\s*$|^\s*prove!\s*\{.*\};\s*$|^\s*#\[total\]\s*$')

src = sys.argv[1]
text = f'// Written by scripts/plain.py from {src}: edit that file instead.\n'
text += ''.join(line for line in open(src, encoding='utf-8') if not CONTRACT.match(line))
sys.stdout.write(subprocess.run(['rustfmt', '--edition', '2021', '--emit', 'stdout', '-q'], input=text, text=True,
                                capture_output=True, check=True).stdout)
