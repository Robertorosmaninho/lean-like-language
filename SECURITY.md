# Security and soundness policy

For a proof checker, the most serious bug is a **soundness bug**: lll accepts a theorem that is false, or a
definition or proof that Lean's kernel would reject. We treat these as security issues.

Memory-safety bugs in lll itself should be impossible (Rattle proves the binary memory-safe), so a crash, hang or
out-of-bounds access is also worth a private report.

## How to report

Please report privately through GitHub's **"Report a vulnerability"** button in this repository's *Security* tab.
Include:

- the smallest `.lean` or `.core` file that reproduces it;
- the exact command and lll commit (`git rev-parse HEAD`);
- what Lean 4 does with the same file, if you checked.

We aim to acknowledge reports within a week, fix confirmed soundness bugs before anything else, and credit
reporters in the fix unless they prefer otherwise.

## Supported versions

lll is experimental; only the latest commit on `main` is supported.
