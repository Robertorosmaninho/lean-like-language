## What and why

<!-- What does this change, and why? -->

## Soundness

<!-- For kernel/machine changes: why can't this make lll accept something Lean rejects? Which tests (ok and neg) cover it? -->

## Performance

<!-- Before/after numbers and the command used, if relevant. -->

## Checklist

- [ ] Targets `development`
- [ ] `tests/run.sh` and `scripts/lint.sh` pass
- [ ] New behavior has a passing test and, where it applies, a test that must be rejected
- [ ] No external crates and no `unsafe` (the code must stay buildable by Rattle)
