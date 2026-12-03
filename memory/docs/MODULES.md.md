# memory: docs/MODULES.md

## Purpose
Auto-generated index of all `.lean` modules in `ForMathlib`, `QM`, and `DFT` with line counts and docstring titles (`/-! # Title`).

## Invariants & Conventions
- Never edit by hand; regenerate with `python3 scripts/ci/gen_module_index.py` after any change affecting module counts, titles, or line counts.
- Checked in CI and `tests/acceptance/CHECKS` via `python3 scripts/ci/gen_module_index.py --check`.

## Decisions & Reasons
- Regenerated to reflect updated line counts in `QM/Finite/Matsubara.lean` and `QM/Green/Matsubara.lean`.

## Pitfalls
- Editing any `.lean` file without re-running `gen_module_index.py` fails `gen_module_index.py --check`.
