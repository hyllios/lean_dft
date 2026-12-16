# memory: docs/MODULES.md

## Purpose
Auto-generated index of all `.lean` modules in `ForMathlib`, `QM`, and `DFT` with line counts and docstring titles (`/-! # Title`).

## Invariants & Conventions
- Never edit by hand; regenerate with `python3 scripts/ci/gen_module_index.py` after any change affecting module counts, titles, or line counts.
- Checked in CI and `tests/acceptance/CHECKS` via `python3 scripts/ci/gen_module_index.py --check`.

## Decisions & Reasons
- Keep this index generated exclusively by `scripts/ci/gen_module_index.py` rather than maintaining manual summaries, so module lists, titles, and line counts stay synchronized with `ForMathlib/`, `QM/` (including the five K1 `QM/ManyBody/Lattice` modules), and `DFT/`.

## Pitfalls
- Any edit to a `.lean` file that adds or removes even a single line (including docstring-only edits) or changes a module docstring title invalidates `docs/MODULES.md` and fails `gen_module_index.py --check`.
- Regenerated after updating `ForMathlib/Analysis/InnerProductSpace/BottomSpectrum.lean`'s Mathlib-only proof (line count updated; module path and title unchanged).
