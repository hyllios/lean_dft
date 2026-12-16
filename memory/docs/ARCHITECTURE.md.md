# memory: docs/ARCHITECTURE.md

## Purpose
Architectural overview of `lean_dft`: the three strictly layered Lean libraries (`ForMathlib ← QM ← DFT`), allowed import roots, `PhyslibAlpha` exception policy, namespace conventions, per-library folder maps and dependency order, placement guidance for new files, and CI check table.

## Invariants & Conventions
- Keep the library import table and `PhyslibAlpha` paragraph synchronized with `ALLOWED_IMPORT_ROOTS` and `PHYSLIB_ALPHA_ALLOWED` in `scripts/ci/check_layers.py` (without duplicating the individual `PHYSLIB_ALPHA_ALLOWED` entries here).
- `ForMathlib` may import only `ForMathlib` and `Mathlib`; `PHYSLIB_ALPHA_ALLOWED` exceptions apply only to `QM` and `DFT`.
- `QM` and `DFT` may import `Mathlib`, `Physlib`, and `QuantumInfo` (shipped in the pinned `Physlib` package) in addition to permitted local libraries and `PHYSLIB_ALPHA_ALLOWED`.
- Keep the CI checks table aligned with `.github/workflows/blueprint.yml` and `docs/AGENTS.md`.

## Decisions & Reasons
- Removed the stale two-item parenthetical summary of `PHYSLIB_ALPHA_ALLOWED` in favor of referencing `scripts/ci/check_layers.py` directly so the doc does not drift from the four-entry allowlist.

## Pitfalls
- Do not forget to mention `QuantumInfo` as a reviewed library from the pinned `Physlib` package when editing the `QM` row; `QM/Finite` and `QM/Spin` import it directly.
