# memory: README.md

## Purpose
Top-level user documentation for `lean_dft`: repository map, folder tree, overview of Parts I–III, main results summary, build/CI commands, and open directions.

## Invariants & Conventions
- Declaration names listed under `## Main results` must match existing Lean declarations and stay aligned with `docs/MAIN_RESULTS.md`.
- Build commands stay synchronized with `scripts/ci/` and `lake exe cache get`.

## Decisions & Reasons
- Added a one-line summary of the C4 Matsubara results (`matsubaraGreen_sub_beta`, `tendsto_sum_matsubaraTransform`, `matsubaraTransform_eq_greenState`) under Part I.

## Pitfalls
- Avoid renaming or inventing declaration names not present in the Lean library.
