# memory: README.md

## Purpose
Top-level user documentation for `lean_dft`: repository map, folder tree, overview of Parts I–III, main results summary, build/CI commands, and open directions.

## Invariants & Conventions
- Declaration names listed under `## Main results` must match existing Lean declarations and stay aligned with `docs/MAIN_RESULTS.md`.
- Build commands stay synchronized with `scripts/ci/` and `lake exe cache get`.

## Decisions & Reasons
- Summarizes flagship Part I results including C4 Matsubara (`matsubaraGreen_sub_beta`, `tendsto_sum_matsubaraTransform`, `matsubaraTransform_eq_greenState`) and K1 Hubbard/Lieb milestones 1–3a (`hubbard_attractive_unique`, `phDn_hubbardHamPH`).

## Pitfalls
- Avoid renaming or inventing declaration names not present in the Lean library.
