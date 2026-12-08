# memory: docs/MAIN_RESULTS.md

## Purpose
Curated index of flagship Lean declarations across `ForMathlib`, `QM`, and `DFT`, including the C4 Matsubara entries and the K1 Hubbard/Lieb entries (`QM.ManyBody.hubbard_attractive_unique`, `QM.ManyBody.phDn_hubbardHamPH`).

## Invariants & Conventions
- Every listed declaration must exist in the compiled Lean environment (`lake exe checkdecls`) and appear inside a `\lean{...}` tag in `blueprint/src/chapters/` (`scripts/ci/check_main_results.py --strict`).

## Decisions & Reasons
- Added `QM.ManyBody.hubbard_attractive_unique` and `QM.ManyBody.phDn_hubbardHamPH` directly below `QM.ManyBody.marshall_spin_half` as required by `SPEC.md` §8 so both flagship K1 milestones are tracked in CI and linked to `blueprint/src/chapters/qm_many_body.tex`.

## Pitfalls
- Adding a declaration here without a matching `\lean{...}` entry in the blueprint fails `check_main_results.py --strict`.
