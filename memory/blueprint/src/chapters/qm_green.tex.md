# memory: blueprint/src/chapters/qm_green.tex

## Purpose
Blueprint chapter (`\label{chap:qm_green}`) documenting `QM.Green` definitions, theorems, and proofs: retarded/real-time Green's functions (C1), self-energy and moments (C2), Galitskii–Migdal, Koopmans, and quasiparticle poles (C3), representability and thermal uniqueness (C7), finite-dimensional Matsubara Green's functions (C4), and finite-grid variational functionals (C5).

## Invariants & Conventions
- Every `\lean{...}` name must exist in the compiled Lean environment (`lake exe checkdecls`).
- Every declaration listed in `docs/MAIN_RESULTS.md` must appear in a `\lean{...}` tag in `blueprint/src/**` (enforced by `scripts/ci/check_main_results.py --strict`).

## Decisions & Reasons
- Extended the Matsubara section (`thm:matsubara-lehmann`, `thm:matsubara-retarded`) to reference M1, M3, equal-time jump lemmas, frequency symmetries, CAR jump `-δ_ij`, and the single free-mode propagator sanity check.

## Pitfalls
- Keep `\lean{...}` names strictly synchronized with Lean declaration names; typos break `checkdecls` in CI.
