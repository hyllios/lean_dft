# memory: blueprint/src/chapters/qm_many_body.tex

## Purpose
LeanBlueprint chapter documenting the finite-mode many-body quantum mechanics library (`QM/ManyBody/**`): CAR algebra, number/particle-hole/mode-rotation operators, 1- and 2-RDMs, Coleman/Borland–Dennis/Klyachko representability, Slater and quasi-free Wick theorems, Marshall sign rule (K3), Lieb's Hubbard theorem milestones 1, 2, 3a (K1), optimal damping in Hartree–Fock, and continuum spinor/localization trials.

## Invariants & Conventions
- Every declaration listed in `docs/MAIN_RESULTS.md` under `QM.ManyBody` must appear in a `\lean{...}` macro here (enforced by `scripts/ci/check_main_results.py --strict`).
- All `\lean{...}` names must resolve to real compiled Lean declarations (`lake exe checkdecls`).
- Statements not yet signed off by Miguel carry `(Statement pending approval.)` per `docs/AGENTS.md` §5; proved items carry `\leanok`.

## Decisions & Reasons
- Added `\section{Lieb's theorem for the Hubbard model}` right after `\section{Bipartite spin systems}` (`thm:marshall`) covering `def:hubbard-model`, `thm:hubbard-spin-algebra`, `thm:lieb-attractive` (L1–L4, including `QM.ManyBody.hubbard_attractive_unique`), and `thm:hubbard-particle-hole` (P1–P4, including `QM.ManyBody.phDn_hubbardHamPH`).

## Pitfalls
- Do not break `\uses{...}` label references (`def:spin-fock`, `thm:car`, `thm:particle-hole`, `thm:marshall`, etc.) or introduce typos in `\lean{...}` declaration names.
