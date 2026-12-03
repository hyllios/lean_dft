# memory: tests/acceptance/CHECKS

## Purpose
Project check commands run by arena CI from the repo root after `lake build` (each must exit 0):
`check_hygiene.py --strict`, `check_layers.py`, `gen_module_index.py --check`,
`check_main_results.py --strict --list /dev/null`.

## Invariants & Conventions
- Pure Python (stdlib), fast; all pass on main 8364202. Lines starting with `#` are comments.

## Decisions & Reasons
- Left out `scripts/ci/check_axioms.sh` (imports all of ForMathlib/QM/DFT; slow on NFS-backed CI, and the
  arena `forbidden` gate plus build `sorry` detection already cover sorry/axiom), `check_generated.sh`
  (needs sympy) and `lake exe mk_all --check` (tool availability problems seen 2026-12-02).
- `--list /dev/null` avoids writing an untracked file into the repository.

## Pitfalls
- New modules require regenerating docs/MODULES.md, or the module-index check fails.
