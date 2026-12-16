# memory: docs/AGENTS.md

## Purpose
Contributor and agent rules for `lean_dft`: deduplication, work locks, strict library layering (`ForMathlib ← QM ← DFT`), enforcing CI rigor gates, statement approval policy, naming, Lean/Physlib version bumps, and commit conventions.

## Invariants & Conventions
- The CI gate table in §3 must stay synchronized with `.github/workflows/blueprint.yml` and `scripts/ci/`.
- Section 2's import table must match `ALLOWED_IMPORT_ROOTS` and `PHYSLIB_ALPHA_ALLOWED` in `scripts/ci/check_layers.py` (`ForMathlib` restricted to `ForMathlib` and `Mathlib`; `QuantumInfo` and `PHYSLIB_ALPHA_ALLOWED` allowed only in `QM`/`DFT`; ordinary and `public`/`meta`/`import all` headers checked).
- The axiom-audit and hygiene bullet documents the three allowed axioms (`propext`, `Classical.choice`, `Quot.sound`), coverage of `private`/`module`-private/internal project-owned constants, and rejection of bare and modified `axiom` declarations.

## Decisions & Reasons
- Keeps the exact list of `axiom` declaration modifiers aligned with `scripts/ci/check_hygiene.py` and Lean 4.36's `declModifiers` parser.

## Pitfalls
- Do not duplicate or diverge from `scripts/ci/check_layers.py`'s `PHYSLIB_ALPHA_ALLOWED` list here; reference the script directly.
