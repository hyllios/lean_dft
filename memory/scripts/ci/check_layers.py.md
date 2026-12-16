# memory: scripts/ci/check_layers.py

## Purpose
Pure-Python (stdlib-only) layering and external-dependency checker for `ForMathlib/`, `QM/`, and `DFT/` (plus optional root files `ForMathlib.lean`, `QM.lean`, `DFT.lean`) under the repo root or `LAYERS_ROOT`. Exposes `LIBS`, `PHYSLIB_ALPHA_ALLOWED`, `ALLOWED_IMPORT_ROOTS`, `parse_imports`, `check_root`, and `main`.

## Invariants & Conventions
- Library order: `ForMathlib <- QM <- DFT` (importing a later local library emits a `library order:` error in `library_errors`).
- External dependencies (`ALLOWED_IMPORT_ROOTS`):
  - `ForMathlib`: only `ForMathlib` and `Mathlib`. Never `Physlib`, `QuantumInfo`, `PhyslibAlpha` (even entries in `PHYSLIB_ALPHA_ALLOWED`), or any unlisted root.
  - `QM`: `ForMathlib`, `QM`, `Mathlib`, `Physlib`, `QuantumInfo`, plus exact matches in `PHYSLIB_ALPHA_ALLOWED`.
  - `DFT`: `ForMathlib`, `QM`, `DFT`, `Mathlib`, `Physlib`, `QuantumInfo`, plus exact matches in `PHYSLIB_ALPHA_ALLOWED`.
- `PHYSLIB_ALPHA_ALLOWED` holds only Miguel-approved modules; never alter it without explicit approval.
- `parse_imports` parses the Lean 4.36 module header: optional `module`, optional `prelude` (only after `module` when both are present), then zero or more `[public] [meta] import [all] <ident>` directives, stopping at the first non-header token (including `public def`, `meta def`, `public meta theorem`, or EOF).
- Whitespace, `--` line comments, and nested `/- ... -/` block comments are skipped between header tokens (including adjacent to tokens such as `Foo--bar` or `public/-c-/import`).
- Guillemet-escaped identifiers are split on unescaped `.` only; segments containing `.` or whitespace stay wrapped in `«...»` so `«Mathlib.Spoof»` cannot spoof top-level root `Mathlib`, and `«PhyslibAlpha.Mathematics...»` cannot match `PHYSLIB_ALPHA_ALLOWED`. Escaped keywords (`«module»`, `«all»`) are not matched as keywords.
- Root files `<lib>.lean` (when present) are checked for library-order and external-dependency rules without being counted in `n_modules` or added to the folder DAG.
- Folder DAG uses deterministic Tarjan SCC (sorted directory traversal, edges, and witnesses).
- Summary line prints `layering: <n> modules, <c> folder cycle(s), <l> library-order violation(s), <e> external-dependency violation(s)`. Exits `1` on any violation unless `--report-only`.
- Guard `if __name__ == '__main__': sys.exit(main())` keeps the module importable for in-process unit tests and coverage.

## Decisions & Reasons
- Uses an explicit fail-closed allowlist (`ALLOWED_IMPORT_ROOTS`) rather than a `Physlib`-only denylist so `ForMathlib` stays strictly limited to `ForMathlib` and `Mathlib` (matching `docs/ARCHITECTURE.md` and `docs/AGENTS.md`) and cannot silently pull in `QuantumInfo`, `checkdecls`, or future non-math packages.
- Checks `lib == 'ForMathlib'` before the `PHYSLIB_ALPHA_ALLOWED` branch so approved `PhyslibAlpha` exceptions remain scoped to `QM` and `DFT`.

## Pitfalls
- Must stay pure Python stdlib because `tests/acceptance/CHECKS` specifies stdlib-only scripts.
- Do not strip `«»` before splitting on `.` (would let `«Mathlib.Evil»` pass as `Mathlib`).
- Do not require a leading `module` keyword before `public import` because synthetic fixtures may omit `module` on a single-line import test.
