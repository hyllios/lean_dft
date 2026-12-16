# memory: tests/test_layers.py

## Purpose
Stdlib `unittest` (pytest-compatible) regression suite for `scripts/ci/check_layers.py`.

## Invariants & Conventions
- All synthetic Lean fixtures are created inside `tempfile.TemporaryDirectory` instances and never touch the workspace.
- `TestCheckLayersCLI` invokes `scripts/ci/check_layers.py` via subprocess with `LAYERS_ROOT`, covering ordinary and `public` imports of `Physlib` and `QuantumInfo` in `ForMathlib`, `public import` without `module`, `PHYSLIB_ALPHA_ALLOWED` imports inside `ForMathlib` (rejected), positive fixtures across `ForMathlib`/`QM`/`DFT` and root `<lib>.lean` files, `--report-only`, and the live repository.
- `TestCheckLayersInProcess` loads `check_layers.py` via `importlib` (counted directly by Python coverage) and verifies `PHYSLIB_ALPHA_ALLOWED` exact membership, `parse_imports` modifier/comment/guillemet/EOF/header-termination edge cases, bare/modified/unlisted imports in `ForMathlib`, `QM`/`DFT` allowlist and `PhyslibAlpha` checks, library-order and root-file violations, folder cycles, and `main()` return codes.

## Decisions & Reasons
- Mirrors `tests/test_ci_audit.py` by pairing fast in-process calls with subprocess CLI checks so both `LAYERS_ROOT` execution and full line/branch coverage of `check_layers.py` are verified.

## Pitfalls
- If Miguel explicitly approves or removes a `PhyslibAlpha` exception in `scripts/ci/check_layers.py`, update `EXPECTED_PHYSLIB_ALPHA_ALLOWED` in lockstep.
