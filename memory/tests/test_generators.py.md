# memory: tests/test_generators.py

## Purpose
Regression test suite verifying that `scripts/gen/gen_hubbard_sym_lean.py`, `scripts/gen/gen_frustrated_square_lean.py` (full and `--only`), and `scripts/ci/check_generated.sh` reproduce `DFT/Lattice/Spin/HubbardCertificates.lean` and `DFT/Lattice/Bridge/FrustratedSquareCertificates.lean` byte-for-byte with the renamed folder-following namespaces and `open` directives.

## Invariants & Conventions
- Uses stdlib `unittest` (also pytest-compatible) and invokes generators via `sys.executable` so it runs cleanly in whatever Python environment has `sympy`.
- Always runs `gen_hubbard_sym_lean.py` from a temporary scratch copy tree so it never mutates the working tree.

## Decisions & Reasons
- Tests both generators independently in addition to `check_generated.sh` because `check_generated.sh` uses `set -e` and stops at the first diff.

## Pitfalls
- Requires `sympy` in the active Python interpreter (`sys.executable`).
