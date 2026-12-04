# memory: tests/MatsubaraNamespace.lean

## Purpose
Regression test for `lean_dft#4` verifying the `QM.Finite` / `QM.Green` namespace contract of the `lean_dft#1` Matsubara API (`SPEC.md` §1–§6).
- Confirms every §2 definition (`heisIm`, `matsubaraGreen`, `matsubaraTransform`, `fermionFreq`, `bosonFreq`), supporting Gibbs/KMS symbols (`gibbs`, `heisC`, `kms`, `gibbs_eq_sum`), and theorems M1–M8 resolve via exact fully-qualified names (`QM.Finite.*`, `QM.Green.*`).
- Confirms all five definitions (`rfl`) and M1–M8 elaborate with `open QM.Finite` (and `QM.ManyBody QM.Green` for M8) without opening bare `QM`.
- Checks the compiled Lean environment directly to ensure no legacy aliases exist under bare `QM.*` (enforcing `docs/AGENTS.md` §5).

## Invariants & Conventions
- Lives in `tests/` (not `tests/acceptance/`, which is Spec-owned, and not `QM/`, so library exports and `docs/MODULES.md` remain untouched).
- Compiled with `lake env lean tests/MatsubaraNamespace.lean` after building `QM.Finite.Matsubara` and `QM.Green.Matsubara`; produces zero warnings or errors.

## Decisions & Reasons
- Combining fully-qualified checks, `open QM.Finite`-only checks, and an `Environment.contains` check guards against both regressions back to `QM` and accidental deprecation aliases.

## Pitfalls
- Must stay synchronized with `SPEC.md` signatures if a future spec update intentionally changes any M1–M8 binder or namespace.
