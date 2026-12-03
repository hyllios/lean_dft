# memory: tests/acceptance/MatsubaraContinuation.lean

## Purpose
Acceptance test (lean_dft#1, SPEC §6): M8 `QM.Green.matsubaraTransform_eq_greenState`. For Hermitian,
number-conserving `H : FockOp M`, β > 0, μ, n : ℕ: the fermionic Matsubara transform of (ann i, cre j)
with K = H - μN̂ equals `greenState H (gibbs (H - μ•numTot) β) (I * fermionFreq β n + μ) i j`.
Imports `QM.Green.Matsubara`.

## Invariants & Conventions
- `greenState` = transform of G^R(t) = -iθ(t)Tr(ρ{c_i(t), c_j†}) with real-time evolution by H.
- n : ℕ ensures ω_n > 0 (upper half plane, where `greenState` converges).

## Decisions & Reasons
- Links the new Matsubara API to the existing C1 Green's functions; verified numerically for an
  interacting 3-mode H (both sides from their definitions; differences < 1e-15).
- `IsNumConserving H` is necessary (otherwise ρ_β is not diagonal in H's eigenbasis).

## Pitfalls
- The shift z = μ + iω_n (not iω_n) comes from evolving with H in real time vs H - μN̂ in imaginary time.
