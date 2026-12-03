# memory: QM/Green/Matsubara.lean

## Purpose
Bridges the finite-dimensional Matsubara formalism (`QM/Finite/Matsubara.lean`) to the fermionic Fock-space retarded Green's function (`QM/Green/GibbsState.lean`, `QM/Green/Thermal.lean`) in namespace `QM.Green`.
- M8: `matsubaraTransform_eq_greenState`: for a number-conserving Hermitian `H : FockOp M`, `β > 0`, `μ : ℝ`, `n : ℕ`, and `i j : Fin M`,
  `matsubaraTransform (H - (μ : ℂ) • numTot) β (-1) (ann i) (cre j) (fermionFreq β n) = greenState H (gibbs (H - (μ : ℂ) • numTot) β) (I * fermionFreq β n + μ) i j`.
- Sanity theorems: `tendsto_matsubaraGreen_fermion_jump` (`G_ij(0) - G_ij(0⁻) = -δ_ij` via CAR) and `matsubaraTransform_oneMode_free` (`G(iω_n) = (iω_n - (ε - μ))⁻¹` for one free fermionic mode for every `n : ℤ`).

## Invariants & Conventions
- Imaginary-time evolution uses the grand-canonical generator `K = H - μ N̂` (`H - (μ : ℂ) • numTot`), while `greenState` evolves in real time under `H` alone; hence the chemical-potential shift `z = I * fermionFreq β n + μ`.
- `n : ℕ` guarantees `ω_n > 0`, so `Im z > 0` where `greenState` converges.
- `IsNumConserving H` (`Commute H numTot`) guarantees the joint eigenbasis `numBasis hH` diagonalizes both `H` and `H - μ N̂`.

## Decisions & Reasons
- Matches `matsubaraTransform_eq_sum` against `greenState_gibbs` + `greenEns_eq_pairs` in `numBasis hH`; terms with `N_l ≠ N_k + 1` vanish on both sides by `pairWeight_eq_zero_of_num`.
- `matsubaraTransform_oneMode_free` evaluates M4 directly in `EuclideanSpace.basisFun (Finset (Fin 1)) ℂ` so it holds for all `n : ℤ` (both positive and negative fermionic frequencies). It reuses `univ_finset_fin_one` and reads the creation and annihilation matrix entries in the occupation basis.

## Pitfalls
- Do not change the signature or binder order of `matsubaraTransform_eq_greenState`; checked positionally in `tests/acceptance/MatsubaraContinuation.lean`.
- `inner_creOp` has `creOp` on the right (`inner ℂ Φ (creOp j Ψ) = inner ℂ (annOp j Φ) Ψ`).
