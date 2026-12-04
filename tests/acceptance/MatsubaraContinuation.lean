import QM.Green.Matsubara

/-!
# Acceptance (lean_dft#1, C4): the Matsubara function is the retarded function at `μ + iω_n`

Specification: `SPEC.md` §6. For a number-conserving Hermitian `H` on the fermionic Fock space, the
fermionic Matsubara transform of `G_ij(τ) = -⟨T c_i(τ) c_j†⟩` in the grand-canonical Gibbs state
(imaginary-time evolution with `K = H - μN̂`) equals, at every positive fermionic Matsubara frequency,
the existing retarded Green's function `greenState` of the same Gibbs density matrix (real-time
evolution with `H`) evaluated at `z = μ + iω_n`.
-/

open QM.Finite

open QM QM.Finite QM.ManyBody QM.Green Matrix Complex

/-- **Analytic continuation** (M8): `G^M_ij(iω_n) = G^R_ij(μ + iω_n)` for `ω_n > 0`. -/
example {M : ℕ} {H : FockOp M} (hH : H.IsHermitian) (hc : IsNumConserving H) {β : ℝ}
    (hβ : 0 < β) (μ : ℝ) (n : ℕ) (i j : Fin M) :
    matsubaraTransform (H - (μ : ℂ) • numTot) β (-1) (ann i) (cre j) (fermionFreq β n) =
      greenState H (gibbs (H - (μ : ℂ) • numTot) β) (I * fermionFreq β n + μ) i j :=
  matsubaraTransform_eq_greenState hH hc hβ μ n i j
