/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Kramers degeneracy

## Main results

* `kramers_even_finrank` gives even complex dimension for every eigenspace of a symmetric
  Hamiltonian commuting with a conjugate-linear time reversal whose square is minus one.
* `spinTimeReversal_sq` computes the square of spin-½ time reversal in the product spin basis.
* `kramers_odd_spins` specializes the degeneracy theorem to an odd number of spins.
-/

namespace QM.Finite

open ComplexConjugate Module

/-- In coordinates a conjugate-linear map is `z ↦ A conj(z)`. If its square is minus one,
taking determinants gives `|det A|² = (-1)^dim`, which excludes odd dimension. -/
private theorem even_finrank_of_conjLinear_sq_neg {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : V →ₗ⋆[ℂ] V) (hsq : ∀ v, T (T v) = -v) :
    Even (finrank ℂ V) := by
  classical
  let b := Module.finBasis ℂ V
  let A : Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ := fun i j => b.repr (T (b j)) i
  have hA : A * A.map conj = -1 := by
    ext i j
    have h := congrArg (fun v => b.repr (T v) i) (b.sum_repr (T (b j)))
    simp only [map_sum, map_smulₛₗ, Finsupp.finsetSum_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hsq, map_neg, b.repr_self] at h
    rw [Matrix.mul_apply]
    change (∑ k, b.repr (T (b k)) i * conj (b.repr (T (b j)) k)) = _
    simpa [mul_comm, Matrix.one_apply, Finsupp.single_apply, eq_comm] using h
  have hd := congrArg Matrix.det hA
  have hdet : (A.map conj).det = conj A.det := ((starRingEnd ℂ).map_det A).symm
  rw [Matrix.det_mul, hdet, Matrix.det_neg, Matrix.det_one, mul_one,
    Fintype.card_fin] at hd
  by_contra hn
  rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow, Complex.mul_conj] at hd
  have := congrArg Complex.re hd
  simp at this
  linarith [Complex.normSq_nonneg A.det]

/-- Every eigenspace of a self-adjoint Hamiltonian commuting with time reversal has even
dimension if time reversal squares to minus one. Conjugate-linearity suffices here. -/
theorem kramers_even_finrank {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (H : Module.End ℂ V) (hH : H.IsSymmetric) (T : V →ₗ⋆[ℂ] V)
    (hsq : ∀ v, T (T v) = -v) (hc : ∀ v, H (T v) = T (H v)) (μ : ℂ) :
    Even (finrank ℂ (H.eigenspace μ)) := by
  by_cases hμ : H.HasEigenvalue μ
  · have hinv (v : H.eigenspace μ) : T v.val ∈ H.eigenspace μ := by
      rw [Module.End.mem_eigenspace_iff, hc, Module.End.mem_eigenspace_iff.mp v.property,
        map_smulₛₗ, hH.conj_eigenvalue_eq_self hμ]
    let t : H.eigenspace μ →ₗ⋆[ℂ] H.eigenspace μ :=
      { toFun := fun v => ⟨T v.val, hinv v⟩
        map_add' := fun v w => Subtype.ext (T.map_add v.val w.val)
        map_smul' := fun c v => Subtype.ext (T.map_smulₛₗ c v.val) }
    exact even_finrank_of_conjLinear_sq_neg t (fun v => Subtype.ext (hsq v.val))
  · have hbot : H.eigenspace μ = ⊥ := by simpa [Module.End.hasEigenvalue_iff] using hμ
    rw [hbot, finrank_bot]
    exact ⟨0, rfl⟩

section Spins

variable {α : Type*} [Fintype α] {N : ℕ}

/-- Spin-½ time reversal in a real orbital basis indexed by `α`. A subset `s` records
the down spins, so the matrix `(iσ_y)^{⊗N}` flips every spin and contributes the row
sign `(-1)^s.card`. Complex conjugation acts on the entire amplitude. -/
noncomputable def spinTimeReversal (α : Type*) [Fintype α] (N : ℕ) :
    EuclideanSpace ℂ (α × Finset (Fin N)) →ₗᵢ⋆[ℂ] EuclideanSpace ℂ (α × Finset (Fin N)) where
  toFun ψ := WithLp.toLp 2 fun p => (-1 : ℂ) ^ p.2.card * conj (ψ (p.1, p.2ᶜ))
  map_add' ψ φ := by ext p; simp [mul_add]
  map_smul' c ψ := by ext p; simp [mul_left_comm]
  norm_map' ψ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let flip : Equiv.Perm (α × Finset (Fin N)) :=
      (Equiv.refl α).prodCongr ⟨(·ᶜ), (·ᶜ), compl_compl, compl_compl⟩
    simpa [flip, Prod.map, norm_mul] using (Equiv.sum_comp flip (fun p => ‖ψ p‖ ^ 2))

/-- The two row signs multiply to `(-1)^N` because the down spins and their complement
partition all `N` spin indices. -/
theorem spinTimeReversal_sq (ψ : EuclideanSpace ℂ (α × Finset (Fin N))) :
    spinTimeReversal α N (spinTimeReversal α N ψ) = (-1 : ℂ) ^ N • ψ := by
  ext ⟨a, s⟩
  change (-1 : ℂ) ^ s.card * conj ((-1 : ℂ) ^ sᶜ.card * conj (ψ (a, sᶜᶜ))) = _
  simp [map_mul, ← mul_assoc, ← pow_add, Finset.card_add_card_compl, PiLp.smul_apply]

/-- Every energy level has even multiplicity for an odd number of spin-½ particles, with
arbitrary finite orbital degrees of freedom and any time-reversal-invariant Hamiltonian. -/
theorem kramers_odd_spins (hN : Odd N)
    (H : Module.End ℂ (EuclideanSpace ℂ (α × Finset (Fin N)))) (hH : H.IsSymmetric)
    (hc : ∀ ψ, H (spinTimeReversal α N ψ) = spinTimeReversal α N (H ψ)) (μ : ℂ) :
    Even (finrank ℂ (H.eigenspace μ)) := by
  apply kramers_even_finrank H hH (spinTimeReversal α N).toLinearMap _ hc μ
  intro ψ
  simp only [LinearIsometry.coe_toLinearMap, spinTimeReversal_sq, hN.neg_one_pow,
    neg_one_smul]

end Spins

end QM.Finite
