/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Fourier

/-! # The Euclidean Clifford relations for the mass and velocity matrices -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real ComplexConjugate

namespace QM.Schrodinger.Dirac

/-- Four Hermitian matrices in the Hamiltonian form of the Dirac equation. -/
structure Frame where
  β : S →L[ℂ] S
  α : Fin 3 → S →L[ℂ] S
  symmβ : ∀ u v, ⟪β u, v⟫_ℂ = ⟪u, β v⟫_ℂ
  symmα : ∀ j u v, ⟪α j u, v⟫_ℂ = ⟪u, α j v⟫_ℂ
  square : β * β = 1
  mixed : ∀ j, β * α j + α j * β = 0
  spatial : ∀ i j, α i * α j + α j * α i = if i = j then 1 + 1 else 0

namespace Frame

variable (M : Frame)

/-- Momentum contracted with the three velocity matrices. -/
def K (ξ : X) : S →L[ℂ] S := ∑ i, (p ξ i : ℂ) • M.α i

lemma K_symm (ξ : X) (u v : S) : ⟪M.K ξ u, v⟫_ℂ = ⟪u, M.K ξ v⟫_ℂ := by
  simp only [K, sum_apply, smul_apply, sum_inner,
    inner_sum, inner_smul_left, inner_smul_right, M.symmα, Complex.conj_ofReal]

lemma mul_scale (a : ℂ) (A B : S →L[ℂ] S) : A * (a • B) = a • (A * B) := by
  ext1 x
  simp

lemma scale_mul (a : ℂ) (A B : S →L[ℂ] S) : (a • A) * B = a • (A * B) := rfl

lemma combine (a : ℂ) (A B : S →L[ℂ] S) : a • A + a • B = a • (A + B) :=
  (smul_add _ _ _).symm

lemma scale_zero (a : ℂ) : a • (0 : S →L[ℂ] S) = 0 := smul_zero a

lemma K_anti (ξ : X) : M.β * M.K ξ + M.K ξ * M.β = 0 := by
  simp only [K, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    mul_scale, scale_mul, combine, M.mixed, scale_zero, Finset.sum_const_zero]

lemma K_alpha (ξ : X) (j : Fin 3) :
    M.α j * M.K ξ + M.K ξ * M.α j = (p ξ j : ℂ) • (1 + 1 : S →L[ℂ] S) := by
  simp only [K, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    mul_scale, scale_mul, combine, M.spatial]
  simp only [smul_ite, scale_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma K_sq (ξ : X) :
    M.K ξ * M.K ξ = (↑((2 * π) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) • (1 : S →L[ℂ] S) := by
  apply (smul_right_injective (S →L[ℂ] S) (by norm_num : (2 : ℂ) ≠ 0))
  dsimp only
  rw [two_smul ℂ, two_smul ℂ]
  conv_lhs =>
    lhs; lhs; unfold K
  conv_lhs =>
    rhs; rhs; unfold K
  rw [← p_sq]
  simp only [Finset.sum_mul, Finset.mul_sum, scale_mul, mul_scale,
    ← Finset.sum_add_distrib, combine, M.K_alpha, smul_smul, Complex.ofReal_sum,
    Complex.ofReal_mul, sq]
  exact Finset.sum_smul.symm

end Frame

end QM.Schrodinger.Dirac
end
