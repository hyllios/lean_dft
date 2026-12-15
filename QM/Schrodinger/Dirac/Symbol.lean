/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Clifford

/-! # Squaring the free Dirac symbol -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real FourierTransform ComplexConjugate

namespace QM.Schrodinger.Dirac

namespace Frame

variable (M : Frame)

/-- Squared relativistic energy at unit rest mass. -/
def energySq (c : ℝ) (ξ : X) := c ^ 4 + c ^ 2 * ((2 * π) ^ 2 * ‖ξ‖ ^ 2)

/-- The free Dirac Hamiltonian in Fourier space. -/
def B (c : ℝ) (ξ : X) : S →L[ℂ] S := ((c ^ 2 : ℝ) : ℂ) • M.β + (c : ℂ) • M.K ξ

lemma B_symm (c : ℝ) (ξ : X) (u v : S) :
    ⟪M.B c ξ u, v⟫_ℂ = ⟪u, M.B c ξ v⟫_ℂ := by
  simp only [B, add_apply, smul_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, M.K_symm, M.symmβ, Complex.conj_ofReal]

lemma B_sq (c : ℝ) (ξ : X) :
    M.B c ξ * M.B c ξ = (energySq c ξ : ℂ) • (1 : S →L[ℂ] S) := by
  let a := ((c ^ 2 : ℝ) : ℂ)
  let b := (c : ℂ)
  have he : a * b = b * a := mul_comm _ _
  change (a • M.β + b • M.K ξ) * (a • M.β + b • M.K ξ) = _
  rw [add_mul, mul_add, mul_add, ← add_assoc, add_assoc (_ * _)]
  simp only [scale_mul, mul_scale, smul_smul, he, combine, M.K_anti, scale_zero,
    add_zero, M.square, M.K_sq]
  rw [← add_smul _ _ (1 : S →L[ℂ] S)]
  congr 1
  unfold a b energySq
  push_cast
  ring

lemma B_twice (c : ℝ) (ξ : X) (u : S) :
    M.B c ξ (M.B c ξ u) = (energySq c ξ : ℂ) • u := by
  change (M.B c ξ * M.B c ξ) u = _
  rw [M.B_sq, smul_apply]
  rfl

lemma B_norm (c : ℝ) (ξ : X) (u : S) :
    ‖M.B c ξ u‖ ^ 2 = energySq c ξ * ‖u‖ ^ 2 := by
  have h := M.B_symm c ξ u (M.B c ξ u)
  rw [M.B_twice, inner_smul_right, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

end Frame

end QM.Schrodinger.Dirac
end
