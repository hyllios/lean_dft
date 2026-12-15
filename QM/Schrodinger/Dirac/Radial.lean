/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Clifford

/-! # The Clifford contraction with the radius vector -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real ComplexConjugate

namespace QM.Schrodinger.Dirac

namespace Frame

variable (M : Frame)

lemma alpha_real (i : Fin 3) (u v : S) :
    ⟪M.α i u, v⟫_ℝ = ⟪u, M.α i v⟫_ℝ := by
  exact congrArg Complex.re (M.symmα i u v)

lemma alpha_sq (i : Fin 3) (u : S) : M.α i (M.α i u) = u := by
  have he := M.spatial i i
  rw [ite_eq_left rfl] at he
  have hh : M.α i * M.α i = 1 := by
    apply smul_right_injective (S →L[ℂ] S) (by norm_num : (2 : ℂ) ≠ 0)
    simpa only [two_smul ℂ] using he
  change (M.α i * M.α i) u = _
  rw [hh]
  rfl

lemma alpha_norm (i : Fin 3) (u : S) : ‖M.α i u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, M.alpha_real, M.alpha_sq, real_inner_self_eq_norm_sq]

lemma alpha_swap {i j : Fin 3} (h : i ≠ j) (u : S) :
    M.α i (M.α j u) = -(M.α j (M.α i u)) := by
  have he := M.spatial i j
  rw [ite_eq_right h] at he
  exact congrArg (fun A : S →L[ℂ] S ↦ A u) (eq_neg_of_add_eq_zero_left he)

/-- Contraction with the radius vector. -/
def radius (x : X) (u : S) := ∑ i, x i • M.α i u

lemma radius_norm (x : X) (u : S) : ‖M.radius x u‖ = ‖x‖ * ‖u‖ := by
  have h (i j : Fin 3) (hij : i ≠ j) : ⟪M.α i u, M.α j u⟫_ℝ = 0 := by
    have hh := real_inner_comm (M.α j u) (M.α i u)
    rw [M.alpha_real, M.alpha_real, M.alpha_swap hij, inner_neg_right] at hh
    rw [M.alpha_real, M.alpha_swap hij, inner_neg_right]
    linarith
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← real_inner_self_eq_norm_sq, radius, sum_inner, mul_pow, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      M.alpha_norm, Real.norm_eq_abs, sq_abs]
    ring
  · intro j _ hj
    rw [real_inner_smul_left, real_inner_smul_right, h i j hj.symm, mul_zero, mul_zero]
  · simp

lemma radius_symm (x : X) (u v : S) :
    ⟪M.radius x u, v⟫_ℂ = ⟪u, M.radius x v⟫_ℂ := by
  simp only [radius, sum_inner, inner_sum, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, M.symmα]

lemma radius_orthogonal (x : X) (u : S) :
    ⟪u, Complex.I • M.radius x u⟫_ℝ = 0 := by
  have he := inner_conj_symm (𝕜 := ℂ) u (M.radius x u)
  rw [M.radius_symm] at he
  have hi := congrArg Complex.im he
  change (⟪u, Complex.I • M.radius x u⟫_ℂ).re = 0
  rw [inner_smul_right, Complex.I_mul_re]
  simp only [Complex.conj_im] at hi
  linarith

end Frame

end QM.Schrodinger.Dirac
end
