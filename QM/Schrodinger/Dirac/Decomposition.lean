/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Divergence
import QM.Schrodinger.Dirac.Radial

/-! # Radial and angular decomposition of the shifted Dirac square -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real ComplexConjugate

namespace QM.Schrodinger.Dirac

namespace Frame

variable (M : Frame)

/-- Unscaled Clifford derivative. -/
def grad (f : Test) (x : X) := ∑ i, M.α i (fderiv ℝ (⇑f) x (e i))

/-- Radial multiplier. -/
def field (f : Test) (x : X) := (1 / (2 * ‖x‖ ^ 2)) • M.radius x (f x)

lemma field_norm (f : Test) (x : X) :
    ‖M.field f x‖ ^ 2 = ‖f x‖ ^ 2 / ‖x‖ ^ 2 / 4 := by
  rw [field, norm_smul, M.radius_norm, Real.norm_eq_abs, mul_pow, sq_abs]
  by_cases hx : x = 0
  · simp [hx]
  have := norm_ne_zero_iff.mpr hx
  field_simp
  ring

lemma angular_apply (j k : Fin 3) (f : core) (x : X) :
    angular j k f x = x j • fderiv ℝ (⇑f.val) x (e k) -
      x k • fderiv ℝ (⇑f.val) x (e j) := by
  rw [angular, tangent, map_sub, map_smul, map_smul]

private lemma cross_pair {i j : Fin 3} (h : i ≠ j) (f : core) (x : X) :
    x i * ⟪M.α i (f.val x), M.α j (fderiv ℝ (⇑f.val) x (e j))⟫_ℝ +
    x j * ⟪M.α j (f.val x), M.α i (fderiv ℝ (⇑f.val) x (e i))⟫_ℝ =
      ⟪(M.α j * M.α i) (f.val x), angular i j f x⟫_ℝ := by
  rw [← M.alpha_real j, ← M.alpha_real i (M.α j _), M.alpha_swap h, inner_neg_left,
    angular_apply, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  change _ = x i * ⟪M.α j (M.α i (f.val x)), _⟫_ℝ - x j * ⟪M.α j (M.α i (f.val x)), _⟫_ℝ
  ring

lemma cross_total (f : core) (x : X) :
    ⟪M.radius x (f.val x), M.grad f.val x⟫_ℝ =
      (∑ i, x i * ⟪f.val x, fderiv ℝ (⇑f.val) x (e i)⟫_ℝ) +
      ⟪(M.α 1 * M.α 0) (f.val x), angular 0 1 f x⟫_ℝ +
      ⟪(M.α 2 * M.α 0) (f.val x), angular 0 2 f x⟫_ℝ +
      ⟪(M.α 2 * M.α 1) (f.val x), angular 1 2 f x⟫_ℝ := by
  rw [← M.cross_pair (by decide : (0 : Fin 3) ≠ 1),
    ← M.cross_pair (by decide : (0 : Fin 3) ≠ 2), ← M.cross_pair (by decide : (1 : Fin 3) ≠ 2)]
  have he (i : Fin 3) (u v : S) : ⟪M.α i u, M.α i v⟫_ℝ = ⟪u, v⟫_ℝ := by
    rw [M.alpha_real, M.alpha_sq]
  simp only [radius, grad, inner_add_left, inner_add_right, Fin.sum_univ_three,
    real_inner_smul_left, he]
  ring

/-- Lagrange's identity with spinor entries. -/
lemma polar (x : X) (d : Fin 3 → S) :
    ‖x‖ ^ 2 * ∑ i, ‖d i‖ ^ 2 =
      ‖∑ i, x i • d i‖ ^ 2 + ‖x 0 • d 1 - x 1 • d 0‖ ^ 2 +
      ‖x 0 • d 2 - x 2 • d 0‖ ^ 2 + ‖x 1 • d 2 - x 2 • d 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, norm_add_sq_real, norm_sub_sq_real,
    inner_add_left, real_inner_smul_left, real_inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm (d 0) (d 1),
    real_inner_comm (d 0) (d 2), real_inner_comm (d 1) (d 2)]
  ring

lemma radial_lower (f : core) (x : X) (hx : x ≠ 0) :
    (‖angular 0 1 f x‖ ^ 2 + ‖angular 0 2 f x‖ ^ 2 + ‖angular 1 2 f x‖ ^ 2) / ‖x‖ ^ 2 -
      radial f x / 2 - ‖f.val x‖ ^ 2 / ‖x‖ ^ 2 / 4 ≤
      ∑ i, ‖fderiv ℝ (⇑f.val) x (e i)‖ ^ 2 := by
  let d (i : Fin 3) := fderiv ℝ (⇑f.val) x (e i)
  have he := norm_add_sq_real ((1 / 2 : ℝ) • f.val x) (∑ i, x i • d i)
  rw [real_inner_smul_left, inner_sum, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)] at he
  simp_rw [real_inner_smul_right] at he
  have hn := norm_ne_zero_iff.mpr hx
  have hr : radial f x = 2 * (∑ i, x i * ⟪f.val x, d i⟫_ℝ) / ‖x‖ ^ 2 := by
    rw [radial, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold q d
    ring
  simp_rw [angular_apply, hr]
  change (‖x 0 • d 1 - x 1 • d 0‖ ^ 2 + ‖x 0 • d 2 - x 2 • d 0‖ ^ 2 +
    ‖x 1 • d 2 - x 2 • d 1‖ ^ 2) / _ - _ - _ ≤ ∑ i, ‖d i‖ ^ 2
  field_simp
  nlinarith only [polar x d, he, sq_nonneg ‖(1 / 2 : ℝ) • f.val x + ∑ i, x i • d i‖]

/-- The angular costs absorb all the off-diagonal terms of the Clifford product. -/
theorem pointwise (f : core) (x : X) (hx : x ≠ 0) :
    cost 0 1 (M.α 1 * M.α 0) f x + cost 0 2 (M.α 2 * M.α 0) f x +
      cost 1 2 (M.α 2 * M.α 1) f x - radial f x ≤
    ‖M.grad f.val x - M.field f.val x‖ ^ 2 - ‖M.grad f.val x‖ ^ 2 +
      ∑ i, ‖fderiv ℝ (⇑f.val) x (e i)‖ ^ 2 := by
  have hr : radial f x =
      2 * (∑ i, x i * ⟪f.val x, fderiv ℝ (⇑f.val) x (e i)⟫_ℝ) / ‖x‖ ^ 2 := by
    rw [radial, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold q
    ring
  have hl := radial_lower f x hx
  rw [hr] at hl
  rw [norm_sub_sq_real, M.field_norm, real_inner_comm, field, real_inner_smul_left,
    M.cross_total, hr]
  unfold cost
  linear_combination hl

end Frame

end QM.Schrodinger.Dirac
end
