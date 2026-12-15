/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Scalar majorant for the loss at one length scale
-/

open Filter Set MeasureTheory

namespace QM.ManyBody.LiebOxford
noncomputable section

/-- Maximum of the tangent estimate over slopes between zero and one. -/
def bound (t a : ℝ) : ℝ :=
  if t ≤ a ^ (1 / 3 : ℝ) then 2 * a - t ^ 3 else a ^ 2 / t ^ 3

theorem measurable_bound {Ω : Type*} [MeasurableSpace Ω] {t a : Ω → ℝ}
    (ht : Measurable t) (ha : Measurable a) : Measurable fun u => bound (t u) (a u) := by
  unfold bound
  exact Measurable.ite (measurableSet_le ht (by fun_prop)) (by fun_prop) (by fun_prop)

private theorem cube {a : ℝ} (ha : 0 ≤ a) : (a ^ (1 / 3 : ℝ)) ^ 3 = a := by
  rw [← Real.rpow_mul_natCast ha]
  norm_num

theorem tangent {t a s : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hs' : s ≤ 1) :
    2 * s * a - s ^ 2 * t ^ 3 ≤ bound t a := by
  unfold bound
  split_ifs with h
  · have h₁ := pow_le_pow_left₀ ht.le h 3
    rw [cube ha] at h₁
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr h₁),
      mul_nonneg (sq_nonneg (1 - s)) (pow_nonneg ht.le 3)]
  · rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (a - s * t ^ 3)]

theorem bound_nonneg {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) : 0 ≤ bound t a := by
  simpa using tangent ht ha (show (0 : ℝ) ≤ 1 by norm_num)

theorem bound_le {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) : bound t a ≤ 2 * a := by
  unfold bound
  split_ifs with h
  · exact sub_le_self _ (by positivity)
  have h₁ := pow_le_pow_left₀ (by positivity) (le_of_not_ge h) 3
  rw [cube ha] at h₁
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Cost of integrating out all inverse length scales. -/
theorem scales {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t => bound t a) (Ioi 0) ∧
    ∫ t : ℝ in Ioi 0, bound t a = 9 / 4 * a ^ (4 / 3 : ℝ) := by
  rcases ha.eq_or_lt with rfl | ha
  · have he : EqOn (fun t => bound t 0) (fun _ => (0 : ℝ)) (Ioi 0) := by
      intro t ht
      simp [bound, not_le.mpr (show 0 < t from ht)]
    rw [setIntegral_congr_fun measurableSet_Ioi he]
    refine ⟨IntegrableOn.congr_fun (integrable_zero _ _ _) he.symm measurableSet_Ioi, ?_⟩
    simp [Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
  let r := a ^ (1 / 3 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have he : EqOn (fun t => bound t a) (fun t => 2 * a - t ^ 3) (Ioc 0 r) :=
    fun _ ht => ite_eq_left ht.2
  have hf : EqOn (fun t => bound t a) (fun t => a ^ 2 * t ^ (-3 : ℝ)) (Ioi r) := by
    intro t ht
    dsimp only [bound]
    rw [ite_eq_right (not_le.mpr ht), Real.rpow_neg (hr.trans ht).le, div_eq_mul_inv]
    norm_cast
  have hi : IntegrableOn (fun t => bound t a) (Ioc 0 r) :=
    (Continuous.integrableOn_Ioc (by fun_prop)).congr_fun he.symm measurableSet_Ioc
  have hj : IntegrableOn (fun t => bound t a) (Ioi r) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hr).const_mul
      (a ^ 2)) hf.symm measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi hr.le, integrableOn_union,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi hj,
    setIntegral_congr_fun measurableSet_Ioc he, setIntegral_congr_fun measurableSet_Ioi hf,
    ← intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_sub (by exact intervalIntegrable_const)
      ((show Continuous (fun t : ℝ => t ^ 3) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,
    integral_pow, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hr]
  refine ⟨⟨hi, hj⟩, ?_⟩
  have h4 : a ^ (4 / 3 : ℝ) = r ^ 4 := by
    unfold r
    rw [← Real.rpow_mul_natCast ha.le]
    norm_num
  rw [show (-3 : ℝ) + 1 = -2 by norm_num, Real.rpow_neg hr.le, h4]
  norm_num [show r ^ (2 : ℝ) = r ^ 2 by norm_cast]
  rw [← show r ^ 3 = a from cube ha.le]
  field_simp
  ring

end
end QM.ManyBody.LiebOxford
