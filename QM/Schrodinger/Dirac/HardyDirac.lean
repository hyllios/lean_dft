/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Weighted
import QM.Schrodinger.Dirac.Coulomb

/-! # The angular improvement of the Coulomb relative bound -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real ComplexConjugate

namespace QM.Schrodinger.Dirac

/-- Weighted norm with weight 1/r. -/
def weight (f : core) := ‖potential 1 f‖

lemma weight_nonneg (f : core) : 0 ≤ weight f := norm_nonneg _

lemma potential_sq (ν : ℝ) (f : core) :
    ‖potential ν f‖ ^ 2 = ν ^ 2 * ∫ x, ‖f.val x‖ ^ 2 / ‖x‖ ^ 2 := by
  rw [norm_ae (potential_ae ν f), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.coe_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma weight_sq (f : core) : weight f ^ 2 = ∫ x, ‖f.val x‖ ^ 2 / ‖x‖ ^ 2 := by
  rw [weight, potential_sq, one_pow, one_mul]

lemma potential_norm (ν : ℝ) (f : core) : ‖potential ν f‖ = |ν| * weight f := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (weight_nonneg f))).mp
  rw [potential_sq, mul_pow, sq_abs, weight_sq]

lemma potential_add (ν μ : ℝ) (f : core) :
    potential (ν + μ) f = potential ν f + potential μ f := by
  apply Lp.ext
  filter_upwards [potential_ae (ν + μ) f, potential_ae ν f, potential_ae μ f,
    Lp.coeFn_add (potential ν f) (potential μ f)] with x a b d h
  rw [a, h, Pi.add_apply, b, d, neg_add, add_div, Complex.ofReal_add, add_smul]

namespace Frame

variable (M : Frame)

lemma shifted_bound (f : core) :
    weight f ≤ ‖J (M.contracted f.val) - M.R f.val‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [weight_sq]
  exact M.hardy_dirac f

private lemma orthogonal (c ν : ℝ) (f : core) (x : X) :
    ⟪((-ν / ‖x‖ : ℝ) : ℂ) • f.val x, (-Complex.I * c) • M.field f.val x⟫_ℝ = 0 := by
  have he : (-Complex.I * c) • M.field f.val x =
      (-c * (1 / (2 * ‖x‖ ^ 2))) • (Complex.I • M.radius x (f.val x)) := by
    rw [field, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  rw [he, Complex.coe_smul, real_inner_smul_left, real_inner_smul_right,
    M.radius_orthogonal, mul_zero, mul_zero]

lemma shift_norm (c ν : ℝ) (f : core) :
    ‖potential ν f + (-Complex.I * c) • M.R f.val‖ =
      √(ν ^ 2 + c ^ 2 / 4) * weight f := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (weight_nonneg f))).mp
  have h : ⟪potential ν f, (-Complex.I * c) • M.R f.val⟫_ℝ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [potential_ae ν f, Lp.coeFn_smul (-Complex.I * c) (M.R f.val),
      M.R_ae f.val] with x a b d
    rw [a, b, Pi.smul_apply, d]
    exact M.orthogonal c ν f x
  have hr : ‖M.R f.val‖ ^ 2 = weight f ^ 2 / 4 := by
    rw [norm_ae (M.R_ae _), weight_sq, ← integral_div]
    simp_rw [M.field_norm]
  rw [norm_add_sq_real, h, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hr, potential_norm, mul_pow,
    sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- A graph bound uniform along the segment from zero to any strictly
subcritical coupling. -/
lemma control {c : ℝ} (hc : 0 < c) (ν : ℝ) (f : core) :
    (c - √(ν ^ 2 + c ^ 2 / 4)) * weight f ≤
      ‖J (M.D c f.val) + potential ν f‖ + c ^ 2 * ‖J f.val‖ := by
  let a := J (M.D c f.val) + potential ν f
  let b := ((c ^ 2 : ℝ) : ℂ) • J (M.mass f.val)
  let d := potential ν f + (-Complex.I * c) • M.R f.val
  have he : a - b - d = (-Complex.I * c) • (J (M.contracted f.val) - M.R f.val) := by
    unfold a b d
    rw [M.D_split, smul_sub]
    abel
  have ht := (norm_sub_le (a - b) d).trans (add_le_add_left (norm_sub_le a b) _)
  have hb : ‖b‖ = c ^ 2 * ‖J f.val‖ := by
    unfold b
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (M.mass_norm f.val)]
  rw [he, hb, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hc] at ht
  change _ ≤ ‖a‖ + _
  rw [sub_mul, sub_le_iff_le_add, ← M.shift_norm]
  exact (mul_le_mul_of_nonneg_left (M.shifted_bound f) hc.le).trans ht

end Frame

end QM.Schrodinger.Dirac
end
