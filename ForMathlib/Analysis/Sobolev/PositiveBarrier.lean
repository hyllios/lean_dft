/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Sobolev.WeakMinimum

/-!
# Strict positivity for a weak differential inequality

## Main results

* `positive_of_weak_laplacian_le` proves that a nonnegative C¹ function satisfying
  Δu ≤ C(u + ‖Du‖) weakly is positive everywhere if positive at one point.
-/

namespace ForMathlib
noncomputable section
open MeasureTheory Set Filter Topology Metric InnerProductSpace Module
open scoped Laplacian ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def exponentAt (c : E) (m a : ℝ) (x : E) := Real.log m - a * ‖x - c‖ ^ 2

omit [FiniteDimensional ℝ E] in
private lemma exponent_smooth (c : E) (m a : ℝ) : ContDiff ℝ 2 (exponentAt c m a) := by
  unfold exponentAt
  exact contDiff_const.sub (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))

omit [FiniteDimensional ℝ E] in
private lemma exponent_deriv (c : E) (m a : ℝ) :
    fderiv ℝ (exponentAt c m a) = fun x => (-2 * a) • innerSL ℝ (x - c) := by
  funext x
  have h := ((((hasFDerivAt_id x).sub_const c).norm_sq).const_mul a).const_sub (Real.log m)
  refine h.fderiv.trans ?_
  ext v
  simp [two_smul]
  ring

private lemma exponent_lap (c x : E) (m a : ℝ) :
    Δ (exponentAt c m a) x = -2 * a * finrank ℝ E := by
  have h := (((innerSL ℝ (E := E)).hasFDerivAt (x := x - c)).comp x
    ((hasFDerivAt_id x).sub_const c)).const_smul (-2 * a)
  rw [laplacian_eq_sum_fderiv_fderiv, exponent_deriv]
  change (∑ i, fderiv ℝ (fun y => (-2 * a) • innerSL ℝ (y - c)) x
    (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)) = _
  rw [show fderiv ℝ (fun y => (-2 * a) • innerSL ℝ (y - c)) x = _ from h.fderiv]
  have hi (v : E) : innerSL ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  simp [hi, mul_comm]

private lemma barrier_bound (c x : E) (m a : ℝ) (ha : 0 < a) :
    let b := fun y => Real.exp (exponentAt c m a y)
    Δ b x = b x * (-2 * a * finrank ℝ E + (2 * a * ‖x - c‖) ^ 2) ∧
    ‖fderiv ℝ b x‖ = b x * (2 * a * ‖x - c‖) := by
  intro b
  have h : ‖fderiv ℝ (exponentAt c m a) x‖ = 2 * a * ‖x - c‖ := by
    rw [exponent_deriv, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, neg_mul,
      abs_neg, abs_of_pos (by positivity)]
  have hf := (exponent_smooth c m a).contDiffAt (x := x)
  constructor
  · rw [laplacian_exp_comp hf, exponent_lap, gradient, LinearIsometryEquiv.norm_map, h]
  · rw [((hf.differentiableAt (by simp)).hasFDerivAt.exp).fderiv, norm_smul, h,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

-- A sufficiently narrow Gaussian is a strict subsolution outside the inner ball.
private lemma choose_rate {δ : ℝ} (hd : 0 < δ) (R C d : ℝ) (hc : 0 ≤ C) :
    ∃ a : ℝ, 0 < a ∧ ∀ r : ℝ, δ ≤ r → r ≤ R →
      C * (1 + 2 * a * r) < -2 * a * d + (2 * a * r)^2 := by
  obtain ⟨a, ha⟩ := exists_gt (max 1 ((C * (1 + 2 * R) + 2 * d) / (4 * δ^2)))
  obtain ⟨h1, h2⟩ := max_lt_iff.mp ha
  have ha0 : 0 < a := by linarith
  have h := (div_lt_iff₀ (by positivity : 0 < 4 * δ^2)).mp h2
  refine ⟨a, ha0, fun r hr hr' => ?_⟩
  have hle : C * (1 + 2 * a * r) ≤ C * (a + 2 * a * R) :=
    mul_le_mul_of_nonneg_left (add_le_add h1.le
      (mul_le_mul_of_nonneg_left hr' (by positivity))) hc
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * a * δ)
    (mul_le_mul_of_nonneg_left hr (by positivity)) 2
  linarith only [hle, hs, mul_lt_mul_of_pos_left h ha0]

variable [MeasurableSpace E] [BorelSpace E]

/-- A nonnegative C¹ function satisfying the indicated weak Laplacian bound
is strictly positive everywhere as soon as it is positive somewhere. -/
theorem positive_of_weak_laplacian_le {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hn : ∀ x, 0 ≤ u x) {c : E} (hc : 0 < u c) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      (∫ x, Δ f x * u x) ≤ ∫ x, f x * (C * (u x + ‖fderiv ℝ u x‖))) (z : E) :
    0 < u z := by
  by_contra! h
  have hz := le_antisymm h (hn z)
  let m := u c / 2
  have hm : 0 < m := half_pos hc
  obtain ⟨δ, hd, hδ⟩ := Metric.mem_nhds_iff.mp
    (hu.continuous.continuousAt (lt_mem_nhds (show m < u c from half_lt_self hc)))
  let R := dist z c + 1
  obtain ⟨a, ha, hr⟩ := choose_rate hd R C (finrank ℝ E) hC
  let b := fun y => Real.exp (exponentAt c m a y)
  have hb : ContDiff ℝ 2 b := (exponent_smooth c m a).exp
  have hzR : z ∈ ball c R := mem_ball.mpr (lt_add_one _)
  have hbd (x : E) (hx : x ∈ sphere c R) : u z - b z < u x - b x := by
    have hh : dist z c < dist x c := (mem_sphere.mp hx).symm ▸ mem_ball.mp hzR
    rw [dist_eq_norm, dist_eq_norm] at hh
    have hlt : b x < b z := Real.exp_lt_exp.mpr
      (sub_lt_sub_left (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hh (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)) ha) _)
    linarith [hn x]
  have hv : Continuous (fun x => C * (u x + ‖fderiv ℝ u x‖)) :=
    continuous_const.mul (hu.continuous.add (hu.continuous_fderiv one_ne_zero).norm)
  obtain ⟨x, hx, hmin, hle, hΔ⟩ :=
    exists_laplacian_contact hu.continuous hv hw hb hzR hbd
  have hp : 0 < b x := Real.exp_pos _
  have hxlt : u x < b x := by linarith [show 0 < b z from Real.exp_pos _]
  have hlo : δ ≤ ‖x - c‖ := by
    by_contra! hsmall
    have hxm : m < u x := hδ (mem_ball.mpr (by rwa [dist_eq_norm]))
    have hbm : b x ≤ m := (Real.exp_le_exp.mpr
      (sub_le_self (Real.log m) (mul_nonneg ha.le (sq_nonneg ‖x - c‖)))).trans_eq (Real.exp_log hm)
    linarith
  have hd' := hmin.fderiv_eq_zero
  rw [fderiv_sub (hu.differentiable one_ne_zero x) (hb.differentiable (by simp) x)] at hd'
  obtain ⟨hlap, hnorm⟩ := barrier_bound c x m a ha
  change Δ b x ≤ C * (u x + ‖fderiv ℝ u x‖) at hΔ
  rw [sub_eq_zero.mp hd', hnorm, hlap] at hΔ
  have hupper := hr ‖x - c‖ hlo (by simpa [dist_eq_norm] using (mem_ball.mp hx).le)
  linarith only [hΔ, mul_lt_mul_of_pos_left hupper hp, mul_le_mul_of_nonneg_left hxlt.le hC]

end
end ForMathlib
