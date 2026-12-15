/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import ForMathlib.Analysis.Hardy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Cutoffs for the punctured Dirac domain -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real ComplexConjugate

namespace QM.Schrodinger.Dirac

/-- Configuration space and spin fiber in units with ℏ = 1. -/
abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev S := EuclideanSpace ℂ (Fin 4)
abbrev H := Lp S 2 (volume : Measure X)
abbrev Test := 𝓢(X, S)
abbrev e (i : Fin 3) : X := EuclideanSpace.basisFun (Fin 3) ℝ i

private def bump : ContDiffBump (0 : X) := ⟨1, 2, one_pos, by norm_num⟩

private lemma smooth : ContDiff ℝ ∞ (⇑bump) := bump.contDiff

private lemma inside {x : X} (hx : ‖x‖ < 1) : bump x = 1 :=
  bump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx.le)

private lemma outside {x : X} (hx : 2 < ‖x‖) : bump x = 0 :=
  bump.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)

private def dilate (a : ℝ) (x : X) := bump (a • x)

private lemma dilate_smooth (a : ℝ) : ContDiff ℝ ∞ (dilate a) :=
  smooth.comp (show ContDiff ℝ ∞ (fun x : X ↦ a • x) by fun_prop)

private lemma dilate_compact {a : ℝ} (ha : 0 < a) : HasCompactSupport (dilate a) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : X) (2 / a)) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le, div_lt_iff₀ ha] at hx
  exact outside (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_comm]; exact hx)

private lemma dilate_zero (a : ℝ) : dilate a =ᶠ[𝓝 0] fun _ ↦ 1 := by
  have hc : Continuous (fun x : X ↦ ‖a • x‖) := by fun_prop
  exact (hc.continuousAt.eventually (gt_mem_nhds (by simp : ‖a • (0 : X)‖ < 1))).mono
    fun _ hx ↦ inside hx

/-- Smooth truncation at radii of order n and 1/n. -/
def cutoff (n : ℕ) (x : X) := dilate ((n : ℝ) + 1)⁻¹ x - dilate (n + 1) x

lemma cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (cutoff n) :=
  (dilate_smooth _).sub (dilate_smooth _)

lemma cutoff_compact (n : ℕ) : HasCompactSupport (cutoff n) :=
  (dilate_compact (by positivity : 0 < ((n : ℝ) + 1)⁻¹)).sub
    (dilate_compact (by positivity : 0 < (n : ℝ) + 1))

lemma cutoff_zero (n : ℕ) : cutoff n =ᶠ[𝓝 0] fun _ ↦ 0 := by
  filter_upwards [dilate_zero ((n : ℝ) + 1)⁻¹, dilate_zero (n + 1)] with x he hf
  rw [cutoff, he, hf, sub_self]

lemma cutoff_norm (n : ℕ) (x : X) : ‖cutoff n x‖ ≤ 1 := by
  rw [cutoff, Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨(sub_le_self _ bump.nonneg).trans bump.le_one,
    (sub_le_self _ bump.nonneg).trans bump.le_one⟩

lemma cutoff_limit {x : X} (hx : x ≠ 0) :
    ∀ᶠ n in atTop, cutoff n =ᶠ[𝓝 x] fun _ ↦ 1 := by
  have hp := norm_pos_iff.mpr hx
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (eventually_gt_atTop ‖x‖),
    ht.eventually (eventually_gt_atTop (2 / ‖x‖))] with n hn hm
  have ha : 0 < (n : ℝ) + 1 := by positivity
  have hf : ‖((n : ℝ) + 1)⁻¹ • x‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_lt_iff₀ ha]
    linarith
  have hg : 2 < ‖((n : ℝ) + 1) • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    linarith [(div_lt_iff₀ hp).mp hm]
  have hc (a : ℝ) : Continuous (fun y : X ↦ ‖a • y‖) := by fun_prop
  filter_upwards [((hc _).tendsto x).eventually (gt_mem_nhds hf),
    ((hc _).tendsto x).eventually (lt_mem_nhds hg)] with y h₁ h₂
  rw [cutoff, dilate, dilate, inside h₁, outside h₂, sub_zero]


private lemma uniform : ∃ K : ℝ, 0 ≤ K ∧ ∀ a : ℝ, ∀ x v : X,
    ‖fderiv ℝ (dilate a) x v‖ * ‖x‖ ≤ K * ‖v‖ := by
  let g (x : X) := ‖fderiv ℝ (⇑bump) x‖ * ‖x‖
  have hc : Continuous g := (smooth.continuous_fderiv (by simp)).norm.mul continuous_norm
  have hk : HasCompactSupport g := (bump.hasCompactSupport.fderiv ℝ).norm.mul_right
    (f' := fun x ↦ ‖x‖)
  obtain ⟨K, hK⟩ := hk.exists_bound_of_continuous hc
  refine ⟨K, (norm_nonneg _).trans (hK 0), fun a x v ↦ ?_⟩
  have hh : fderiv ℝ (dilate a) x v = fderiv ℝ (⇑bump) (a • x) (a • v) := by
    have h := (smooth.differentiable (by simp) (a • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul a)
    exact DFunLike.congr_fun h.fderiv v
  rw [hh]
  calc
    _ ≤ ‖fderiv ℝ (⇑bump) (a • x)‖ * ‖a • v‖ * ‖x‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = g (a • x) * ‖v‖ := by simp only [g, norm_smul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hK _)) (norm_nonneg _)

lemma cutoff_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∀ x : X, x ≠ 0 → ∀ v : X,
    ‖fderiv ℝ (cutoff n) x v‖ ≤ K * ‖v‖ / ‖x‖ := by
  obtain ⟨K, hK, h⟩ := uniform
  refine ⟨2 * K, by positivity, fun n x hx v ↦ ?_⟩
  rw [le_div_iff₀ (norm_pos_iff.mpr hx)]
  unfold cutoff
  rw [fderiv_fun_sub ((dilate_smooth _).differentiable (by simp) _)
    ((dilate_smooth _).differentiable (by simp) _), sub_apply]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)).trans ?_
  rw [add_mul]
  linarith [h ((n : ℝ) + 1)⁻¹ x v, h ((n : ℝ) + 1) x v]

end QM.Schrodinger.Dirac
end
