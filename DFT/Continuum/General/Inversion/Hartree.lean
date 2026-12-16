/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Hartree monopole at infinity

A continuous density with a finite absolute first moment and vanishing
radius-weighted density has the total mass as its Coulomb coefficient.
The singular part is translated to a fixed ball before passing to the limit.

## Main results

* `hartree_tail` gives the Coulomb coefficient without symmetry assumptions.
-/

namespace DFT.Continuum.General.Inversion.Molecular

open Filter MeasureTheory Bornology Topology Metric Set
noncomputable section

local notation "X" => EuclideanSpace ℝ (Fin 3)

/-- Hartree potential in atomic units. -/
def hartree (ρ : X → ℝ) (x : X) := ∫ y, ρ y / ‖x - y‖

lemma shifted_norm (a : X) :
    Tendsto (fun x : X => ‖x - a‖) (cobounded X) atTop := by
  apply tendsto_atTop_mono _ (tendsto_atTop_add_const_right _ (-‖a‖) tendsto_norm_cobounded_atTop)
  intro x
  linarith [norm_le_norm_sub_add x a]

/-- Every fixed point charge contributes its full charge to the far field. -/
lemma radius_ratio (a : X) :
    Tendsto (fun x : X => ‖x‖ / ‖x - a‖) (cobounded X) (𝓝 1) := by
  apply tendsto_sub_nhds_zero_iff.mp
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_
    (tendsto_const_nhds (x := ‖a‖) |>.div_atTop (shifted_norm a))
  filter_upwards [(shifted_norm a).eventually (eventually_gt_atTop 0)] with x hx
  simp only [Function.comp_apply]
  rw [div_sub_one hx.ne', abs_div, abs_of_pos hx]
  exact div_le_div_of_nonneg_right (by simpa using abs_norm_sub_norm_le x (x - a)) hx.le

private def near (z : X) := (ball (0 : X) 1).indicator (fun z => ‖z‖⁻¹) z

private def far (z : X) := ‖z‖⁻¹ - near z

private lemma near_int : Integrable near := by
  apply (integrable_indicator_iff measurableSet_ball).mpr
  refine integrableOn_ball_of_norm_le_rpow (by simp) (C := 1) (α := 1) (by norm_num)
    (.of_forall fun x => ?_) (by fun_prop)
  simp [Real.rpow_neg, norm_nonneg]

private lemma far_bound (z : X) : ‖far z‖ ≤ 1 := by
  by_cases h : z ∈ ball (0 : X) 1
  · simp [far, near, h]
  simp only [far, near, indicator_of_notMem h, sub_zero, norm_inv, norm_norm]
  exact inv_le_one_of_one_le₀ (by simpa using h)

private lemma far_zero (y : X) :
    Tendsto (fun x : X => far (y - x)) (cobounded X) (𝓝 0) := by
  apply (tendsto_inv_atTop_zero.comp (shifted_norm y)).congr'
  filter_upwards [(shifted_norm y).eventually (eventually_ge_atTop 1)] with x hx
  have hh : y - x ∉ ball (0 : X) 1 := by simpa [norm_sub_rev] using hx
  simp [far, near, hh, norm_sub_rev]

variable {ρ : X → ℝ}

private def errorWeight (ρ : X → ℝ) (x y : X) := (‖x‖ - ‖x - y‖) * ρ y

private lemma weight_bound (ρ : X → ℝ) (x y : X) :
    ‖errorWeight ρ x y‖ ≤ ‖‖y‖ * ρ y‖ := by
  rw [errorWeight, norm_mul, norm_mul, norm_norm, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (by simpa using abs_norm_sub_norm_le x (x - y)) (norm_nonneg _)

private lemma weighted_bounded (hc : Continuous ρ)
    (ht : Tendsto (fun y => ‖y‖ * ρ y) (cobounded X) (𝓝 0)) :
    ∃ C : ℝ, ∀ y, ‖‖y‖ * ρ y‖ ≤ C := by
  rw [cobounded_eq_cocompact] at ht
  obtain ⟨s, hs, h⟩ := mem_cocompact.mp (ht.norm.eventually
    (ge_mem_nhds (by simp : ‖(0 : ℝ)‖ < 1)))
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn (continuous_norm.mul hc).continuousOn
  refine ⟨max C 1, fun y => ?_⟩
  by_cases hy : y ∈ s
  · exact (hC y hy).trans (le_max_left _ _)
  · exact le_max_of_le_right (h hy)

private def innerPart (ρ : X → ℝ) (x z : X) := near z * errorWeight ρ x (z + x)

private def outerPart (ρ : X → ℝ) (x y : X) := far (y - x) * errorWeight ρ x y

private lemma inner_meas (hc : Continuous ρ) (x : X) :
    AEStronglyMeasurable (innerPart ρ x) volume := by
  apply Measurable.aestronglyMeasurable
  have hn : Measurable near := (measurable_norm.inv).indicator measurableSet_ball
  unfold innerPart errorWeight
  fun_prop

private lemma outer_meas (hc : Continuous ρ) (x : X) :
    AEStronglyMeasurable (outerPart ρ x) volume := by
  apply Measurable.aestronglyMeasurable
  have hn : Measurable near := (measurable_norm.inv).indicator measurableSet_ball
  unfold outerPart far errorWeight
  fun_prop

private lemma inner_bound {C : ℝ} (hb : ∀ y, ‖‖y‖ * ρ y‖ ≤ C) (x z : X) :
    ‖innerPart ρ x z‖ ≤ ‖near z‖ * C := by
  rw [innerPart, norm_mul]
  exact mul_le_mul_of_nonneg_left ((weight_bound _ _ _).trans (hb _)) (norm_nonneg _)

private lemma outer_bound (ρ : X → ℝ) (x y : X) : ‖outerPart ρ x y‖ ≤ ‖‖y‖ * ρ y‖ := by
  rw [outerPart, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (far_bound _)).trans (weight_bound _ _ _)

private lemma inner_zero (hc : Continuous ρ)
    (ht : Tendsto (fun y => ‖y‖ * ρ y) (cobounded X) (𝓝 0)) :
    Tendsto (fun x => ∫ z, innerPart ρ x z) (cobounded X) (𝓝 0) := by
  obtain ⟨C, hC⟩ := weighted_bounded hc ht
  rw [← integral_zero X ℝ (μ := volume)]
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖near z‖ * C)
    (.of_forall (inner_meas hc)) (.of_forall fun x => .of_forall (inner_bound hC x))
    (near_int.norm.mul_const C)
  filter_upwards with z
  have hs : Tendsto (fun x : X => z + x) (cobounded X) (cobounded X) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    simpa only [sub_neg_eq_add, add_comm z] using shifted_norm (-z)
  have he : Tendsto (fun x => errorWeight ρ x (z + x)) (cobounded X) (𝓝 0) :=
    squeeze_zero_norm (fun x => weight_bound _ _ _)
      (tendsto_zero_iff_norm_tendsto_zero.mp (ht.comp hs))
  simpa only [innerPart, mul_zero] using he.const_mul (near z)

private lemma outer_zero (hc : Continuous ρ) (hm : Integrable (fun y => ‖y‖ * ρ y)) :
    Tendsto (fun x => ∫ y, outerPart ρ x y) (cobounded X) (𝓝 0) := by
  rw [← integral_zero X ℝ (μ := volume)]
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖‖y‖ * ρ y‖)
    (.of_forall (outer_meas hc)) (.of_forall fun x => .of_forall (outer_bound ρ x)) hm.norm
  filter_upwards with y
  exact (far_zero y).zero_mul_isBoundedUnder_le (g := fun x => errorWeight ρ x y) ⟨‖‖y‖ * ρ y‖,
    eventually_map.mpr (.of_forall fun x => weight_bound ρ x y)⟩

/-- The Hartree coefficient is the mass, without spherical symmetry. -/
theorem hartree_tail (hc : Continuous ρ) (hi : Integrable ρ)
    (hm : Integrable (fun y => ‖y‖ * ρ y))
    (ht : Tendsto (fun y => ‖y‖ * ρ y) (cobounded X) (𝓝 0)) :
    Tendsto (fun x => ‖x‖ * hartree ρ x) (cobounded X) (𝓝 (∫ y, ρ y)) := by
  obtain ⟨C, hC⟩ := weighted_bounded hc ht
  have h := (tendsto_const_nhds (x := ∫ y, ρ y)).add ((inner_zero hc ht).add (outer_zero hc hm))
  rw [zero_add, add_zero] at h
  apply h.congr'
  filter_upwards with x
  have hi₀ : Integrable (innerPart ρ x) :=
    (near_int.norm.mul_const C).mono' (inner_meas hc x) (.of_forall (inner_bound hC x))
  have hi₁ := (measurePreserving_sub_right volume x).integrable_comp_of_integrable hi₀
  simp only [Function.comp_def] at hi₁
  have ho : Integrable (outerPart ρ x) :=
    hm.norm.mono' (outer_meas hc x) (.of_forall (outer_bound ρ x))
  have ht' : Integrable (fun y => innerPart ρ x (y - x) + outerPart ρ x y) := hi₁.add ho
  rw [← integral_sub_right_eq_self (innerPart ρ x) x, ← integral_add hi₁ ho,
    ← integral_add hi ht', hartree, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure X) x] with y hy
  simp only [innerPart, outerPart, far, errorWeight, sub_add_cancel, norm_sub_rev y x]
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy.symm)
  field_simp
  ring

end

end DFT.Continuum.General.Inversion.Molecular
