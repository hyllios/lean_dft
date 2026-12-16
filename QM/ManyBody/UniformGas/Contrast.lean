/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Deficit

/-!
# Error from intermediate density values

## Main results

* `contrast_bounds` and `contrast_pos` describe the loss of the completion bound.
* `contrast_error` controls the absolute deviation from the local expression.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real Topology
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

variable {ρ : X → ℝ} {c t : ℝ}

/-- Excess in the completion estimate, before multiplication by the bulk coefficient. -/
def contrast (c t : ℝ) := deficit c t - t ^ (4 / 3 : ℝ)

private lemma split_power (ht : 0 ≤ t) : t ^ (4 / 3 : ℝ) = t * t ^ (1 / 3 : ℝ) := by
  rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num,
    Real.rpow_add_of_nonneg ht zero_le_one (by norm_num), Real.rpow_one]

/-- Every strictly intermediate value incurs a positive loss in this estimate. -/
theorem contrast_pos (ht : 0 < t) (hu : t < c) : 0 < contrast c t := by
  have hp := sub_pos.mpr hu
  have hc := ht.trans hu
  have h₁ := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ht.le hu
    (by norm_num : (0 : ℝ) < 1 / 3)) ht
  have h₂ := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hp.le (sub_lt_self c ht)
    (by norm_num : (0 : ℝ) < 1 / 3)) hp
  rw [contrast, deficit, split_power hc.le, split_power ht.le, split_power hp.le]
  linarith

private lemma tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 4 - b ^ 4 ≤ 4 / 3 * a * (a ^ 3 - b ^ 3) := by
  have h : 0 ≤ (a - b) ^ 2 * (a ^ 2 + 2 * a * b + 3 * b ^ 2) := by positivity
  linarith

lemma deficit_bound (ht : 0 ≤ t) (hu : t ≤ c) :
    deficit c t ≤ 4 / 3 * c ^ (1 / 3 : ℝ) * t := by
  have hc := ht.trans hu
  have hh := sub_nonneg.mpr hu
  have h := tangent (Real.rpow_nonneg hc (1 / 3)) (Real.rpow_nonneg hh (1 / 3))
  rw [← four_thirds (Real.rpow_nonneg hc _), ← four_thirds (Real.rpow_nonneg hh _),
    third hc, third hh, sub_sub_cancel] at h
  exact h

/-- A symmetric bound which vanishes at both ends of the density interval. -/
theorem contrast_bounds (ht : 0 ≤ t) (hu : t ≤ c) :
    0 ≤ contrast c t ∧ contrast c t ≤ 4 / 3 * c ^ (1 / 3 : ℝ) * min t (c - t) := by
  have hh := sub_nonneg.mpr hu
  have hc := ht.trans hu
  have he := Real.add_rpow_le_rpow_add ht hh (by norm_num : (1 : ℝ) ≤ 4 / 3)
  rw [add_sub_cancel] at he
  rw [contrast, deficit, mul_min_of_nonneg _ _ (by positivity)]
  refine ⟨by linarith, le_min ?_ ?_⟩
  · exact (sub_le_self _ (Real.rpow_nonneg ht _)).trans (deficit_bound ht hu)
  · have h := deficit_bound hh (sub_le_self c ht)
    rw [deficit, sub_sub_cancel] at h
    linarith [Real.rpow_nonneg hh (4 / 3)]

lemma contrast_integrable (h : Profile ρ) (hs : Bornology.IsBounded (Function.support ρ))
    (ht : ∀ᵐ x, ContinuousAt ρ x) (hc : 0 < c) (hb : ∀ x, ρ x ≤ c) :
    Integrable (fun x ↦ contrast c (ρ x)) :=
  (deficit_integrable h hs ht hc hb).sub h.power

/-- Absolute LDA error for every sufficiently large multiplier, in both coordinate systems. -/
theorem contrast_error (h : Profile ρ) (hs : Bornology.IsBounded (Function.support ρ))
    (ht : ∀ᵐ x, ContinuousAt ρ x) (hc : 0 < c) (hb : ∀ x, ρ x ≤ c)
    {b : ℝ} (he : |bulk| * (∫ x, contrast c (ρ x)) < b) :
    ∀ᶠ n in atTop,
      |normalized ρ n - bulk * (∫ x, ρ x ^ (4 / 3 : ℝ))| < b ∧
      |search (measure (slow ρ n)) / n - bulk * (∫ x, ρ x ^ (4 / 3 : ℝ))| < b := by
  have hp : 0 < b := lt_of_le_of_lt (mul_nonneg (abs_nonneg _)
    (integral_nonneg fun x ↦ (contrast_bounds (h.nonneg x) (hb x)).1)) he
  let a := bulk * (∫ x, ρ x ^ (4 / 3 : ℝ))
  have hl : a - b < bulk * (∫ x, deficit c (ρ x)) := by
    unfold contrast at he
    rw [abs_of_neg bounds.2, integral_sub (deficit_integrable h hs ht hc hb) h.power] at he
    unfold a
    linarith
  filter_upwards [eventually_gt_atTop 0, profile_lower h hs ht hc hb hl,
    high_density h (show a < a + b from lt_add_of_pos_right _ hp)] with n hn h₁ h₂
  rw [slow_energy h hn, ← normalized, and_self, abs_lt]
  change normalized ρ n < a + b at h₂
  change -b < normalized ρ n - a ∧ normalized ρ n - a < b
  constructor <;> linarith

end QM.ManyBody.UniformGas
end
