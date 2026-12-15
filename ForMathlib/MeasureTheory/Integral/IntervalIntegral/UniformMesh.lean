/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Uniform quadrature on the unit interval

## Main results

* `intervalIntegral.tendsto_rightEndpoint` integrates a continuous real
  function by the means of its values at the right endpoints.
-/

namespace intervalIntegral

open MeasureTheory Filter Set Topology

/-- Uniform right-endpoint means converge to the integral on the unit interval. -/
theorem tendsto_rightEndpoint {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (((k + 1 : ℕ) : ℝ) / n))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / 2) (half_pos hε)
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hd)] with n hn hδ
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  let a (k : ℕ) := (k : ℝ) / n
  have hstep (k : ℕ) : a (k+1) - a k = 1 / (n : ℝ) := by
    simp [a, add_div]
  have hlo (k : ℕ) : 0 ≤ a k := div_nonneg (by positivity) hp.le
  have hup (k : ℕ) (hk : k < n) : a (k+1) ≤ 1 :=
    (div_le_one hp).mpr (by exact_mod_cast hk)
  have hm (k : ℕ) : a k ≤ a (k+1) := sub_nonneg.mp ((hstep k).symm ▸ (one_div_pos.mpr hp).le)
  have hi (k : ℕ) (hk : k < n) : IntervalIntegrable f volume (a k) (a (k+1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (hm k)]
    exact hf.mono (Icc_subset_Icc (hlo k) (hup k hk))
  have hs := sum_integral_adjacent_intervals hi
  rw [show a 0 = 0 by simp [a], show a n = 1 by exact div_self hp.ne'] at hs
  rw [dist_eq_norm, ← hs, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (g := fun _ => ε / 2 * (1 / (n : ℝ))) ?_)) ?_
  · intro k hk
    have hu' := hup k (Finset.mem_range.mp hk)
    have he : 1 / (n : ℝ) * f (a (k+1)) = ∫ _ in a k..a (k+1), f (a (k+1)) := by
      rw [integral_const, hstep, smul_eq_mul]
    change ‖1 / (n : ℝ) * f (a (k+1)) - _‖ ≤ _
    rw [he, ← integral_sub intervalIntegrable_const (hi k (Finset.mem_range.mp hk))]
    have hlen : |a (k+1) - a k| = 1 / (n : ℝ) := by rw [hstep, abs_of_pos (one_div_pos.mpr hp)]
    rw [← hlen]
    apply norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le (hm k)] at hx
    rw [← dist_eq_norm]
    apply le_of_lt
    apply hu _ ⟨hlo _, hu'⟩ x ⟨(hlo k).trans hx.1.le, hx.2.trans hu'⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact (sub_le_sub_left hx.1.le _).trans_lt ((hstep k).trans_lt hδ)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  linarith

end intervalIntegral
