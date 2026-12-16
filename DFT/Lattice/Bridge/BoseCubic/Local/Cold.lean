/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Lattice.Bridge.BoseCubic.Cloud

/-!
# Cooling the ideal critical density

## Main results

* `critical_cooling` proves that every fixed positive depletion eventually
  lies above the critical density as the temperature decreases.
-/

noncomputable section

namespace DFT.Lattice.Bridge.BoseCloud.Cubic.Local

open Filter Topology Real Set

variable {β ρ U : ℝ}

private lemma heat_cooling : Tendsto heat atTop (𝓝 0) := by
  have ht := ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 16)).const_div_atTop π).sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun s ↦ 2 * √(π / (16 * s))) ?_
    (Eventually.of_forall fun s ↦ (heat_pos s).le) ?_
  · simpa using ht.const_mul 2
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using heat_bound hx

private lemma term_le (hb : 1 ≤ β) (m : ℕ) : term β 0 m ≤ term 1 0 m := by
  simp only [term, weight, mul_zero, neg_zero, exp_zero, one_mul]
  apply pow_le_pow_left₀ (heat_pos _).le
  apply intervalIntegral.integral_mono_on zero_le_one
    ((continuous_kernel _).intervalIntegrable _ _)
    ((continuous_kernel _).intervalIntegrable _ _)
  intro x _
  refine exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ?_) (band_nonneg _))
  exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem critical_cooling : Tendsto (fun β ↦ cloud β 0) atTop (𝓝 0) := by
  have ht (m : ℕ) : Tendsto (fun β ↦ term β 0 m) atTop (𝓝 0) := by
    have hh : Tendsto (fun β ↦ time β m) atTop atTop :=
      tendsto_id.atTop_mul_const (by positivity)
    simpa [term, weight, Function.comp_def] using (heat_cooling.comp hh).pow 3
  have hs := tendsto_tsum_of_dominated_convergence (g := fun _ ↦ 0)
    (summable zero_lt_one le_rfl) ht (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hb m
      rw [Real.norm_of_nonneg (term_pos _ _ _).le]
      exact term_le hb m)
  simpa only [tsum_zero] using! hs

end DFT.Lattice.Bridge.BoseCloud.Cubic.Local
