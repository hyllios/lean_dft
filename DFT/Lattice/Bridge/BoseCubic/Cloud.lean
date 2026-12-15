/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseCubic.Heat
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Bulk thermal density and saturation on the cubic lattice

## Main results

* `saturation` gives the finite positive critical density as the gap closes.
* `strict` gives strict decrease all the way to the zero-gap endpoint.
-/

namespace DFT.Lattice.Bridge.BoseCloud.Cubic

open QM.ManyBody.BoseMode Filter Topology Set Real
noncomputable section

/-- Boltzmann factor for the gap in the term of index m + 1. -/
def weight (β e : ℝ) (m : ℕ) := exp (-(time β m * e))

def term (β e : ℝ) (m : ℕ) := weight β e m * heat (time β m) ^ 3

def cloud (β e : ℝ) := ∑' m, term β e m

variable {β e : ℝ} (hb : 0 < β)

lemma term_pos (β e : ℝ) (m : ℕ) : 0 < term β e m :=
  mul_pos (exp_pos _) (pow_pos (heat_pos _) _)

include hb

private lemma majorant (he : 0 ≤ e) (m : ℕ) : term β e m ≤ heat (time β m) ^ 3 := by
  apply mul_le_of_le_one_left (pow_nonneg (heat_pos _).le _)
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (time_pos hb m).le he))

lemma summable (he : 0 ≤ e) : Summable (term β e) :=
  Summable.of_nonneg_of_le (fun m ↦ (term_pos _ _ m).le) (majorant hb he) (summable_cubes hb)

theorem critical_pos : 0 < cloud β 0 :=
  (summable hb le_rfl).tsum_pos (fun m ↦ (term_pos _ _ m).le) 0 (term_pos _ _ _)

theorem strict : StrictAntiOn (cloud β) (Ici 0) := by
  intro a ha b hb' hab
  have hh (m : ℕ) : term β b m < term β a m :=
    mul_lt_mul_of_pos_right (exp_lt_exp.mpr
      (neg_lt_neg (mul_lt_mul_of_pos_left hab (time_pos hb m)))) (pow_pos (heat_pos _) _)
  exact (summable hb hb').tsum_lt_tsum (fun m ↦ (hh m).le) (hh 0) (summable hb ha)

theorem continuous_cloud : ContinuousOn (cloud β) (Ici 0) := by
  intro e _
  refine tendsto_tsum_of_dominated_convergence (f := fun x ↦ term β x)
    (summable_cubes hb) (fun m ↦ ?_) ?_
  · apply ContinuousAt.continuousWithinAt
    unfold term weight
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with x hx m
    rw [Real.norm_of_nonneg (term_pos _ _ _).le]
    exact majorant hb hx m

theorem saturation : Tendsto (cloud β) (𝓝[>] 0) (𝓝 (cloud β 0)) :=
  (continuous_cloud hb 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self

lemma decay : Tendsto (cloud β) atTop (𝓝 0) := by
  have ht (m : ℕ) : Tendsto (fun x ↦ term β x m) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (time_pos hb m))
    simpa [Function.comp_def, term, weight] using hh.mul_const (heat (time β m) ^ 3)
  have he := tendsto_tsum_of_dominated_convergence (f := fun x ↦ term β x) (g := fun _ ↦ 0)
    (summable_cubes hb) ht (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx m
      rw [Real.norm_of_nonneg (term_pos _ _ _).le]
      exact majorant hb hx m)
  simpa only [tsum_zero] using! he

/-- The profile used to solve the bulk number equation. -/
def bulk (hb : 0 < β) : Profile where
  D := cloud β
  nonneg := fun e _ ↦ tsum_nonneg fun m ↦ (term_pos β e m).le
  anti := (strict hb).antitoneOn.mono Ioi_subset_Ici_self
  cont := (continuous_cloud hb).mono Ioi_subset_Ici_self
  decay := decay hb

end
end DFT.Lattice.Bridge.BoseCloud.Cubic
