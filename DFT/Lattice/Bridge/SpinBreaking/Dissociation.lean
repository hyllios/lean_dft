/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SpinBreaking.Minimum
import DFT.Lattice.Bridge.SpinBreaking.Observables

/-!
# Dissociation of the restricted, unrestricted and exact dimer

The unrestricted solution recovers half the leading energy gain.
It has the right limiting double occupation but a finite triplet
component. The exact singlet reaches the limit through a finite
doubles amplitude.

## Main results

* `dissociation` compares the energy scales.
* `dissociation_data` compares the limiting observables and amplitude.
-/

namespace DFT.Lattice.Bridge.SpinBreaking

noncomputable section
open Real Matrix HubbardDimer
open scoped ComplexConjugate
open Filter Topology

variable {U : ℝ} (hu : 0 < U)
include hu

lemma at_zero : cH 0 U = U := by simp [cH,sqrt_sq hu.le]

lemma broken_eventually : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ 2*t < U := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < U/2 by positivity))] with t ht he
  exact ⟨ht,by linarith⟩

lemma exact_gain {t : ℝ} (ht : 0 < t) : E0 t U / t^2 = -8/(U+cH t U) := by
  have hc := cH_nonneg (t := t) (U := U)
  unfold E0
  field_simp
  linarith [cH_sq (t := t) (U := U)]

theorem dissociation :
    Tendsto (fun t => (trial 1 0).energy t U) (𝓝[>] 0) (𝓝 (U/2)) ∧
    Tendsto (fun t => minimum t U/t^2) (𝓝[>] 0) (𝓝 (-2/U)) ∧
    Tendsto (fun t => E0 t U/t^2) (𝓝[>] 0) (𝓝 (-4/U)) := by
  refine ⟨?_,?_,?_⟩
  · have hh : Continuous (fun t : ℝ => U/2-2*t) := by fun_prop
    have he := hh.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
    simpa [trial_energy] using he
  · apply tendsto_const_nhds.congr'
    filter_upwards [broken_eventually hu] with t ht
    rw [minimum_formula,ite_eq_right (not_le.mpr ht.2)]
    have hp := ht.1
    field_simp
  have hc : ContinuousAt (fun t => -8/(U+cH t U)) 0 := by
    have hp : U + cH 0 U ≠ 0 := by rw [at_zero hu]; positivity
    exact (continuousAt_const (y := (-8 : ℝ))).div
      (show ContinuousAt (fun t => U+cH t U) 0 by unfold cH; fun_prop) hp
  have he := hc.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  rw [at_zero hu,show -8/(U+U) = -4/U by field_simp; ring] at he
  apply he.congr'
  filter_upwards [broken_eventually hu] with t ht
  exact (exact_gain hu ht.1).symm

lemma optimum_zero : Tendsto (fun t => optimum t U) (𝓝[>] 0) (𝓝 0) := by
  have hh : Continuous (fun t : ℝ => 2*t/U) := by fun_prop
  have he := hh.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  rw [mul_zero,zero_div] at he
  apply he.congr'
  filter_upwards [broken_eventually hu] with t ht
  rw [optimum,ite_eq_right (not_le.mpr ht.2)]

theorem dissociation_data :
    Tendsto (fun t => (best t U).ionic) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => (best t U).spin) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t => exactDouble t U) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => amplitude t U) (𝓝[>] 0) (𝓝 (-1)) := by
  have hh := (optimum_zero hu).pow 2
  rw [show (0 : ℝ)^2 = 0 by norm_num] at hh
  have hc : Tendsto (fun t => cH t U) (𝓝[>] 0) (𝓝 U) := by
    have h : Continuous (fun t => cH t U) := by unfold cH; fun_prop
    simpa [at_zero hu] using h.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  refine ⟨?_,?_,?_,?_⟩
  · simpa [best,trial_ionic] using hh.div_const 2
  · have hs := hh.const_sub 1
    rw [sub_zero] at hs
    apply hs.congr'
    filter_upwards [broken_eventually hu] with t ht
    obtain ⟨hd,he,_⟩ := determinant_min ht.1 hu.le
    exact (optimal_data ht.1 hu.le hd he).2.2.2.2.symm
  · have he := ((tendsto_const_nhds (x := U)).div hc hu.ne').const_sub 1
    simpa [exactDouble,hu.ne'] using he.div_const 2
  · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have he := hc.add (ht.const_mul 4)
    rw [mul_zero,add_zero] at he
    have ha := (tendsto_const_nhds (x := -U)).div he hu.ne'
    rw [neg_div,div_self hu.ne'] at ha
    exact ha

end

end DFT.Lattice.Bridge.SpinBreaking
