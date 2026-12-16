/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SpinBreaking.FieldRay

/-!
# Exact static staggered susceptibility

Only continuity of the binding energy at zero field is needed.
The field enters the moment through an explicit linear factor.

## Main results

* `field_continuous` controls the positive root at zero field.
* `response_deriv` differentiates the exact ground moment.
-/

namespace DFT.Lattice.Bridge.SpinBreaking

noncomputable section
open Real Matrix HubbardDimer
open scoped ComplexConjugate
open Filter Topology

def susceptibility (t U : ℝ) := 2*(U+J t U)/(J t U*(U+2*J t U))

lemma staggered_zero (t U : ℝ) : staggered t U 0 = 0 := by
  simp [staggered,tripletRatio]

variable {t U : ℝ} (ht : 0 < t) (hu : 0 < U)
include ht hu

theorem field_continuous : ContinuousAt (binding t U) 0 := by
  rw [ContinuousAt,binding_zero ht hu]
  have hs : Tendsto (fun h : ℝ => J t U+|h|) (𝓝 0) (𝓝 (J t U)) := by
    simpa using ((continuousAt_id (x := (0 : ℝ))).abs.tendsto.const_add (J t U))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun h => (field_spec ht hu h).1.1) (fun h => (field_spec ht hu h).1.2)

lemma origin_value :
    2/(binding t U 0*mixing t U 0) = susceptibility t U := by
  have hj := gap_positive ht U
  rw [mixing,ionicRatio,tripletRatio,binding_zero ht hu,susceptibility]
  have he : (2*t/(U+J t U))^2 = J t U/(U+J t U) := by
    field_simp
    linarith [gap_eq t U]
  rw [he,zero_div,zero_pow (by decide : 2 ≠ 0),add_zero]
  have hr : 1+J t U/(U+J t U) = (U+2*J t U)/(U+J t U) := by field_simp; ring
  rw [hr]
  field_simp

theorem response_deriv : HasDerivAt (staggered t U) (susceptibility t U) 0 := by
  have hc := field_continuous ht hu
  have hj := binding_pos ht hu 0
  have hi : ContinuousAt (ionicRatio t U) 0 :=
    (continuousAt_const (y := 2*t)).div ((continuousAt_const (y := U)).add hc)
      (add_pos hu hj).ne'
  have hb : ContinuousAt (tripletRatio t U) 0 := continuousAt_id.div hc hj.ne'
  have hm : ContinuousAt (mixing t U) 0 :=
    (continuousAt_const.add (hi.pow 2)).add (hb.pow 2)
  have hd : ContinuousAt (fun h => 2/(binding t U h * mixing t U h)) 0 :=
    (continuousAt_const (y := (2 : ℝ))).div (hc.mul hm) (mul_pos hj (mix_positive t U 0)).ne'
  rw [hasDerivAt_iff_tendsto_slope,← origin_value ht hu]
  apply (hd.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with h hn
  change h ≠ 0 at hn
  rw [slope_def_field,staggered_zero,sub_zero,sub_zero,staggered,tripletRatio]
  have := binding_pos ht hu h
  have := mix_positive t U h
  field_simp

end

end DFT.Lattice.Bridge.SpinBreaking
