/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SpinBreaking.Projection
import DFT.Lattice.Bridge.SpinBreaking.Dissociation

/-!
# Projection after variation

The optimum ratio of the projected state differs from the
unrestricted Hartree–Fock bond order. Their difference is
cubic in the hopping near dissociation.

## Main results

* `intrinsic_order` gives the polarized intrinsic determinant.
* `penalty_formula` and `penalty_limit` quantify the sixth-order error.
-/

namespace DFT.Lattice.Bridge.SpinBreaking

noncomputable section
open Real Matrix HubbardDimer
open scoped ComplexConjugate
open Filter Topology

variable {t U : ℝ} (ht : 0 < t) (hu : 0 < U)

include ht in
theorem ground_line (U : ℝ) :
    hubDGround t U = (4*t/nH t U) • line (ratio t U) := by
  have hn := nH_pos (U := U) ht.ne'
  have hp := plus_pos ht U
  ext i
  fin_cases i <;>
    norm_num [hubDGround,line,ratio] <;> field_simp <;>
    linarith [cH_sq (t := t) (U := U)]

include ht hu in
theorem intrinsic_order : 0 < distortion (ratio t U) := by
  obtain ⟨hp,hl⟩ := ratio_range ht hu.le
  have he : 4*t ≤ cH t U := by
    nlinarith [cH_nonneg (t := t) (U := U),cH_sq (t := t) (U := U),sq_nonneg U]
  have hr : ratio t U < 1 := (div_lt_one (plus_pos ht U)).mpr (by linarith)
  exact sqrt_pos.mpr (by nlinarith)

include ht hu in
lemma ratio_diff :
    2*t/U - ratio t U = 32*t^3/(U*(U+cH t U)^2) := by
  have hp := plus_pos ht U
  rw [ratio]
  field_simp
  linear_combination 2*cH_sq (t := t) (U := U)

def excess (t U : ℝ) := (projected (optimum t U)).energy t U - E0 t U

include ht in
theorem penalty_formula (hb : 2 * t < U) :
    excess t U = 512*t^6/((U^2+4*t^2)*(U+cH t U)^3) := by
  have hp := plus_pos ht U
  have hU : 0 < U := by linarith
  rw [excess,after_projection ht,optimum,ite_eq_right (not_le.mpr hb),ratio_diff ht hU]
  field_simp
  ring

include ht hu in
theorem penalty_pos : 0 < excess t U := by
  rcases le_or_gt U (2*t) with h|h
  · have hm := intrinsic_order ht hu
    have hn : (1 : ℝ) ≠ ratio t U := by
      intro he
      simp [distortion,← he] at hm
    rw [excess,optimum,ite_eq_left h]
    exact sub_pos.mpr ((variation ht hu.le).2.2 1 hn)
  rw [penalty_formula ht h]
  have hp := plus_pos ht U
  positivity

include hu in
theorem penalty_limit :
    Tendsto (fun t => excess t U / t^6) (𝓝[>] 0) (𝓝 (64/U^5)) := by
  have hp : (U^2+4*(0 : ℝ)^2)*(U+cH 0 U)^3 ≠ 0 := by rw [at_zero hu]; positivity
  have hc : ContinuousAt (fun t => 512/((U^2+4*t^2)*(U+cH t U)^3)) 0 :=
    (continuousAt_const (y := (512 : ℝ))).div
      (show ContinuousAt (fun t => (U^2+4*t^2)*(U+cH t U)^3) 0 by unfold cH; fun_prop) hp
  have he := hc.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  have hn : 512/((U^2+4*(0:ℝ)^2)*(U+cH 0 U)^3) = 64/U^5 := by
    rw [at_zero hu]
    field_simp
    ring
  rw [hn] at he
  apply he.congr'
  filter_upwards [broken_eventually hu] with t ht
  rw [penalty_formula ht.1 ht.2]
  have h := ht.1
  have hq := plus_pos h U
  field_simp

end

end DFT.Lattice.Bridge.SpinBreaking
