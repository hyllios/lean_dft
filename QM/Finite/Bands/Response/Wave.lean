/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Response.Telescope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A uniform long-wavelength limit in the metal

After multiplication by the mesh factor tending to pi,
the error is controlled by inverse temperature alone.

## Main results

* `wave_bounds` holds at every size and positive inverse temperature.
* `wave_limit` allows arbitrary joint growth of size and inverse temperature.
-/

namespace QM.Finite.Bands.Response

noncomputable section
open Matrix Real QM.Finite
open scoped Matrix.Norms.L2Operator

variable {β x y : ℝ}

namespace Metal

variable {n j : ℕ}
open Filter Topology

def remainder (n : ℕ) (β : ℝ) :=
  ∑ j ∈ Finset.range n, (1-velocity n j)*pair n β j

lemma exact_wave (n : ℕ) (β : ℝ) :
    factor n * wave n β = 1/2-fermi β (level n n) +
      4*sin (step n)*remainder n β + 2*sin (step n)*diag n β n := by
  rw [← weighted_sum,remainder,Finset.mul_sum]
  have hs : (∑ j ∈ Finset.range n, 4*sin (step n)*(1-velocity n j)*pair n β j) =
      4*sin (step n)*(∑ j ∈ Finset.range n, pair n β j) -
        ∑ j ∈ Finset.range n, 4*sin (step n)*velocity n j*pair n β j := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [← mul_assoc (4*sin (step n)) (1-_)]
  rw [hs,factor,wave]
  have := size_pos n
  field_simp
  ring

theorem wave_bounds (hb : 0 < β) (n : ℕ) :
    1/2-1/β ≤ factor n * wave n β ∧ factor n * wave n β ≤ 1/2+π*(4/β) := by
  have hr : 0 ≤ remainder n β := Finset.sum_nonneg fun j hj =>
    (remainder_bound hb (Finset.mem_range.mp hj)).1
  have hu : remainder n β ≤ n*(4/β) := by
    calc
      _ ≤ ∑ _ ∈ Finset.range n, 4/β := Finset.sum_le_sum fun j hj =>
        (remainder_bound hb (Finset.mem_range.mp hj)).2
      _ = _ := by simp
  have hs := sin_pos n
  obtain ⟨hl,ht⟩ := last_bound hb n
  have hp : 0 < diag n β n := positive hb _
  have hf : 0 < fermi β (level n n) := by unfold fermi; positivity
  rw [exact_wave]
  constructor
  · linarith [mul_nonneg hs.le hr,mul_pos hs hp]
  · have hh := mul_le_mul_of_nonneg_right (factor_bound n) (by positivity : 0 ≤ 4/β)
    unfold factor size at hh
    linarith [mul_le_mul_of_nonneg_left hu hs.le,mul_le_mul_of_nonneg_left hl hs.le,
      mul_pos hs (by positivity : 0 < 4/β)]

theorem size_limit : Tendsto size atTop atTop :=
  tendsto_atTop_mono (fun n => show (n : ℝ) ≤ size n by unfold size; linarith)
    tendsto_natCast_atTop_atTop

theorem factor_limit : Tendsto factor atTop (𝓝 π) := by
  have ht : Tendsto step atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (step_pos n).ne'⟩
    exact tendsto_const_nhds.div_atTop (size_limit.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  have hs := (tendsto_sin_div_nhdsNE_zero.comp ht).const_mul π
  rw [mul_one] at hs
  refine hs.congr (fun n => ?_)
  change π*(sin (step n)/step n) = _
  rw [factor]
  have hh := step_pos n
  field_simp
  linear_combination -sin (step n) * step_mul n

theorem wave_limit {α : Type*} {l : Filter α} {N : α → ℕ} {B : α → ℝ}
    (hn : Tendsto N l atTop) (hb : Tendsto B l atTop) :
    Tendsto (fun k => wave (N k) (B k)) l (𝓝 (1/(2*π))) := by
  have hl := (tendsto_const_nhds (x := (1/2 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hb)
  have hu := (tendsto_const_nhds (x := (1/2 : ℝ))).add
    (((tendsto_const_nhds (x := (4 : ℝ))).div_atTop hb).const_mul π)
  rw [sub_zero] at hl
  rw [mul_zero,add_zero] at hu
  have hs : Tendsto (fun k => factor (N k)*wave (N k) (B k)) l (𝓝 (1/2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [hb.eventually (eventually_gt_atTop 0)] with k hk
      exact (wave_bounds hk _).1
    · filter_upwards [hb.eventually (eventually_gt_atTop 0)] with k hk
      exact (wave_bounds hk _).2
  have ht := hs.div (factor_limit.comp hn) pi_pos.ne'
  rw [show (1/2 : ℝ)/π = 1/(2*π) by ring] at ht
  refine ht.congr (fun k => ?_)
  exact mul_div_cancel_left₀ _ (factor_pos (N k)).ne'

end Metal

end

end QM.Finite.Bands.Response
