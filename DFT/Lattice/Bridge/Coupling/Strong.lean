/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Coupling.Response
import DFT.Lattice.Bridge.Coupling.Bounds

/-!
# Large repulsion at fixed asymmetric density

The leading energy is the unavoidable pair cost. At unequal
charges a finite negative hopping contribution remains after
subtracting it, even at infinite repulsion.

## Main results

* `pair_limit` and `area_limit` give the limits of both integrands.
* `strong` evaluates the finite energy after subtraction.
-/

namespace DFT.Lattice.Bridge.Coupling

noncomputable section
open Matrix Real Filter Topology HubbardDimer DimerLimit
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z v : ℝ}

lemma inverse_limit (a : ℝ) : Tendsto (fun U : ℝ => a / U) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv,mul_zero] using
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul a

theorem pair_limit (ht : 0 < t) (hx : |x| < 1) :
    Tendsto (fun U => pair t U x) atTop (𝓝 |x|) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (inverse_limit (2*t))
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [eventually_gt_atTop 0] with U hu
  obtain ⟨hl,hh,_⟩ := estimate ht hu hx
  rwa [Real.norm_eq_abs,abs_of_nonneg hl]

theorem area_limit (ht : 0 < t) (hx : |x| < 1) :
    Tendsto (fun U => area t U x) atTop (𝓝 (-π * (|x| - x ^ 2))) := by
  refine (((pair_limit ht hx).sub_const (x ^ 2)).const_mul (-π)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with U hu using (frequency ht hu hx).2.symm

lemma root_limit (ht : 0 < t) (hx : |x| < 1) :
    Tendsto (fun U => zFit t U x) atTop (𝓝 |x|) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ha := (inverse_limit (4*t)).sqrt
  rw [Real.sqrt_zero] at ha
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [eventually_gt_atTop 0] with U hu
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (estimate ht hu hx).2.2

theorem strong (ht : 0 < t) (hx : |x| < 1) :
    Tendsto (fun U => search t U x - U * |x|) atTop (𝓝 (-2 * t * √(2 * |x| * (1 - |x|)))) := by
  have hc : Continuous (fun z => -2 * t * dimerS x z) := by
    unfold dimerS
    fun_prop
  have hh := (hc.tendsto |x|).comp (root_limit ht hx)
  have he : dimerS x |x| = √(2 * |x| * (1 - |x|)) := by
    unfold dimerS
    congr 1
    nlinarith [sq_abs x]
  rw [← he]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with U hu
    simp only [Function.comp_apply,search_value ht hu.le hx]
    linarith [mul_nonneg hu.le (estimate ht hu hx).1]
  filter_upwards [eventually_ge_atTop 0] with U hu
  linarith [edge_trial t hu hx]

end

end DFT.Lattice.Bridge.Coupling
