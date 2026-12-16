/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.KohnSham.Pinning.Chain

/-!
# Rates of divergence of the inverse field

## Main results

* `empty_limit` and `full_limit` identify both signed leading coefficients.
-/

namespace DFT.Lattice.KohnSham.Pinning

noncomputable section
open Filter
open scoped Topology

theorem empty_limit (t : ℝ) :
    Tendsto (fun p => √p * bias t p) (𝓝[>] (0 : ℝ)) (𝓝 (√2*t)) := by
  have hc : ContinuousAt (fun p : ℝ => √2*t*(1-2*p)/√(1-p)) 0 := by
    fun_prop (disch := norm_num)
  have he := hc.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  norm_num at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp0 : 0 < p := hp
  rw [bias,Real.sqrt_mul hp0.le]
  have ha := (Real.sqrt_pos.mpr hp0).ne'
  rw [← mul_div_assoc, mul_div_mul_left _ _ ha]

theorem full_limit (t : ℝ) :
    Tendsto (fun p => √(1-p) * bias t p) (𝓝[<] (1 : ℝ)) (𝓝 (-(√2*t))) := by
  have hc : ContinuousAt (fun p : ℝ => √2*t*(1-2*p)/√p) 1 := by
    fun_prop (disch := norm_num)
  have he := hc.continuousWithinAt (s := Set.Iio 1) |>.tendsto
  norm_num at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with p hp hp0
  change 0 < p at hp0
  have hp1 : p < 1 := hp
  rw [bias,Real.sqrt_mul (le_of_lt hp0)]
  have ha := (Real.sqrt_pos.mpr (sub_pos.mpr hp1)).ne'
  rw [mul_comm (√p),← mul_div_assoc,mul_div_mul_left _ _ ha]

end
end DFT.Lattice.KohnSham.Pinning
