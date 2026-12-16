/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SquareCooling.Signal

/-!
# Approaching the endpoints while suppressing the second ground level

Retreat by a relative amount equal to the inverse square root
of the inverse temperature. The two levels approach one another
at a rate slow enough to keep their relative population vanishing.

## Main results

* `bias_path` recovers the endpoint bias in the limit.
* `retreat_weight` eliminates the competing thermal population.
-/

namespace DFT.Lattice.Bridge.SquareCooling

noncomputable section
open Real Matrix Filter Topology
open DFT.Lattice.HK DFT.Lattice.KohnSham.Thermal Square
open Ensemble.SquareGOK (radius radius_pos radius_sq)

variable {u a β : ℝ}

def retreat (a β : ℝ) := a * (1 - 1 / √β)

theorem bias_path (a : ℝ) : Tendsto (retreat a) atTop (𝓝 a) := by
  have he := (Real.tendsto_sqrt_atTop.inv_tendsto_atTop.const_sub 1).const_mul a
  rw [sub_zero,mul_one] at he
  exact he.congr fun β => by simp [retreat,one_div]

lemma radius_margin (ha : |a| ≤ 3 / 4) {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    9 / 40 * d ≤ radius (3 / 4) - radius (a * (1 - d)) := by
  have he : a ^ 2 ≤ 9 / 16 := by nlinarith [sq_abs a,abs_nonneg a]
  have hw : (a * (1 - d)) ^ 2 ≤ 9 / 16 * (1 - d) := by
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg (1 - d)),hd.1,hd.2]
  rw [central]
  have hr := radius_sq (a * (1 - d))
  nlinarith [sq_nonneg (radius (a * (1 - d)) - 5 / 4)]

theorem retreat_weight (ha : |a| ≤ 3 / 4) :
    Tendsto (fun β => decay β (radius (3 / 4) - radius (retreat a β))) atTop (𝓝 0) := by
  have ht := Real.tendsto_sqrt_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 9 / 20)
  have he : Tendsto (fun β => 2 * β * (radius (3 / 4) - radius (retreat a β))) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ ht
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hb
    have hp : 0 < β := by linarith
    have hd : 1 / √β ≤ 1 := (div_le_one (by positivity)).mpr
      (Real.le_sqrt_of_sq_le (by linarith))
    have hh := radius_margin ha (d := 1 / √β) ⟨by positivity,hd⟩
    change 9 / 20 * √β ≤ 2 * β * (radius (3 / 4) - radius (a * (1 - 1 / √β)))
    have hh' : 9 / 20 * √β = 2 * β * (9 / 40 * (1 / √β)) := by
      field_simp
      nlinarith [Real.sq_sqrt hp.le]
    rw [hh']
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  exact (tendsto_exp_neg_atTop_nhds_zero.comp he).congr fun β => by simp [decay]

end

end DFT.Lattice.Bridge.SquareCooling
