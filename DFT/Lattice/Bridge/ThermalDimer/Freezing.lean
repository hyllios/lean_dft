/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.ThermalDimer.Susceptibility

/-!
# Freezing of the particle-number response

At unit charge the scalar and bias directions decouple. Only
the scalar response vanishes in the low-temperature limit.

## Main results

* `charge_rate` isolates the exact exponential prefactor.
* `bias_limit` recovers the orbital rotation response.
-/

namespace DFT.Lattice.Bridge.ThermalDimer

noncomputable section
open Real Filter Topology Propagator QM.Finite.Bands.Response

variable {t v a β n x d : ℝ}

theorem decouple (β t v : ℝ) :
    cross β t 0 v = 0 ∧ total β t 0 v = 2 * slope β (energy t v) := by
  simp only [cross,total,zero_sub,zero_add,even_slope]
  constructor <;> ring

lemma empty (ht : 0 < t) (v : ℝ) :
    Tendsto (fun β => fermi β (energy t v)) atTop (𝓝 0) := by
  have hh := (tendsto_id : Tendsto (fun z : ℝ => z) atTop atTop).atTop_mul_const
    (energy_pos ht v)
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
    (tendsto_exp_atTop.comp hh)

theorem charge_rate (ht : 0 < t) (v : ℝ) :
    Tendsto (fun β => total β t 0 v / (2 * β * exp (-(β * energy t v)))) atTop (𝓝 1) := by
  have hh := ((empty ht v).const_sub 1).pow 2
  rw [sub_zero,one_pow] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hb
  rw [(decouple β t v).2,exp_neg]
  unfold fermi QM.Finite.Bands.Response.slope
  field_simp
  ring

lemma charge_limit (ht : 0 < t) (v : ℝ) :
    Tendsto (fun β => total β t 0 v) atTop (𝓝 0) := by
  have hr := energy_pos ht v
  have ha := (tendsto_id : Tendsto (fun z : ℝ => z) atTop atTop).atTop_mul_const hr
  have hh := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ha).const_mul (2 / energy t v)
  rw [mul_zero] at hh
  have he := (charge_rate ht v).mul hh
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hb
  simp only [Function.comp_apply,pow_one,id_eq]
  field_simp

theorem bias_limit (ht : 0 < t) (v : ℝ) :
    Tendsto (fun β => longitudinal β t 0 v) atTop (𝓝 (t ^ 2 / energy t v ^ 3)) := by
  have hp := empty ht v
  have hh := (((hp.const_sub 1).sub hp).const_mul (t ^ 2 / energy t v ^ 3)).add
    ((charge_limit ht v).const_mul (Mixing.density t v ^ 2))
  rw [sub_zero,sub_zero,mul_one,mul_zero,add_zero] at hh
  exact hh.congr fun β => by rw [longitudinal,rotation,split,zero_sub,zero_add,complement]

end

end DFT.Lattice.Bridge.ThermalDimer
