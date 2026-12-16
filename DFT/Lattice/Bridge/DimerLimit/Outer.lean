/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.DimerLimit.Edge

/-!
# The field correction at fixed asymmetric charge

Eliminating the interaction times the small factor one minus
the ratio gives a finite expression for the displacement of
the field from the atomic threshold, measured in hopping units.

## Main results

* `fixed_charge` gives the double occupation and the first field correction.
-/

namespace DFT.Lattice.Bridge.DimerLimit

noncomputable section
open Matrix Real Filter Topology HubbardDimer
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z : ℝ}

lemma correction (ht : 0 < t) (hu : 0 ≤ U) (hr : |r| < 1) :
    (potential t U r + U) / t =
      (4 * (1 - root t U r) / (1 + r) - 2 * charge t U r) /
        dimerS (charge t U r) (root t U r) := by
  have hh := stationary ht hu hr
  have hz := (range_root ht hu hr).1
  have hs : 0 < dimerS (charge t U r) (root t U r) :=
    Real.sqrt_pos.mpr (dimerS_pos (physical ht hu hr))
  rw [dimerSlope,charge,mul_pow,mul_div_cancel_right₀ _ (pow_ne_zero 2 hz.ne')] at hh
  have h1 : 0 < 1 + r := by linarith [(abs_lt.mp hr).1]
  rw [← bias_eq ht hu hr,charge,← mul_assoc (-U),mul_div_cancel_right₀ _ hz.ne']
  unfold charge at hs
  field_simp
  linear_combination 2 * hh

lemma large (hx : 0 < x) : Tendsto (fun t => x / t ^ 2) (𝓝[>] 0) atTop := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.pow 2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t hp using pow_pos (show 0 < t from hp) 2
  simp only [div_eq_mul_inv]
  exact (tendsto_inv_nhdsGT_zero.comp hh).const_mul_atTop hx

theorem fixed_charge (hu : 0 < U) (hx : 0 < x) (h1 : x < 1) :
    Tendsto (fun t => double t U (ratio t U x)) (𝓝[>] 0) (𝓝 x) ∧
    Tendsto (fun t => (fit t U x + U) / t) (𝓝[>] 0) (𝓝 (2 * (1 - 2*x) / √(2*x*(1-x)))) := by
  have hi : |x| < 1 := by rwa [abs_of_pos hx]
  have hz := z_edge (f := fun _ => x) hu hi tendsto_const_nhds (large hx)
  have hr := ratio_edge (f := fun _ => x) hu (Eventually.of_forall fun _ => hi) (large hx)
  constructor
  · have hh := (hz.mul ((hr.pow 2).const_add 1)).div_const 2
    rw [show x * (1 + 1 ^ 2) / 2 = x by ring] at hh
    exact hh
  have hs := (((hz.const_mul 2).sub (hz.pow 2)).sub_const (x ^ 2)).sqrt
  rw [show 2 * x - x ^ 2 - x ^ 2 = 2 * x * (1 - x) by ring] at hs
  have hp := sub_pos.mpr h1
  have he := ((((hz.const_sub 1).const_mul 4).div (hr.const_add 1)
    (by norm_num)).sub_const (2 * x)).div hs (by positivity)
  rw [show 4 * (1 - x) / (1 + 1) - 2 * x = 2 * (1 - 2 * x) by ring] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨ha,hb⟩ := spec ht hu.le hi
  rw [fit,correction ht hu.le ha,hb]
  rfl

end

end DFT.Lattice.Bridge.DimerLimit
