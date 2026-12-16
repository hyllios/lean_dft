/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Coupling.Bond
import DFT.Lattice.Bridge.DimerLimit.Response

/-!
# Matched densities with different correlation data

Different hoppings at the same positive repulsion give identical
balanced densities but different double occupations and integrated
responses.

## Main results

* `matched` distinguishes the two systems by either observable.
-/

namespace DFT.Lattice.Bridge.Coupling

noncomputable section
open Matrix Real Filter Topology HubbardDimer DimerLimit
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z v : ℝ}

lemma center (ht : 0 < t) (hu : 0 ≤ U) : pair t U 0 = (1 - U / cH t U) / 2 := by
  obtain ⟨hr,he⟩ := spec ht hu (by norm_num : |(0 : ℝ)| < 1)
  have hz : ratio t U 0 = 0 := by
    refine (increasing ht hu).injOn (abs_lt.mp hr) (by norm_num) ?_
    rw [he]
    simp [charge]
  have hc := (abs_nonneg U).trans_lt (abs_lt_cH (U := U) ht.ne')
  rw [pair,hz,double,root,den,gap_zero]
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,sub_zero,mul_one]
  field_simp

theorem matched (hu : 0 < U) (ht : 0 < t) (hs : t < s) :
    dens occD (wave t U 0) = dens occD (wave s U 0) ∧
    pair t U 0 < pair s U 0 ∧ area s U 0 < area t U 0 := by
  have hx : |(0 : ℝ)| < 1 := by norm_num
  have hp := ht.trans hs
  have hc := (repulsive ht.le hu).1
  have hd : cH t U < cH s U := by
    nlinarith [cH_sq (t := t) (U := U),cH_sq (t := s) (U := U),
      cH_nonneg (t := s) (U := U)]
  have he : pair t U 0 < pair s U 0 := by
    rw [center ht hu.le,center hp hu.le]
    linarith [div_lt_div_of_pos_left hu (by linarith : 0 < cH t U) hd]
  rw [(fixed ht hu.le hx).2.2.1,(fixed hp hu.le hx).2.2.1,(frequency hp hu.le hx).2,
    (frequency ht hu.le hx).2]
  exact ⟨rfl,he,mul_lt_mul_of_neg_left (by linarith) (neg_neg_of_pos pi_pos)⟩

end

end DFT.Lattice.Bridge.Coupling
