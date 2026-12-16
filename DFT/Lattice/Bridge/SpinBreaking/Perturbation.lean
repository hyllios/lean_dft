/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SpinBreaking.Doubles

/-!
# Perturbation theory in the dimer pair block

The same expression is a valid second-order correction at fixed
positive hopping and diverges when hopping vanishes at fixed
repulsion. The exact amplitude stays bounded in that limit.

## Main results

* `weak` identifies the second-order coefficient directly from the exact energy.
* `diverges` proves that the perturbative correction is unbounded below.
-/

namespace DFT.Lattice.Bridge.SpinBreaking

noncomputable section
open Real Matrix HubbardDimer
open scoped ComplexConjugate
open Filter Topology

def second (t U : ℝ) :=
  -(block t U 0 1)^2/(block t U 1 1 - block t U 0 0)

lemma second_formula (t U : ℝ) : second t U = -U^2/(16*t) := by
  have he : block t U 1 1 - block t U 0 0 = 4*t := by
    norm_num [block,QM.ManyBody.ciOne]
    ring
  rw [second,he,show block t U 0 1 = U/2 by rfl]
  ring

lemma correlation {t : ℝ} (ht : 0 < t) (U : ℝ) :
    E0 t U - (U/2-2*t) = -U^2/(2*(cH t U + 4*t)) := by
  rw [E0,eq_div_iff (by have := root_pos ht U; positivity)]
  linarith [cH_sq (t := t) (U := U)]

lemma at_free {t : ℝ} (ht : 0 < t) : cH t 0 = 4*t := by
  rw [cH,show (0 : ℝ)^2 + 16*t^2 = (4*t)^2 by ring,sqrt_sq (by positivity)]

theorem weak {t : ℝ} (ht : 0 < t) :
    Tendsto (fun U : ℝ => (E0 t U - (U/2-2*t))/U^2) (𝓝[>] 0) (𝓝 (-1/(16*t))) := by
  have hc : ContinuousAt (fun U => -1/(2*(cH t U + 4*t))) 0 := by
    have hp : 2*(cH t 0 + 4*t) ≠ 0 := mul_ne_zero (by norm_num) (root_pos ht 0).ne'
    exact (continuousAt_const (y := (-1 : ℝ))).div
      (show ContinuousAt (fun U => 2*(cH t U + 4*t)) 0 by unfold cH; fun_prop) hp
  have he := hc.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  rw [at_free ht,show 2*(4*t+4*t) = 16*t by ring] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with U hU
  change 0 < U at hU
  rw [correlation ht]
  have hp := root_pos ht U
  field_simp

theorem diverges {U : ℝ} (hu : 0 < U) :
    Tendsto (fun t => second t U) (𝓝[>] 0) atBot := by
  apply (tendsto_inv_nhdsGT_zero.atTop_mul_const_of_neg
    (show -U^2/16 < 0 by have := sq_pos_of_pos hu; linarith)).congr
  intro t
  rw [second_formula]
  ring

end

end DFT.Lattice.Bridge.SpinBreaking
