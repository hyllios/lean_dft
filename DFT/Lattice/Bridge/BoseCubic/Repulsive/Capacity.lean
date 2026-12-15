/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseCubic.Repulsive.Limit

/-!
# Comparing the constrained thermal density with ideal saturation

## Main results

* `below_capacity` gives a nonempty interval of chemical potentials with
  thermal density strictly below ideal saturation at every positive temperature.
-/

namespace DFT.Lattice.Bridge.BoseCloud.Cubic.Repulsive

open Filter Topology Set Real
noncomputable section
open QM.ManyBody.BoseMode

variable {β : ℝ} (hb : 0 < β)
include hb

theorem at_zero : population β 0 < cloud β 0 := by
  have hc : Continuous (fun t : ℝ ↦ (exp (β * t) - 1) * exp (β * 12)) := by fun_prop
  have ht := (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  obtain ⟨e, he, hu⟩ := (Eventually.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
    (ht.eventually (gt_mem_nhds (show (exp (β * 0) - 1) * exp (β * 12) < 2 by simp)))).exists
  have he' : 0 < e := he
  refine lt_of_le_of_lt ?_ (Cubic.strict hb (mem_Ici.mpr le_rfl) (mem_Ici.mpr he'.le) he')
  apply le_of_tendsto_of_tendsto' (full_limit hb 0) (thermodynamic_limit hb he')
  intro n
  apply average_mono (g := fun x ↦ depletion β (e + x))
  intro x hx
  unfold occupation depletion
  rw [sub_zero]
  apply (inv_le_inv₀ (by positivity)
    (depletion_den_pos hb (add_pos_of_pos_of_nonneg he' hx.1))).mpr
  rw [mul_add, exp_add]
  have hl := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hb.le))
    (sub_nonneg.mpr (one_le_exp_iff.mpr (mul_pos hb he').le))
  linarith

theorem below_capacity : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u ∧ population β u < cloud β 0 :=
  Eventually.and self_mem_nhdsWithin
    ((population_continuous hb).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (at_zero hb)))

end
end DFT.Lattice.Bridge.BoseCloud.Cubic.Repulsive
