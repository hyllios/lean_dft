/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseCubic.Repulsive.Inverse
import DFT.Lattice.Bridge.BoseCubic.Repulsive.Capacity

/-!
# An interval of total densities across ideal saturation

## Main results

* `window` realizes total densities on both sides of ideal saturation
  while the depletion stays strictly below the ideal capacity.
-/

namespace DFT.Lattice.Bridge.BoseCloud.Cubic.Repulsive

open Filter Topology Set Real
noncomputable section

variable {β : ℝ} (hb : 0 < β)
include hb

lemma target_strict : StrictMono (target β) := by
  intro a b hab
  exact add_lt_add_of_lt_of_le (by linarith : a / 2 < b / 2) (population_mono hb hab.le)

private lemma parametrize {v r : ℝ} (hv : 0 < v)
    (hl : population β 0 < r) (hr : r < target β v) :
    ∃ u, u ∈ Ioo 0 v ∧ target β u = r := by
  have hc : Continuous (target β) :=
    (continuous_id.div_const 2).add (population_continuous hb)
  have he : target β 0 = population β 0 := by simp [target]
  obtain ⟨u, hu, hx⟩ := intermediate_value_Icc hv.le hc.continuousOn
    (show r ∈ _ from ⟨he.trans_le hl.le, hr.le⟩)
  exact ⟨u, ⟨(target_strict hb).lt_iff_lt.mp (by rwa [hx, he]),
    (target_strict hb).lt_iff_lt.mp (by rwa [hx])⟩, hx⟩

/-- The upper endpoint exceeds the critical density of the ideal cubic gas.
Every target in the interval admits the fixed-density and source survival theorems. -/
theorem window :
    ∃ b, population β 0 < cloud β 0 ∧ cloud β 0 < b ∧
      ∀ r ∈ Ioo (population β 0) b,
        ∃ u, 0 < u ∧ target β u = r ∧ population β u < cloud β 0 := by
  have hc := critical_pos hb
  have hh : cloud β 0 < target β (2 * cloud β 0) := by
    unfold target
    linarith [population_pos hb (2 * cloud β 0)]
  obtain ⟨a, ha, he⟩ := parametrize hb (by positivity) (at_zero hb) hh
  have hs : population β a < cloud β 0 := by
    unfold target at he
    linarith [ha.1]
  have ht := (population_continuous hb).continuousWithinAt (x := a) (s := Ioi a)
  have hp : ∀ᶠ v in 𝓝[>] a, a < v ∧ population β v < cloud β 0 :=
    Eventually.and self_mem_nhdsWithin (ht.tendsto.eventually (gt_mem_nhds hs))
  obtain ⟨v, hv, hl⟩ := hp.exists
  refine ⟨target β v, at_zero hb, he.symm.trans_lt (target_strict hb hv), ?_⟩
  intro r hr
  obtain ⟨u, hu, hx⟩ := parametrize hb (ha.1.trans hv) hr.1 hr.2
  exact ⟨u, hu.1, hx, (population_mono hb hu.2.le).trans_lt hl⟩

end
end DFT.Lattice.Bridge.BoseCloud.Cubic.Repulsive
