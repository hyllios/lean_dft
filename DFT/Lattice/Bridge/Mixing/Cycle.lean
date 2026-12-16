/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Law

/-!
# Locating the oscillation amplitude

An alternating pair requires the multiplier to be minus one.
Strict decrease selects at most one positive amplitude.

## Main results

* `radius` gives the unique positive cycle in the unstable regime.
* `cycle` checks both steps.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology

variable {q : ℝ → ℝ} {a r x y : ℝ}

def Target (q : ℝ → ℝ) (a r : ℝ) : Prop :=
  r ∈ interval ∧ a * (1 + q r) ≤ 2 ∧ (r = 0 ∨ a * (1 + q r) = 2)

lemma origin (h : a * (1 + q 0) ≤ 2) : Target q a 0 :=
  ⟨zero_mem,h,.inl rfl⟩

lemma product_anti (hq : Law q) (ha : 0 < a) :
    StrictAntiOn (fun x => a * (1 + q x)) interval :=
  fun _ hx _ hy h => mul_lt_mul_of_pos_left (add_lt_add_right (hq.anti hx hy h) _) ha

theorem radius (hq : Law q) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hh : 2 < a * (1 + q 0)) :
    ∃! r, r ∈ Set.Ioo (0 : ℝ) 1 ∧ a * (1 + q r) = 2 := by
  have hc : ContinuousOn (fun x => a * (1 + q x)) interval :=
    continuousOn_const.mul (continuousOn_const.add hq.cont)
  have he : a * (1 + q 1) < 2 := by
    nlinarith [hq.small,ha.1,ha.2]
  obtain ⟨r,hr,hf⟩ := intermediate_value_Icc' zero_le_one hc
    (show (2 : ℝ) ∈ Set.Icc _ _ from ⟨he.le,hh.le⟩)
  change a * (1 + q r) = 2 at hf
  have h₀ : 0 ≠ r := fun e => by rw [← e] at hf; linarith
  have h₁ : r ≠ 1 := fun e => by rw [e] at hf; linarith
  refine ⟨r,⟨⟨hr.1.lt_of_ne h₀,hr.2.lt_of_ne h₁⟩,hf⟩,?_⟩
  rintro y ⟨hy,he⟩
  exact (product_anti hq ha.1).injOn ⟨hy.1.le,hy.2.le⟩ hr (he.trans hf.symm)

theorem cycle (hr : 0 < r) (he : a * (1 + q r) = 2) :
    step q a r = -r ∧ step q a (-r) = r := by
  rw [step_odd,step,abs_of_pos hr,he]
  constructor <;> ring

lemma target_fixed (hr : Target q a r) : reverse q a r = r := by
  unfold reverse
  rcases hr.2.2 with he|he <;> rw [he] <;> ring

end

end DFT.Lattice.Bridge.Mixing
