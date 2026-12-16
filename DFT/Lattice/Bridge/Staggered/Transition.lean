/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Landscape

/-!
# A first-order change of the static minimum

Completing a square outside the interval of unit fields gives
the competing minimum. Its energy crosses the normal value at
coupling four, after the extra stationary solutions have appeared.

## Main results

* `minimizers` classifies the exact minima, including the tie.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder

variable {g : ℝ} (hg : 0 < g)

lemma normal_energy (g : ℝ) : cold g 0 = 0 := by norm_num [cold]

private lemma inside {l : ℝ} (hl : |l| ≤ 1) : cold g l = 2*l^2/g := by
  rw [cold,max_eq_left (sub_nonpos.mpr hl),mul_zero,sub_zero]

include hg in
lemma outside {l : ℝ} (hl : 1 ≤ |l|) :
    cold g l = 2 - g/2 + 2*(|l|-g/2)^2/g := by
  rw [cold,max_eq_right (sub_nonneg.mpr hl),← sq_abs l]
  field_simp
  ring

lemma trial {g : ℝ} (h : 2 ≤ g) : cold g (g/2) = 2-g/2 := by
  have hp : 0 < g := by linarith
  have he : |g/2| = g/2 := abs_of_pos (by positivity)
  rw [outside hp (by rw [he]; linarith : 1 ≤ |g/2|),he]
  ring

include hg in
theorem minimizers (l : ℝ) :
    (∀ x, cold g l ≤ cold g x) ↔
      (l = 0 ∧ g ≤ 4) ∨ (|l| = g / 2 ∧ 4 ≤ g) := by
  constructor
  · intro hm
    have hz := hm 0
    rw [normal_energy] at hz
    rcases le_total |l| 1 with h | h
    · rw [inside h] at hz
      have hl : l = 0 := by
        by_contra hn
        exact (not_lt.mpr hz) (by positivity)
      refine .inl ⟨hl,?_⟩
      by_contra! h4
      have ht := hm (g/2)
      rw [hl,normal_energy,trial (by linarith)] at ht
      linarith
    rw [outside hg h] at hz
    have hn : 0 ≤ 2*(|l|-g/2)^2/g := by positivity
    have h4 : 4 ≤ g := by linarith
    refine .inr ⟨?_,h4⟩
    have ht := hm (g/2)
    rw [outside hg h,trial (by linarith)] at ht
    by_contra he
    have hs : 0 < 2*(|l|-g/2)^2/g := by
      have hh := sub_ne_zero.mpr he
      positivity
    linarith
  rintro (⟨rfl,h4⟩ | ⟨he,h4⟩) x
  · rw [normal_energy]
    rcases le_total |x| 1 with h | h
    · rw [inside h]; positivity
    rw [outside hg h]
    exact add_nonneg (by linarith) (by positivity)
  rw [outside hg (show 1 ≤ |l| by linarith),he,sub_self]
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,zero_div,add_zero]
  rcases le_total |x| 1 with h | h
  · rw [inside h]
    exact le_trans (by linarith : 2-g/2 ≤ 0) (by positivity)
  rw [outside hg h]
  exact le_add_of_nonneg_right (by positivity)

end

end DFT.Lattice.Bridge.Staggered
