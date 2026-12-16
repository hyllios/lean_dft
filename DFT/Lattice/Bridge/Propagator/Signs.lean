/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Propagator.Window

/-!
# Changing a sign count inside a fixed chemical gap

The two zeros enter the open gap together. The count here
uses positive eigenchannels with spin multiplicity, at a freely
chosen chemical potential within the gap.

## Main results

* `fixed_count` gives the constant count below and at the threshold.
* `three_counts` locates three distinct plateaux at stronger repulsion.
-/

namespace DFT.Lattice.Bridge.Propagator

noncomputable section
open Real Matrix QM.Green QM.Green.Dimer
open scoped InnerProductSpace

def count (t U w : ℝ) : ℕ :=
  (if 0 < channel t U t w then 2 else 0) +
  (if 0 < channel t U (-t) w then 2 else 0)

variable {t U e w : ℝ}

lemma sign (hw : Inside t U w) (he : |e| = t) :
    (0 < channel t U e w ↔ w < 3*e) ∧ (channel t U e w = 0 ↔ w = 3*e) := by
  have hn := negative hw he
  rw [channel,lt_div_iff_of_neg hn,zero_mul,sub_neg,div_eq_zero_iff]
  simp [hn.ne,sub_eq_zero]

theorem intervals (ht : 0 < t) (hw : Inside t U w) :
    count t U w = if w < -(3*t) then 4 else if w < 3*t then 2 else 0 := by
  have hb := (sign hw (abs_of_pos ht)).1
  have ha := (sign hw (show |-t| = t by simp [abs_of_pos ht])).1
  rw [mul_neg] at ha
  simp only [count,hb,ha]
  split_ifs <;> first | rfl | linarith

theorem crossing (ht : 0 < t) :
    3*t < width t U ↔ 48*t^2 < U^2 := by
  have he := cD_sq (t := t) (U := U)
  have hc := cD_pos (U := U) ht.ne'
  unfold width
  constructor <;> intro h <;> nlinarith

theorem fixed_count (ht : 0 < t) (hu : U ^ 2 ≤ 48 * t ^ 2) (hw : Inside t U w) :
    count t U w = 2 := by
  have he := le_of_not_gt (mt (crossing ht).mp (not_lt.mpr hu))
  obtain ⟨hl,hr⟩ := abs_lt.mp hw
  rw [intervals ht hw,ite_eq_right (by linarith),ite_eq_left (by linarith)]

theorem three_counts (ht : 0 < t) (hu : 48 * t ^ 2 < U ^ 2) :
    3*t < width t U ∧
    (∀ w ∈ Set.Ioo (-width t U) (-(3*t)), Inside t U w ∧ count t U w = 4) ∧
    (∀ w ∈ Set.Ioo (-(3*t)) (3*t), Inside t U w ∧ count t U w = 2) ∧
    (∀ w ∈ Set.Ioo (3*t) (width t U), Inside t U w ∧ count t U w = 0) := by
  have he := (crossing ht).mpr hu
  refine ⟨he,?_,?_,?_⟩ <;> rintro w ⟨hl,hr⟩ <;>
    have hw : Inside t U w := abs_lt.mpr ⟨by linarith,by linarith⟩
  all_goals
    refine ⟨hw,?_⟩
    rw [intervals ht hw]
    split_ifs <;> first | rfl | linarith

theorem zero_locations (ht : 0 < t) (hu : 48 * t ^ 2 < U ^ 2) :
    Inside t U (3*t) ∧ channel t U t (3*t) = 0 ∧
    Inside t U (-(3*t)) ∧ channel t U (-t) (-(3*t)) = 0 := by
  have hh : Inside t U (3*t) := by
    rw [Inside,abs_of_pos (by positivity)]
    exact (crossing ht).mpr hu
  have hn : Inside t U (-(3*t)) := by rwa [Inside,abs_neg]
  refine ⟨hh,(sign hh (abs_of_pos ht)).2.mpr rfl,hn,?_⟩
  exact (sign hn (by simp [abs_of_pos ht])).2.mpr (by ring)

end

end DFT.Lattice.Bridge.Propagator
