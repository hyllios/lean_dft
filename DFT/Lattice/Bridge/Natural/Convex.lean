/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Mixture

/-!
# Where mixing lowers the singlet interaction

Outside the two curved regions the bound at the smaller root
applies to mixtures as well. Inside, the absolute imbalance
is the sharp lower bound. This file proves the inequalities.

## Main results

* `Mix.bound` is the lower bound for all mixtures.
* `gap_iff` characterizes the two open regions with a strict difference.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate

def edge (z : ℝ) := 2*|z|-z^2

def ensembleCost (x z : ℝ) := if R x z ≤ edge z then |z| else pureCost x z

variable {x z : ℝ}

lemma abs_Z (hr : R x z ≤ 1) : |z| ≤ 1 := by
  unfold R at hr
  nlinarith [sq_abs z,sq_nonneg x]

lemma edge_diff (hr : R x z ≤ 1) :
    edge z - R x z = (|z|-2*low x z)*(2-|z|-2*low x z) := by
  unfold edge
  linarith [sq_abs z,root_identity hr]

lemma flat (he : R x z ≤ edge z) : 2*low x z ≤ |z| := by
  have hh : R x z ≤ 4*(|z|/2)*(1-|z|/2) := by unfold edge at he; linarith [sq_abs z]
  linarith [lower_root hh]

lemma outer (hr : R x z ≤ 1) (he : edge z < R x z) : |z| < 2*low x z := by
  by_contra! h
  have hn : 0 ≤ 2-|z|-2*low x z := by linarith [root_half x z,abs_Z hr]
  linarith [edge_diff hr,mul_nonneg (sub_nonneg.mpr h) hn]

lemma excess_eq (hp : 0 < R x z) (hr : R x z ≤ 1) :
    4*low x z*(pureCost x z-|z|) = (2*low x z-|z|)^2 := by
  have hl := positive_root hp hr
  rw [at_root hp hr]
  field_simp
  nlinarith [sq_abs z]

theorem gap_iff (hr : R x z ≤ 1) :
    ensembleCost x z < pureCost x z ↔ 0 < R x z ∧ R x z < edge z := by
  unfold ensembleCost
  split_ifs with he
  · rcases (R_pos x z).eq_or_lt with hp|hp
    · simp [pureCost,← hp,abs_nonneg]
    have hl := positive_root hp hr
    have hh := excess_eq hp hr
    have hf := flat he
    have hd := edge_diff hr
    refine ⟨fun h => ⟨hp,?_⟩,fun h => ?_⟩
    · have hlt : 2*low x z < |z| := by
        apply hf.lt_of_ne
        intro hn
        rw [hn,sub_self] at hh
        nlinarith [mul_pos hl (sub_pos.mpr h)]
      have hn : 0 < 2-|z|-2*low x z := by linarith [abs_Z hr]
      linarith [mul_pos (sub_pos.mpr hlt) hn]
    · have hn : 2*low x z ≠ |z| := by
        intro hh
        rw [hh,sub_self,zero_mul] at hd
        linarith [h.2]
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  simp [(lt_of_not_ge he).le]

theorem Mix.bound {m : Mix} (hm : m.fits x z) : ensembleCost x z ≤ m.avg State.cost := by
  have hr := m.disk
  have hc := m.cap
  have hz := m.z_bound
  have hf := m.face
  rw [hm.1,hm.2.2] at hr hc
  rw [hm.2.2] at hz hf
  unfold ensembleCost
  split_ifs with he
  · exact hf
  have ho := outer hr (lt_of_not_ge he)
  have hl : 0 < low x z := by linarith [abs_nonneg z]
  have hp : 0 < R x z := by
    rw [← root_identity hr]
    exact mul_pos (by positivity) (by linarith [root_half x z])
  have ha := lower_root hc
  have hm' := hl.trans_le ha
  have hh : z^2 ≤ 4*low x z*m.avg State.P := by
    nlinarith [sq_abs z,abs_nonneg z]
  rw [m.cost,at_root hp hr]
  apply le_of_mul_le_mul_left _ (show 0 < 4*low x z*m.avg State.P by positivity)
  have hu := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hh)
  have hv := mul_le_mul_of_nonneg_left hz hl.le
  field_simp
  apply le_of_mul_le_mul_left _ hm'
  linarith

end

end DFT.Lattice.Bridge.Natural
