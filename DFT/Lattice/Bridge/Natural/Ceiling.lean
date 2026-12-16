/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Search

/-!
# The maximum double occupation at fixed one-body matrix

Bounding the covalent weight from below gives a common upper
bound for pure states and arbitrary singlet mixtures.

## Main results

* `Mix.ceiling` and `State.ceiling` give the upper bound.
* `pure_width` computes its distance from the pure minimum.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate

variable {x y z p d : ℝ}

def high (x z : ℝ) := 1 - low x z

def highCost (x z : ℝ) := 1 - x ^ 2 / (4 * high x z)

lemma high_pos (x z : ℝ) : 0 < high x z := by
  unfold high
  linarith [root_half x z]

lemma high_bound (h : R x z ≤ 4 * p * (1 - p)) : p ≤ high x z := by
  have hh : R x z ≤ 4 * (1 - p) * (1 - (1 - p)) := by linarith
  unfold high
  linarith [lower_root hh]

theorem Mix.ceiling {m : Mix} (hm : m.fits x z) : m.avg State.cost ≤ highCost x z := by
  obtain ⟨rfl, _, rfl⟩ := hm
  have hv : 0 ≤ m.avg State.V := m.nonneg (fun _ => sq_nonneg _)
  have hh := high_pos (m.avg State.X) (m.avg State.Z)
  rw [highCost, le_sub_comm, div_le_iff₀ (by positivity)]
  have he : 1 - m.avg State.cost = m.avg State.V := by rw [m.cost]; linarith [m.mass]
  rw [he]
  nlinarith only [m.x_bound, mul_le_mul_of_nonneg_right (high_bound m.cap) hv]

theorem State.ceiling {s : State} (hs : s.fits x z) : s.cost ≤ highCost x z := by
  have hm : (single s hs.1).fits x z := by
    simpa only [Mix.fits, single_avg] using hs.2
  simpa only [single_avg] using Mix.ceiling hm

lemma high_identity (hr : R x z ≤ 1) :
    R x z * highCost x z = z ^ 2 + x ^ 2 * high x z := by
  have hh := high_pos x z
  have he : R x z = 4 * low x z * high x z := (root_identity hr).symm
  have ht : R x z * (x ^ 2 / (4 * high x z)) = x ^ 2 * low x z := by
    rw [he]
    field_simp
  rw [highCost, mul_sub, mul_one, ht, high, R]
  ring

theorem pure_width (hr : R x z ≤ 1) (hp : 0 < R x z) :
    highCost x z - pureCost x z = x ^ 2 * √(1 - R x z) / R x z := by
  have he : R x z * pureCost x z = z ^ 2 + x ^ 2 * low x z :=
    mul_div_cancel₀ _ hp.ne'
  rw [eq_div_iff hp.ne', mul_comm, mul_sub, high_identity hr, he, high, low]
  ring

end

end DFT.Lattice.Bridge.Natural
