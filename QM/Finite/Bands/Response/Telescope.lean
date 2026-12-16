/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Response.Shift

/-!
# Telescoping the longest-wave susceptibility

The exact velocity factors turn each secant into a drop
in occupation. What remains is nonnegative and controlled
by the second moment of the thermal slope.

## Main results

* `weighted_sum` gives the endpoint terms explicitly.
* `remainder_bound` bounds each dispersion correction.
-/

namespace QM.Finite.Bands.Response

noncomputable section
open Matrix Real QM.Finite
open scoped Matrix.Norms.L2Operator

variable {β x y : ℝ}

namespace Metal

variable {n j : ℕ}

def factor (n : ℕ) := 4*size n*sin (step n)

lemma sin_pos (n : ℕ) : 0 < sin (step n) := by
  have hh : angle n 0 = step n := by simp [angle]
  have hs := angle_bound (Nat.zero_le n)
  exact sin_pos_of_pos_of_lt_pi (step_pos n) (by linarith [pi_pos])

lemma factor_pos (n : ℕ) : 0 < factor n := by
  unfold factor
  exact mul_pos (mul_pos (by norm_num) (size_pos n)) (sin_pos n)

lemma factor_bound (n : ℕ) : factor n ≤ π := by
  exact (mul_le_mul_of_nonneg_left (sin_le (step_pos n).le)
    (mul_pos (by norm_num : (0 : ℝ) < 4) (size_pos n)).le).trans_eq (step_mul n)

lemma central_drop (n : ℕ) (β : ℝ) :
    2*sin (step n)*central n β = 1/2-fermi β (level n 0) := by
  have hp := level_pos (Nat.zero_le n)
  have he : 2*sin (step n) = level n 0 := by simp [level,angle]
  rw [he,central,weight,ite_eq_right (by linarith),complement]
  field_simp
  ring

lemma pair_drop (hj : j < n) (β : ℝ) :
    4*sin (step n)*velocity n j*pair n β j =
      fermi β (level n j) - fermi β (level n (j+1)) := by
  rw [← difference,pair,weight,ite_eq_right (rising hj).ne]
  exact mul_div_cancel₀ _ (sub_pos.mpr (rising hj)).ne'

theorem weighted_sum (n : ℕ) (β : ℝ) :
    2*sin (step n)*central n β +
    (∑ j ∈ Finset.range n, 4*sin (step n)*velocity n j*pair n β j) =
      1/2-fermi β (level n n) := by
  rw [central_drop]
  have ht := Finset.sum_range_sub (fun k => -fermi β (level n k)) n
  have he : (∑ j ∈ Finset.range n, 4*sin (step n)*velocity n j*pair n β j) =
      ∑ j ∈ Finset.range n, (-fermi β (level n (j+1)) - -fermi β (level n j)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [pair_drop (Finset.mem_range.mp hi)]
    ring
  rw [he,ht]
  ring

theorem remainder_bound (hb : 0 < β) (hj : j < n) :
    0 ≤ (1-velocity n j)*pair n β j ∧ (1-velocity n j)*pair n β j ≤ 4/β := by
  have hl := level_pos hj.le
  obtain ⟨hl',hu⟩ := secant hb hl.le (rising hj).le
  have hp : 0 ≤ pair n β j := (positive hb _).le.trans hl'
  have hc : 0 ≤ 1-velocity n j := sub_nonneg.mpr (cos_le_one _)
  exact ⟨mul_nonneg hc hp,(mul_le_mul (curvature hj.le) hu hp (sq_nonneg _)).trans
    (moment hb hl.le)⟩

lemma last_bound (hb : 0 < β) (n : ℕ) :
    diag n β n ≤ 4/β ∧ fermi β (level n n) ≤ 1/β := by
  have ht := top n
  constructor
  · have hh := moment hb (level_pos (le_refl n)).le
    exact (le_mul_of_one_le_left (positive hb _).le (by nlinarith : 1 ≤ (level n n)^2)).trans hh
  · rw [fermi,← one_div]
    exact one_div_le_one_div_of_le hb
      (by nlinarith [add_one_le_exp (β*level n n)])

end Metal

end

end QM.Finite.Bands.Response
