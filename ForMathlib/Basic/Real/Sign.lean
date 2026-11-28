/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Basic.Real.Sign

/-!
# The sign of a real number

Elementary facts about `Real.sign` used for the weak derivative of `|f|`.

* `Real.sign_mul_self_eq_abs`: `sign x * x = |x|`.
* `Real.abs_sign_le_one`: `|sign x| ≤ 1`.
* `Real.sign_eq_div_abs`: `sign x = x / |x|` for `x ≠ 0`.
-/

namespace Real

lemma sign_mul_self_eq_abs (x : ℝ) : sign x * x = |x| := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [sign_of_neg h, abs_of_neg h, neg_one_mul]
  · rw [mul_zero, abs_zero]
  · rw [sign_of_pos h, abs_of_pos h, one_mul]

lemma abs_sign_le_one (x : ℝ) : |sign x| ≤ 1 := by
  rcases sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

lemma sign_eq_div_abs {x : ℝ} (hx : x ≠ 0) : sign x = x / |x| := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [sign_of_neg h, abs_of_neg h, div_neg, div_self hx]
  · rw [sign_of_pos h, abs_of_pos h, div_self hx]

end Real
