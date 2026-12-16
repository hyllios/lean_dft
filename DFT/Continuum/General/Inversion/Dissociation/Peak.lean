/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Inversion.Dissociation.Tails

/-!
# Height, width and displacement of a Kohn–Sham barrier

## Main results

* `half_height` computes the width at half maximum of the positive wall.
* `profile_maximum` locates the peak of the full inverted potential.
* `aligned_iff` distinguishes the two centers for unequal exponents.
-/

namespace DFT.Continuum.General.Inversion.Dissociation

open Real
noncomputable section

def width (s : ℝ) := 2 * Real.arcosh (√2) / s
def peak (α β c : ℝ) := c + Real.log (β / α) / (2 * (α + β))

variable {s α β : ℝ}

theorem wall_maximum (hs : 0 < s) (c x : ℝ) :
    wall s c x ≤ s^2 / 8 ∧ (wall s c x = s^2 / 8 ↔ x = c) := by
  by_cases hx : x = c
  · simp [hx, wall]
  have h : 1 < Real.cosh (s * (x - c)) := Real.one_lt_cosh.mpr
    (mul_ne_zero hs.ne' (sub_ne_zero.mpr hx))
  have hl : wall s c x < s^2 / 8 := by
    exact div_lt_div_of_pos_left (by positivity) (by norm_num) (by nlinarith)
  exact ⟨hl.le, iff_of_false hl.ne hx⟩

theorem half_height (hs : 0 < s) (c x : ℝ) :
    s ^ 2 / 8 / 2 ≤ wall s c x ↔ |x - c| ≤ width s / 2 := by
  have hr : 1 ≤ √(2 : ℝ) := by norm_num
  have hc := Real.one_le_cosh (s * (x - c))
  have h1 : s ^ 2 / 8 / 2 ≤ wall s c x ↔ Real.cosh (s * (x - c)) ≤ √2 := by
    rw [wall, show s ^ 2 / 8 / 2 = s ^ 2 / 16 by ring,
      div_le_div_iff₀ (by norm_num) (by positivity), Real.le_sqrt (by linarith) (by norm_num)]
    constructor
    · intro he
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
      linarith
    · intro he
      nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg s)]
  rw [h1, ← Real.cosh_arcosh hr, Real.cosh_le_cosh,
    abs_of_nonneg (Real.arcosh_nonneg hr), abs_mul, abs_of_pos hs,
    show width s / 2 = Real.arcosh (√2) / s by unfold width; ring,
    le_div_iff₀ hs, mul_comm s]

lemma completed_square (α β c x : ℝ) :
    profile α β c x = ion α + ion β -
      ((α+β) * fraction (α+β) c x - α)^2 / 2 := by
  unfold profile ion
  rw [wall_eq]
  ring

lemma peak_condition (ha : 0 < α) (hb : 0 < β) (c x : ℝ) :
    (α+β) * fraction (α+β) c x = α ↔ x = peak α β c := by
  have hs : 0 < α + β := by positivity
  have he : (α+β) * fraction (α+β) c x = α ↔
      Real.exp (2 * (α+β) * (x-c)) = β / α := by
    rw [fraction, ← div_eq_mul_inv, div_eq_iff (by positivity), eq_div_iff ha.ne']
    constructor <;> intro h <;> linarith
  rw [he, ← Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (Real.exp_pos _))
    (Set.mem_Ioi.mpr (div_pos hb ha)), Real.log_exp,
    peak, ← sub_eq_iff_eq_add', eq_div_iff (by positivity), mul_comm]

theorem profile_maximum (ha : 0 < α) (hb : 0 < β) (c x : ℝ) :
    profile α β c x ≤ ion α + ion β ∧
    (profile α β c x = ion α + ion β ↔ x = peak α β c) := by
  rw [completed_square, sub_eq_self, div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℝ) ≠ 0),
    sq_eq_zero_iff, sub_eq_zero, peak_condition ha hb]
  exact ⟨sub_le_self _ (by positivity), Iff.rfl⟩

theorem aligned_iff (ha : 0 < α) (hb : 0 < β) (c : ℝ) :
    peak α β c = c ↔ α = β := by
  rw [peak, add_eq_left, div_eq_zero_iff, or_iff_left (by positivity : 2 * (α+β) ≠ 0),
    ← Real.log_one, Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (div_pos hb ha))
      (Set.mem_Ioi.mpr zero_lt_one), div_eq_one_iff_eq ha.ne', eq_comm]

theorem equal_tails (α c x : ℝ) :
    profile α α c x = ion α + ion α / Real.cosh (2 * α * (x-c))^2 := by
  unfold profile ion wall
  rw [← two_mul]
  have := Real.cosh_pos (2 * α * (x-c))
  field_simp
  ring

theorem step_height (ha : 0 < α) (hb : 0 < β) (c : ℝ) :
    Filter.Tendsto (fun x => |profile α β c (-x) - profile α β c x|)
      Filter.atTop (nhds |ion α - ion β|) :=
  (((plateaus ha hb c).1.comp Filter.tendsto_neg_atTop_atBot).sub (plateaus ha hb c).2).abs

end

end DFT.Continuum.General.Inversion.Dissociation
