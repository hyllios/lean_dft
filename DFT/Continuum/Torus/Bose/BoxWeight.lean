/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.BoxUniform

/-!
# Bose divided differences

## Main results

* `weight_bounds` controls both the near-degenerate and large-transfer regimes.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

variable {x y : ℝ}

/-- Negative divided difference of the occupation, with its equal-energy value. -/
def boseWeight (β x y : ℝ) :=
  if x = y then β * depletion β x * (1 + depletion β x)
  else (depletion β x - depletion β y) / (y - x)

lemma weight_symm (β x y : ℝ) : boseWeight β x y = boseWeight β y x := by
  by_cases h : x = y
  · rw [h]
  simp only [boseWeight, ite_eq_right h, ite_eq_right (Ne.symm h)]
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

lemma weight_gap (β x y : ℝ) :
    boseWeight β x y * (y - x) = depletion β x - depletion β y := by
  by_cases h : x = y
  · simp [h]
  rw [boseWeight, ite_eq_right h, div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))]

private lemma factor_gap (hb : 0 < β) (hx : 0 < x) (hy : 0 < y) :
    depletion β x - depletion β y =
      depletion β x * (1 + depletion β y) * (1 - exp (-(β * (y - x)))) := by
  rw [← mul_neg, neg_sub, mul_sub β, exp_sub]
  have h := depletion_den_pos hb hx
  have k := depletion_den_pos hb hy
  unfold depletion
  field_simp
  ring

private lemma exp_bounds {t : ℝ} (ht : 0 < t) :
    t / (1 + t) ≤ 1 - exp (-t) ∧ 1 - exp (-t) ≤ t := by
  refine ⟨?_, by linarith [add_one_le_exp (-t)]⟩
  rw [exp_neg]
  have h : 1 + t ≤ exp t := by linarith [add_one_le_exp t]
  have k := one_div_le_one_div_of_le (by positivity) h
  rw [one_div] at k
  rw [one_div] at k
  calc
    _ = 1 - (1 + t)⁻¹ := by field_simp; ring
    _ ≤ _ := sub_le_sub_left k _

lemma weight_bounds (hb : 0 < β) (hx : 0 < x) (h : x ≤ y) :
    β * depletion β x / (1 + β * (y - x)) ≤ boseWeight β x y ∧
    boseWeight β x y ≤ β * depletion β x * (1 + depletion β x) := by
  have hp := occupation_pos hb hx
  have hq := occupation_pos hb (hx.trans_le h)
  rcases h.eq_or_lt with rfl | h
  · simp only [boseWeight, ↓reduceIte, sub_self, mul_zero, add_zero, div_one, le_refl,
      and_true]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have hd := sub_pos.mpr h
  obtain ⟨hl, hu⟩ := exp_bounds (mul_pos hb hd)
  constructor <;> rw [← mul_le_mul_iff_left₀ hd, weight_gap, factor_gap hb hx (hx.trans h)]
  · calc
      _ = depletion β x * 1 * (β * (y - x) / (1 + β * (y - x))) := by ring
      _ ≤ _ := by gcongr; linarith
  · calc
      _ ≤ depletion β x * (1 + depletion β x) * (β * (y - x)) := by
        have := occupation_le hb hx h.le
        have : 0 ≤ 1 - exp (-(β * (y - x))) := le_trans (by positivity) hl
        gcongr
      _ = _ := by ring


lemma weight_pos (hb : 0 < β) (hx : 0 < x) (hy : 0 < y) : 0 < boseWeight β x y := by
  have aux {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : 0 < boseWeight β a b := by
    have := occupation_pos hb ha
    have := sub_nonneg.mpr h
    exact lt_of_lt_of_le (by positivity) (weight_bounds hb ha h).1
  rcases le_total x y with h | h
  · exact aux hx h
  · rw [weight_symm]
    exact aux hy h

end DFT.Continuum.Torus.Bose.Box
