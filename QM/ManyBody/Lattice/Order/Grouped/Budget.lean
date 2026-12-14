/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Grouped.Packing
import QM.ManyBody.Lattice.Order.Rates

/-!
# Energy and counting estimates for groups of support sizes

## Main results

* `tilted_rows` bounds the row sums for a variable travel parameter.
* `time_bound` controls the cost of marking a time in each group.
-/

namespace QM.ManyBody.XXZ.Order
open Real Finset
noncomputable section

variable {β Δ : ℝ} {m r : ℕ}

def width (Δ : ℝ) := ⌈4 / rate (Δ / 8)⌉₊

/-- Row cap with an adjustable fraction of the anisotropy spent on travel. -/
def tiltedCap (m r : ℕ) (β Δ x : ℝ) :=
  tension β Δ * m - β * (Δ/2 - x/32) * r

lemma tiltedCap_nonneg {x : ℝ} (hm : r ≤ m) (hb : 0 < β) (hd : 0 < Δ) (hx : 0 < x) :
    0 ≤ tiltedCap m r β Δ x := by
  have he := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hm)
    (show 0 ≤ β*Δ by positivity)
  unfold tiltedCap tension
  linarith only [he, show 0 ≤ β*m by positivity, show 0 ≤ β*x*r by positivity]

lemma tilted_rows {x : ℝ} {N : ℕ} (hm : r ≤ m) (hb : 0 < β) (hd : 0 < Δ)
    (hx : 0 < x) (hxd : x ≤ Δ)
    (i : Basis N) (hi : r ≤ (wall i).card) :
    ∑ j, jump N m β Δ i j * feeExp wall (rate (x / 8)) i j ≤ tiltedCap m r β Δ x := by
  by_cases hh : (wall i).card ≤ m
  · have he : feeExp wall (rate (x / 8)) i i = 1 := by simp [feeExp]
    simp only [jump, hh, ↓reduceIte, add_mul, ite_mul, zero_mul, sum_add_distrib,
      sum_ite_eq, mem_univ, he, mul_one, mul_assoc]
    rw [← Finset.mul_sum]
    have hu := sum_le_sum (s := univ) (fun j _ => paid (by positivity : 0 < x / 8) i j)
    rw [← Finset.sum_mul] at hu
    have h₁ := mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_right
      (hop_rows i) (by positivity))) (show 0 ≤ β/2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hi)
      (show 0 ≤ β*(Δ/2 - x/32) from mul_nonneg hb.le (by linarith))
    unfold tiltedCap tension
    unfold wall at *
    linarith only [h₁, h₂]
  · simpa [jump, hh] using tiltedCap_nonneg hm hb hd hx

lemma width_bounds (hd : 0 < Δ) (hu : Δ ≤ 1) :
    4 ≤ rate (Δ / 8) * width Δ ∧ rate (Δ / 8) * width Δ ≤ 5 ∧
    (width Δ : ℝ) * Δ ≤ 840 ∧ rate (Δ / 8) ≤ 1 / 4 := by
  let a := rate (Δ / 8)
  have ha : 0 < a := rate_pos (by positivity)
  have hn : Δ ≤ 168 * a := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + Δ / 8 / 2 by positivity)
    have hi : (1 + Δ / 8 / 2)⁻¹ ≤ 1 - Δ / 24 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith
    unfold a rate
    linarith
  have ht : a ≤ 1 / 4 := by
    unfold a rate
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Δ / 8 / 2)]
  have he : 4 ≤ (width Δ : ℝ) * a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hl : (width Δ : ℝ) * a ≤ 5 := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 / a)
    have hh := mul_lt_mul_of_pos_right h ha
    rw [add_mul, div_mul_cancel₀ _ ha.ne', one_mul] at hh
    change (↑⌈4 / a⌉₊ : ℝ) * a ≤ 5
    linarith
  exact ⟨by rw [mul_comm]; exact he, by rw [mul_comm]; exact hl,
    by linarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) (width Δ))], ht⟩

lemma width_pos (hd : 0 < Δ) : 0 < width Δ :=
  Nat.ceil_pos.mpr (div_pos (by norm_num) (rate_pos (by positivity)))

lemma time_bound (j : ℕ) (hb : 1 ≤ β) (hd : 0 < Δ) (hu : Δ ≤ 1) :
    β * (↑((j + 1) * width Δ : ℕ) : ℝ) + 1 ≤
      exp (10 + β*Δ/8 - 2*log Δ + j) := by
  have hβ : 0 < β := by linarith
  have hm := (width_bounds hd hu).2.2.1
  have h₁ : 1 ≤ β * (j + 1) * (width Δ : ℝ) := by
    have hw : (1:ℝ) ≤ width Δ := by exact_mod_cast width_pos hd
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb
      (by simp)) hw
  have he : 13440 ≤ exp 10 := by
    rw [show (10:ℝ) = (10:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
    exact le_trans (by norm_num : (13440:ℝ) ≤ 2.7^10)
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  have hx : β*Δ/8 ≤ exp (β*Δ/8) := by linarith [add_one_le_exp (β*Δ/8)]
  rw [exp_add, exp_sub, exp_add, show 2 * log Δ = log (Δ^2) by rw [log_pow]; norm_num,
    exp_log (by positivity)]
  refine le_trans (b := 2 * β * (j + 1) * (width Δ : ℝ)) ?_ ?_
  · push_cast
    linarith
  refine le_trans ?_ (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul he hx (by positivity) (by positivity)) (by positivity))
      (add_one_le_exp _) (by positivity) (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ β * ((j:ℝ)+1) * Δ by positivity)]

end
end QM.ManyBody.XXZ.Order
