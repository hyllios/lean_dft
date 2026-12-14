/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Grouped.Budget

/-!
# Adjustable travel cost in the grouped expansion

## Main results

* A minimum perimeter pays the time marking cost once per support group.
-/
namespace QM.ManyBody.XXZ.Order
open Real Finset
noncomputable section

variable {β Δ x d : ℝ} {r : ℕ}

private lemma price_log (hx : 0 < x) (hu : x ≤ 1) :
    0 ≤ log (distancePrice (rate (x / 8) / 16)) ∧
    log (distancePrice (rate (x / 8) / 16)) ≤ 26 - 2 * log x := by
  have hr := rate_pos (by positivity : 0 < x / 8)
  have he : x ≤ 210 * rate (x / 8) := by
    obtain ⟨hl, _, hw, _⟩ := width_bounds hx hu
    linarith [mul_le_mul_of_nonneg_right hl hx.le, mul_le_mul_of_nonneg_left hw hr.le]
  have h : 1 + 8 / (rate (x / 8) / 16) ≤ 26881 / x := by
    field_simp
    nlinarith
  have hk : log 26881 ≤ 11 := by
    apply (log_le_iff_le_exp (by norm_num : (0:ℝ) < 26881)).mpr
    rw [show (11:ℝ) = (11:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
    exact le_trans (by norm_num : (26881:ℝ) ≤ 2.7^11)
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  have hl := log_le_log (by positivity) h
  rw [log_div (by norm_num) hx.ne'] at hl
  have hp := log_nonneg (show 1 ≤ 1 + 8 / (rate (x / 8) / 16) from
    le_add_of_nonneg_right (by positivity))
  unfold distancePrice
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp, log_mul (by norm_num)
    (by positivity), log_pow, show (4:ℝ) = 2^2 by norm_num, log_pow]
  norm_num
  constructor <;> linarith [log_two_lt_d9, log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

/-- Available exponent per bond after local reconstruction, travel and summation. -/
def margin (β Δ x : ℝ) := β * (Δ/2 - x/32) - 15 + log x / 2

/-- Fixed overhead per group. -/
def overhead (β x : ℝ) := 20 + β*x/8 - 2*log x

theorem tilt_cost (j : ℕ) (hb : 1 ≤ β) (hx : 0 < x) (hxd : x ≤ Δ) (hu : Δ ≤ 1)
    (hpay : overhead β x + d ≤ margin β Δ x * r) :
    ((distancePrice (rate (x / 8) / 16) ^ (r / 4) *
        exp (rate (x / 8) / 16 * (8*((j + 1) * width x) : ℕ))) * exp (7*r)) *
      (tiltedCap ((j + 1) * width x) r β Δ x + 1) *
      exp (rate (x / 8)*r - rate (x / 8)*(j * width x : ℕ) +
        (tiltedCap ((j + 1) * width x) r β Δ x - tension β Δ * ((j + 1) * width x : ℕ))) ≤
      exp (-3 - j - r - d) := by
  have hβ : 0 < β := by linarith
  have hxu := hxd.trans hu
  have hs := distancePrice_pos _ (div_pos (rate_pos (by positivity : 0 < x/8))
    (by norm_num : (0:ℝ) < 16))
  have hc : tiltedCap ((j + 1) * width x) r β Δ x + 1 ≤ exp (10 + β*x/8 - 2*log x + j) := by
    refine le_trans ?_ (time_bound j hb hx hxu)
    unfold tiltedCap
    gcongr
    exact (sub_le_self _ (mul_nonneg (mul_nonneg hβ.le (by linarith)) (Nat.cast_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (by unfold tension; nlinarith) (by positivity))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
    (by positivity)) (exp_pos _).le).trans ?_
  conv_lhs => lhs; lhs; lhs; lhs; rw [← exp_log hs]
  rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add, ← exp_add]
  apply exp_le_exp.mpr
  obtain ⟨ha, hm, _, ht⟩ := width_bounds hx hxu
  obtain ⟨hl, hp⟩ := price_log hx hxu
  have hi : 4 * ((r / 4 : ℕ) : ℝ) ≤ r := by exact_mod_cast (show 4*(r/4) ≤ r by omega)
  have hn := Nat.cast_nonneg (α := ℝ) r
  unfold tiltedCap
  unfold margin overhead at hpay
  push_cast
  linarith only [hpay, hm, hn, mul_le_mul_of_nonneg_right hi hl,
    mul_le_mul_of_nonneg_right hp hn, mul_le_mul_of_nonneg_right ht hn,
    mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) j)]

end
end QM.ManyBody.XXZ.Order
