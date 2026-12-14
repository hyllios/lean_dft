/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Weak

/-!
# Bounds on the quarter-spin inverse temperature

## Main results

* Explicit weak-anisotropy bounds on the infimum of inverse temperatures
  giving a spontaneous longitudinal moment of at least one quarter.
-/
namespace QM.ManyBody.XXZ
open QM.ManyBody.XXZ.Order
noncomputable section

variable {Δ : ℝ}

private lemma geom {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x))⁻¹ ≤ 1 + 1 / x := by
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))),
    Real.exp_neg]
  have ht := Real.exp_pos x
  field_simp
  nlinarith [Real.add_one_le_exp x]

lemma scale_factors (hd : 0 < Δ) (hu : Δ ≤ 1) :
    slicePrice Δ ≤ 2 * (4096 / Δ) ^ 3 ∧ amplitude Δ ≤ (4096 / Δ) ^ 4 := by
  have hr := rate_pos hd
  have hn : Δ ≤ 21 * rate Δ := by
    have hh := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + Δ / 2 by positivity)
    have hi : (1 + Δ / 2)⁻¹ ≤ 1 - Δ / 3 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith
    unfold rate
    linarith
  have hbig : 1 + 128 / rate Δ ≤ 4096 / Δ := by
    field_simp
    nlinarith
  have bound (x : ℝ) (hx : x ≤ 128) : 1 + x / rate Δ ≤ 4096 / Δ :=
    le_trans (add_le_add_right (div_le_div_of_nonneg_right hx hr.le) _) hbig
  have h₁ : 1 + 8 / (rate Δ / 16) ≤ 4096 / Δ := by
    convert hbig using 1
    ring
  have h₂ : (1 - Real.exp (-(rate Δ / 16) / 2))⁻¹ ≤ 4096 / Δ := by
    rw [neg_div]
    refine (geom (by positivity)).trans ?_
    convert bound 32 (by norm_num) using 1
    ring
  have h₃ : (1 - Real.exp (-rate Δ / 4))⁻¹ ≤ 4096 / Δ := by
    rw [neg_div]
    refine (geom (by positivity)).trans ?_
    convert bound 4 (by norm_num) using 1
    ring
  have h₄ : 1 + 8 * (1 + Δ) / Δ ≤ 4096 / Δ := by field_simp; linarith
  constructor
  · unfold slicePrice price
    rw [pow_succ _ 2, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2)
      (by norm_num)) h₂ (inv_nonneg.mpr (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (by linarith)))) (by positivity)
  · unfold amplitude prefactor
    rw [show (4096 / Δ) ^ 4 = (4096 / Δ * (4096 / Δ) ^ 2) * (4096 / Δ) by ring]
    exact mul_le_mul (mul_le_mul h₄ (pow_le_pow_left₀ (by positivity)
      (bound 8 (by norm_num)) 2) (by positivity) (by positivity)) h₃
        (inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))) (by positivity)

theorem threshold_upper (hd : 0 < Δ) (hu : Δ ≤ 1) :
    orderingThreshold Δ (1 / 4) ≤ (800 - 64 * Real.log Δ) / Δ := by
  obtain ⟨hs, ha⟩ := scale_factors hd hu
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hc : Real.log 4096 ≤ 12 := by
    rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]
    norm_num
    linarith
  have hl := Real.log_nonpos hd.le hu
  have ht := Real.log_le_log (slice_pos hd) hs
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_div (by norm_num) hd.ne'] at ht
  have hv := Real.log_le_log (amplitude_pos hd) ha
  rw [Real.log_pow, Real.log_div (by norm_num) hd.ne'] at hv
  have hr : rate Δ ≤ 1 := by
    unfold rate
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Δ / 2)]
  unfold orderingThreshold
  refine max_le ((le_div_iff₀ hd).mpr (by linarith)) (max_le
    (div_le_div_of_nonneg_right ?_ hd.le) (div_le_div_of_nonneg_right ?_ hd.le))
  · norm_num at ht
    linarith
  · rw [Real.log_div (amplitude_pos hd).ne' (by norm_num), Real.log_div one_ne_zero
      (by norm_num), Real.log_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num at hv ⊢
    linarith

/-- Even before summing the history tail, the slice-counting condition
requires an extra reciprocal power of the anisotropy. -/
theorem slice_obstruction {β : ℝ} (hd : 0 < Δ) (hc : ready β Δ) :
    16 * (-Real.log Δ) / Δ ≤ β := by
  have hr := rate_pos hd
  have hu : rate Δ ≤ Δ := by
    unfold rate
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Δ / 2)]
  have hs : 1 / Δ ≤ 1 + 8 / (rate Δ / 16) := by
    field_simp
    nlinarith
  have hg : 1 ≤ (1 - Real.exp (-(rate Δ / 16) / 2))⁻¹ := by
    rw [one_le_inv₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))]
    linarith [Real.exp_pos (-(rate Δ / 16) / 2)]
  have hp : (1 / Δ) ^ 2 ≤ slicePrice Δ := by
    unfold slicePrice price
    refine le_trans (pow_le_pow_left₀ (by positivity) hs 2) ?_
    exact le_trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1 : ℝ) ≤ 2))
      (le_mul_of_one_le_right (by positivity) hg)
  have ht := Real.log_le_log (by positivity) hp
  rw [Real.log_pow, Real.log_div one_ne_zero hd.ne', Real.log_one] at ht
  norm_num at ht
  unfold ready at hc
  apply (div_le_iff₀ hd).mpr
  linarith

/-- The extra reciprocal anisotropy factor is intrinsic to the explicit
history estimate. This lower bound concerns the sufficient threshold only. -/
theorem threshold_lower (hd : 0 < Δ) :
    16 * (-Real.log Δ) / Δ ≤ orderingThreshold Δ (1 / 4) := by
  have hr := rate_pos hd
  have hg : 1 ≤ (1 - Real.exp (-rate Δ / 4))⁻¹ := by
    rw [one_le_inv₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))]
    linarith [Real.exp_pos (-rate Δ / 4)]
  have hp : 1 / Δ ≤ prefactor Δ := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ 1 + 8 * (1 + Δ) / Δ)
      (one_le_pow₀ (by exact le_add_of_nonneg_right (by positivity) : 1 ≤ 1 + 8 / rate Δ)))
    field_simp
    linarith
  have ha : 1 / Δ ≤ amplitude Δ / (1 / 4) := by
    have ht : 1 / Δ ≤ amplitude Δ :=
      hp.trans (le_mul_of_one_le_right (prefactor_pos hd).le hg)
    linarith [amplitude_pos hd]
  have hs := Real.log_le_log (by positivity) ha
  rw [Real.log_div one_ne_zero hd.ne', Real.log_one, zero_sub] at hs
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs
    (by norm_num : (0 : ℝ) ≤ 16)) hd.le) ((le_max_right _ _).trans (le_max_right _ _))

/-- Infimum over positive inverse temperatures reaching the quarter-spin
target. No monotonicity or existence of a critical point is assumed. -/
def quarterBeta (Δ : ℝ) :=
  sInf {β : ℝ | 0 < β ∧ 1 / 4 ≤ freeSpontaneous β Δ}

theorem quarter_bounds (hd : 0 < Δ) (hu : Δ ≤ 1) :
    -Real.log (18 * Δ) / 918 ≤ quarterBeta Δ ∧
    quarterBeta Δ ≤ (800 - 64 * Real.log Δ) / Δ := by
  let S := {β : ℝ | 0 < β ∧ 1 / 4 ≤ freeSpontaneous β Δ}
  have hm : orderingThreshold Δ (1 / 4) ∈ S :=
    ⟨orderingThreshold_pos _ _, free_order hd le_rfl⟩
  have hl : ∀ b ∈ S, -Real.log (18 * Δ) / 918 ≤ b :=
    fun _ hb => quarter_necessary hb.1 hd hb.2
  exact ⟨le_csInf ⟨_, hm⟩ hl, (csInf_le (show BddBelow S from ⟨_, fun _ => hl _⟩) hm).trans
    (threshold_upper hd hu)⟩

end
end QM.ManyBody.XXZ
