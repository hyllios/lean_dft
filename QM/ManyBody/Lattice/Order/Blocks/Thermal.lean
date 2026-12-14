/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Blocks.Cost
import QM.ManyBody.Lattice.Order.Grouped.Threshold

/-!
# Temperature-dependent bounds on the saturation deficit

## Main results

* Choosing the tilt of the contour estimate to be 1/β gives the
  activation exponent 2Δ on the upper side.
* An extensive pressure lower bound transfers to a lower bound on
  the saturation deficit.
-/
namespace QM.ManyBody.XXZ.Blocks
open Real Filter
noncomputable section

variable {β Δ : ℝ}

theorem thermal_upper (hb : 1 ≤ β) (hd : 0 < Δ) (hu : Δ ≤ 1) :
    1 / 2 - freeSpontaneous β Δ ≤ exp (81 + 4 * log β - 2 * β * Δ) := by
  have hp := zero_lt_one.trans_le hb
  by_cases h : 2 * β * Δ ≤ 81 + 4 * log β
  · have hl : -1 / 2 ≤ freeSpontaneous β Δ := by
      apply (spontaneous_iff hp).mpr
      intro r hr c hc
      refine Eventually.of_forall fun N => ?_
      have he : (Finset.univ.filter fun a : Basis N =>
          r * (Ising.box N).card ≤ totalZ a) = Finset.univ :=
        Finset.filter_true_of_mem fun a _ => (mul_le_mul_of_nonneg_right hr.le
          (Nat.cast_nonneg (Ising.box N).card)).trans (spin_bounds a).1
      rw [upperTail, he]
      apply le_trans (b := 1)
      · exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      exact (div_self (field_pos N β Δ 0).ne').ge
    linarith [Real.one_le_exp_iff.mpr (sub_nonneg.mpr h)]
  have hn := Real.log_nonneg hb
  have hx : 1 / β ≤ Δ := (div_le_iff₀ hp).mpr (by linarith)
  have he : Order.Paid β Δ (1 / β) (2 * β * Δ - 81 - 4 * log β) 4 := by
    refine ⟨hb, by positivity, hx, hu, by decide, ?_, ?_⟩ <;>
      unfold Order.margin
    · rw [Real.log_div one_ne_zero hp.ne', Real.log_one]
      linarith only [h, hn, mul_one_div_cancel hp.ne']
    unfold Order.overhead
    rw [Real.log_div one_ne_zero hp.ne', Real.log_one]
    norm_num
    linarith only [mul_inv_cancel₀ hp.ne']
  have hm : 1 / 2 - exp (81 + 4 * log β - 2 * β * Δ) ≤ freeSpontaneous β Δ := by
    apply remove_pins hd hp
    intro N p
    have hh := (Order.history_peierls N p hp hd).trans (Order.paid_activity N p he)
    rw [show -(2 * β * Δ - 81 - 4 * log β) = 81 + 4 * log β - 2 * β * Δ by ring] at hh
    linarith [exp_pos (81 + 4 * log β - 2 * β * Δ)]
  linarith

lemma site_bound {x : ℝ} (hx : 0 ≤ x) : exp (-x) / 2 ≤ sitePressure x := by
  have hu := exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + exp (-x)))
  field_simp
  nlinarith [exp_pos (-x)]

/-- A lower bound on the pressure of the free magnet, in units of log Z
per site, suffices to exclude a thin interval near full polarization. -/
lemma deficit_transfer (hb : 1 ≤ β) (hd : 0 ≤ Δ)
    (hp : ∀ᶠ N in atTop,
      exp (exp (-(2 * β * Δ)) / (1152 * β) * (Ising.box N).card) ≤ fieldZ N β Δ 0) :
    exp (-(2 * β * Δ)) / (2304 * β * (2 * β * Δ + log (2304 * β))) ≤
      1 / 2 - freeSpontaneous β Δ := by
  have hβ := zero_lt_one.trans_le hb
  let t := 2 * β * Δ + log (2304 * β)
  have ht : 0 < t := add_pos_of_nonneg_of_pos (by positivity) (log_pos (by linarith))
  have hs : sitePressure t ≤ exp (-(2 * β * Δ)) / (2304 * β) := by
    refine (log_le_sub_one_of_pos (by positivity : 0 < 1 + exp (-t))).trans_eq ?_
    unfold t
    rw [neg_add, exp_add, exp_neg (log _), exp_log (by positivity)]
    ring
  rw [← div_div]
  refine le_trans (div_le_div_of_nonneg_right ?_ ht.le)
    (deficit_of_pressure hβ hd ht hp)
  linarith only [hs, show exp (-(2 * β * Δ)) / (1152 * β) =
    2 * (exp (-(2 * β * Δ)) / (2304 * β)) by ring]

end
end QM.ManyBody.XXZ.Blocks
