/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Blocks.Gas

/-!
# Exact low-temperature activation of the spontaneous moment

## Main results

* For 0 < Δ ≤ 1 the spontaneous magnetization deficit has activation
  energy 2Δ. The logarithmic error is uniform in the anisotropy.
* The relative activation law persists in joint limits for which
  log β is negligible compared with βΔ.
-/

namespace QM.ManyBody.XXZ
open Real Filter
noncomputable section

variable {β Δ : ℝ}

private lemma prefactor (hb : 1 ≤ β) (hd : 0 < Δ) (hu : Δ ≤ 1) :
    log (2304 * β * (2 * β * Δ + log (2304 * β))) ≤ 24 + 2 * log β := by
  have hp := zero_lt_one.trans_le hb
  have hl : 0 < log (2304 * β) := log_pos (by linarith)
  have he : 2304 * β * (2 * β * Δ + log (2304 * β)) ≤ (2 : ℝ) ^ 24 * β ^ 2 := by
    have hh : 2 * β * Δ + log (2304 * β) ≤ 2306 * β := by
      linarith [log_le_sub_one_of_pos (by positivity : 0 < 2304 * β),
        mul_le_mul_of_nonneg_left hu hp.le]
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2304 * β by positivity), sq_nonneg β]
  refine (log_le_log (by positivity) he).trans ?_
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
  push_cast
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The probability and contour estimates have matching exponential
rates and explicit polynomial corrections, uniformly down to weak axes. -/
theorem activation_bounds (hb : 1 ≤ β) (hd : 0 < Δ) (hu : Δ ≤ 1) :
    -(81 + 4 * log β) ≤ -log (1 / 2 - freeSpontaneous β Δ) - 2 * β * Δ ∧
    -log (1 / 2 - freeSpontaneous β Δ) - 2 * β * Δ ≤ 24 + 2 * log β := by
  have hp := zero_lt_one.trans_le hb
  have ht : 0 < 2 * β * Δ + log (2304 * β) :=
    add_pos (by positivity) (log_pos (by linarith))
  have hl := log_le_log (by positivity : 0 < exp (-(2 * β * Δ)) /
    (2304 * β * (2 * β * Δ + log (2304 * β)))) (Blocks.Packet.thermal_lower hb hd.le)
  rw [log_div (exp_pos _).ne' (by positivity), log_exp] at hl
  have he := log_le_log (sub_pos.mpr (Blocks.strict_deficit hp hd.le))
    (Blocks.thermal_upper hb hd hu)
  rw [log_exp] at he
  constructor
  · linarith only [he]
  · linarith only [hl, prefactor hb hd hu]

private lemma activation_error (hb : exp 1 ≤ β) (hd : 0 < Δ) (hu : Δ ≤ 1) :
    |-log (1 / 2 - freeSpontaneous β Δ) - 2 * β * Δ| ≤ 85 * log β := by
  have hp : 1 ≤ β := (one_le_exp_iff.mpr zero_le_one).trans hb
  have hl := log_le_log (exp_pos _) hb
  rw [log_exp] at hl
  obtain ⟨hl₁,hl₂⟩ := activation_bounds hp hd hu
  rw [abs_le]
  constructor <;> linarith

/-- Activation energy of the free spontaneous magnetization deficit
in the spin-half square-lattice XXZ model. The two limits defining
spontaneous magnetization are taken before cooling. -/
theorem activation (hd : 0 < Δ) (hu : Δ ≤ 1) :
    Tendsto (fun β : ℝ => -log (1 / 2 - freeSpontaneous β Δ) / β) atTop (nhds (2 * Δ)) := by
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul 85
  simp only [pow_one, one_mul, add_zero, mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop (exp 1)] with β hb
  have hp := (exp_pos 1).trans_le hb
  rw [Real.norm_eq_abs, div_sub' hp.ne', abs_div, abs_of_pos hp, ← mul_div_assoc,
    show β * (2 * Δ) = 2 * β * Δ by ring]
  exact div_le_div_of_nonneg_right (activation_error hb hd hu) hp.le

/-- The anisotropy may also tend to zero along the cooling path. -/
theorem relative_activation {α : Type*} {l : Filter α} {b d : α → ℝ}
    (hb : Tendsto b l atTop) (hd : ∀ᶠ i in l, 0 < d i ∧ d i ≤ 1)
    (hs : Tendsto (fun i => log (b i) / (b i * d i)) l (nhds 0)) :
    Tendsto (fun i => -log (1 / 2 - freeSpontaneous (b i) (d i)) / (b i * d i))
      l (nhds 2) := by
  have ht := hs.const_mul 85
  rw [mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hb.eventually (eventually_ge_atTop (exp 1)), hd] with i hi h
  have hp := mul_pos ((exp_pos 1).trans_le hi) h.1
  rw [Real.norm_eq_abs, div_sub' hp.ne', abs_div, abs_of_pos hp, ← mul_div_assoc,
    show b i * d i * 2 = 2 * b i * d i by ring]
  exact div_le_div_of_nonneg_right (activation_error hi h.1 h.2) hp.le

end
end QM.ManyBody.XXZ
