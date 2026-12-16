/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Excess

/-!
# Error estimates for the damped density update

Measure the change before mixing to remove the dependence on the step size.

## Main results

* `defect_bounds` compares the unmixed change with the error in the imbalance.
* `energy_bounds` bounds the restricted energy excess at that imbalance.
* `cubic_limit` gives the leading error after cancelling the linear term.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology Propagator

variable {q : ℝ → ℝ} {a t K x : ℝ}

theorem step_difference (ha : 0 < a) (q : ℝ → ℝ) (x : ℝ) :
    |step q a x - x| = a * |step q 1 x - x| := by
  have he : step q a x - x = a * (step q 1 x - x) := by unfold step; ring
  rw [he, abs_mul, abs_of_pos ha]

theorem defect_bounds (hq : Law q) (hx : |x| ≤ 1) :
    (1 + q 1) * |x| ≤ |step q 1 x - x| ∧ |step q 1 x - x| ≤ (1 + q 0) * |x| := by
  have hm : |x| ∈ interval := ⟨abs_nonneg _, hx⟩
  have hp := hq.pos _ hm
  have he : step q 1 x - x = -((1 + q |x|) * x) := by unfold step; ring
  rw [he, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < 1 + q |x|)]
  exact ⟨mul_le_mul_of_nonneg_right
    (by linarith [hq.anti.antitoneOn hm one_mem hx]) (abs_nonneg _),
    mul_le_mul_of_nonneg_right
    (by linarith [hq.anti.antitoneOn zero_mem hm (abs_nonneg x)]) (abs_nonneg _)⟩

theorem energy_bounds (ht : 0 < t) (K : ℝ) (hx : |x| ≤ 1) :
    (t + K) * x ^ 2 ≤ excess t K x ∧ excess t K x ≤ (2*t + K) * x ^ 2 := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have hs := Real.sq_sqrt (sub_nonneg.mpr hx2)
  have hn := Real.sqrt_nonneg (1 - x ^ 2)
  have ho : √(1 - x ^ 2) ≤ 1 := by nlinarith [sq_nonneg x]
  have hlo : x ^ 2 ≤ 2 * (1 - √(1 - x ^ 2)) := by
    nlinarith [sq_nonneg (1 - √(1 - x ^ 2))]
  have hhi : 1 - √(1 - x ^ 2) ≤ x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left ho hn]
  simp only [excess, restricted, kinetic, zero_pow (by decide : 2 ≠ 0), sub_zero, Real.sqrt_one]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hlo ht.le]
  · nlinarith [mul_le_mul_of_nonneg_left hhi ht.le]

theorem cubic_step (ht : 0 < t) (hk : 0 < K) (x : ℝ) :
    step (ratio t K (fun _ => 1)) (t / (t + K)) x =
      K ^ 3 * x ^ 3 / ((t + K) * energy t (K*x) * (energy t (K*x) + t)) := by
  have hp := energy_pos ht (K*x)
  have hs : energy t (K*x) ^ 2 = t ^ 2 + (K*x) ^ 2 := Real.sq_sqrt (by positivity)
  rw [update, output]
  field_simp
  linear_combination K * x * hs

theorem cubic_limit (ht : 0 < t) (hk : 0 < K) :
    Tendsto (fun x => step (ratio t K (fun _ => 1)) (t / (t + K)) x / x ^ 3)
      (𝓝[≠] 0) (𝓝 (K ^ 3 / (2 * (t + K) * t ^ 2))) := by
  have he : Tendsto (fun x : ℝ => energy t (K*x)) (𝓝[≠] 0) (𝓝 t) := by
    have hc : Continuous (fun x : ℝ => energy t (K*x)) := by unfold energy; fun_prop
    simpa [energy,Real.sqrt_sq ht.le] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hd := (he.const_mul (t+K)).mul (he.add_const t)
  rw [show 2 * (t + K) * t ^ 2 = (t + K) * t * (t + t) by ring]
  apply (tendsto_const_nhds.div hd (by positivity)).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x ≠ 0 at hx
  rw [Pi.div_apply, cubic_step ht hk]
  have hp := energy_pos ht (K*x)
  field_simp

end

end DFT.Lattice.Bridge.Mixing
