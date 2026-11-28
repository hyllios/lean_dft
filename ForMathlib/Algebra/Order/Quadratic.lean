/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quadratic inequalities for variational arguments

Pure real arithmetic behind the scaling inequality and the Euler–Lagrange equation of a
normalised minimiser of a quadratic energy.

## Main results

* `eq_zero_of_forall_quad_nonneg`: `0 ≤ 2 s a + s² c` for all `s` forces `a = 0`.
* `mul_le_of_forall_sq_mul`: from `E ≤ c² Q` on the normalised ray `c² N = 1` to `E N ≤ Q`.
* `eq_of_forall_quad_le`: the first variation of a quadratic Rayleigh quotient vanishes.
-/

/-- A quadratic `2 s a + s² c` that is nonnegative for all `s` has `a = 0`. -/
lemma eq_zero_of_forall_quad_nonneg {a c : ℝ} (h : ∀ s : ℝ, 0 ≤ 2 * s * a + s ^ 2 * c) :
    a = 0 := by
  set k := |c| + 1
  have hk : 0 < k := by positivity
  have h1 := h (-a / k)
  have e : 2 * (-a / k) * a + (-a / k) ^ 2 * c = a ^ 2 * (c - 2 * k) / k ^ 2 := by
    field_simp; ring
  rw [e] at h1
  have h2 : 0 ≤ a ^ 2 * (c - 2 * k) := by
    have := mul_nonneg h1 (sq_nonneg k)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have h3 : c - 2 * k < 0 := by simp only [k]; linarith [le_abs_self c, abs_nonneg c]
  have : a ^ 2 ≤ 0 := by nlinarith [sq_nonneg a]
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg a))

/-- From `E ≤ Q(cφ)` on the normalised ray to `E · N ≤ Q` (`Q, N` homogeneous of degree 2). -/
lemma mul_le_of_forall_sq_mul {E Q N : ℝ} (hN : 0 ≤ N) (hnull : N = 0 → 0 ≤ Q)
    (h : ∀ c : ℝ, c ^ 2 * N = 1 → E ≤ c ^ 2 * Q) : E * N ≤ Q := by
  rcases hN.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact hnull h0.symm
  · have e : (1 / √N) ^ 2 = 1 / N := by rw [div_pow, one_pow, Real.sq_sqrt hN]
    have := h (1 / √N) (by rw [e, one_div_mul_cancel h0.ne'])
    rwa [e, one_div_mul_eq_div, le_div_iff₀ h0] at this

/-- First variation of a quadratic Rayleigh quotient at a normalised minimiser. -/
lemma eq_of_forall_quad_le {E b i q n : ℝ}
    (h : ∀ s : ℝ, E * (1 + 2 * s * i + s ^ 2 * n) ≤ E + 2 * s * b + s ^ 2 * q) : b = E * i := by
  have := eq_zero_of_forall_quad_nonneg (a := b - E * i) (c := q - E * n) fun s => by
    nlinarith [h s]
  linarith
