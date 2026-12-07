/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The nonretarded Lifshitz integral

For `0 ≤ a < 1` and `D > 0`,
`∫₀^∞ q log (1 - a e^{-2qD}) dq = -Li₃(a) / (4 D²)`, where `Li₃(a) = ∑_{n ≥ 1} aⁿ / n³` is the
trilogarithm (`trilog`). This is the momentum integral of the nonretarded Lifshitz free energy
between two half-spaces; with `a` the product of the two electrostatic reflection coefficients it
gives the Hamaker law `F/A = -A_H / (12π D²)`.

## Main results

* `integral_Ioi_mul_exp_neg_mul`: `∫₀^∞ q e^{-bq} dq = 1 / b²` for `b > 0`.
* `integral_Ioi_mul_log_one_sub_mul_exp`: the Lifshitz integral.

The proof expands `-log (1 - x) = ∑ x^{n+1} / (n+1)` and integrates term by term; the integrals of
the absolute values are summable because `a < 1`.
-/

open Real Set Filter Topology MeasureTheory

namespace Lifshitz

/-- The trilogarithm `Li₃(a) = ∑_{n ≥ 1} aⁿ / n³`. -/
noncomputable def trilog (a : ℝ) : ℝ := ∑' n : ℕ, a ^ (n + 1) / ((n : ℝ) + 1) ^ 3

lemma hasDerivAt_mul_exp_antideriv {b : ℝ} (hb : 0 < b) (q : ℝ) :
    HasDerivAt (fun q => -(q / b + 1 / b ^ 2) * exp (-(b * q))) (q * exp (-(b * q))) q := by
  have he : HasDerivAt (fun q => exp (-(b * q))) (exp (-(b * q)) * (-(b * 1))) q :=
    (((hasDerivAt_id' q).const_mul b).neg).exp
  have hl := (((hasDerivAt_id' q).div_const b).add_const (1 / b ^ 2)).neg
  refine (hl.mul he).congr_deriv ?_
  simp only [Pi.neg_apply]
  field_simp
  ring

lemma tendsto_mul_exp_antideriv {b : ℝ} (hb : 0 < b) :
    Tendsto (fun q => -(q / b + 1 / b ^ 2) * exp (-(b * q))) atTop (𝓝 0) := by
  have hbq : Tendsto (fun q : ℝ => b * q) atTop atTop := tendsto_id.const_mul_atTop hb
  have h1 : Tendsto (fun q : ℝ => (b * q) ^ 1 * exp (-(b * q))) atTop (𝓝 0) :=
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hbq
  have h0 : Tendsto (fun q : ℝ => exp (-(b * q))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp hbq
  have := (h1.const_mul (-(1 / b ^ 2))).add (h0.const_mul (-(1 / b ^ 2)))
  simp only [mul_zero, add_zero] at this
  refine this.congr fun q => ?_
  field_simp
  ring

lemma integrableOn_Ioi_mul_exp_neg_mul {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun q => q * exp (-(b * q))) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun q _ => hasDerivAt_mul_exp_antideriv hb q)
    (fun _ hq => mul_nonneg (mem_Ioi.mp hq).le (exp_pos _).le) (tendsto_mul_exp_antideriv hb)

/-- `∫₀^∞ q e^{-bq} dq = 1 / b²`. -/
theorem integral_Ioi_mul_exp_neg_mul {b : ℝ} (hb : 0 < b) :
    ∫ q in Ioi (0 : ℝ), q * exp (-(b * q)) = 1 / b ^ 2 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun q _ => hasDerivAt_mul_exp_antideriv hb q)
    (fun _ hq => mul_nonneg (mem_Ioi.mp hq).le (exp_pos _).le) (tendsto_mul_exp_antideriv hb)]
  simp

/-- The `n`-th term of the expansion of `q log (1 - a e^{-2Dq})`. -/
noncomputable def term (a D : ℝ) (n : ℕ) (q : ℝ) : ℝ :=
  -(a ^ (n + 1) / ((n : ℝ) + 1)) * (q * exp (-((2 * D * ((n : ℝ) + 1)) * q)))

lemma integral_term {a D : ℝ} (hD : 0 < D) (n : ℕ) :
    ∫ q in Ioi (0 : ℝ), term a D n q = -(a ^ (n + 1) / ((n : ℝ) + 1) ^ 3) / (4 * D ^ 2) := by
  have hb : 0 < 2 * D * ((n : ℝ) + 1) := by positivity
  rw [show (fun q => term a D n q) = fun q => -(a ^ (n + 1) / ((n : ℝ) + 1)) *
    (q * exp (-((2 * D * ((n : ℝ) + 1)) * q))) from rfl, integral_const_mul,
    integral_Ioi_mul_exp_neg_mul hb]
  field_simp
  ring

lemma integral_norm_term {a D : ℝ} (ha0 : 0 ≤ a) (hD : 0 < D) (n : ℕ) :
    ∫ q in Ioi (0 : ℝ), ‖term a D n q‖ = (a ^ (n + 1) / ((n : ℝ) + 1) ^ 3) / (4 * D ^ 2) := by
  have h : ∀ q ∈ Ioi (0 : ℝ), ‖term a D n q‖ = -term a D n q := by
    intro q hq
    rw [Real.norm_eq_abs, abs_of_nonpos]
    unfold term
    have : 0 ≤ a ^ (n + 1) / ((n : ℝ) + 1) := by positivity
    have : 0 ≤ q * exp (-((2 * D * ((n : ℝ) + 1)) * q)) :=
      mul_nonneg (le_of_lt hq) (exp_pos _).le
    nlinarith
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_neg, integral_term hD]
  ring

/-- **The nonretarded Lifshitz integral.**
`∫₀^∞ q log (1 - a e^{-2Dq}) dq = -Li₃(a) / (4 D²)` for `0 ≤ a < 1`, `D > 0`. -/
theorem integral_Ioi_mul_log_one_sub_mul_exp {a D : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hD : 0 < D) :
    ∫ q in Ioi (0 : ℝ), q * log (1 - a * exp (-(2 * D * q))) = -trilog a / (4 * D ^ 2) := by
  -- pointwise expansion on `q > 0`
  have hpt : ∀ q ∈ Ioi (0 : ℝ),
      q * log (1 - a * exp (-(2 * D * q))) = ∑' n, term a D n q := by
    intro q hq
    set x := a * exp (-(2 * D * q))
    have hx0 : 0 ≤ x := mul_nonneg ha0 (exp_pos _).le
    have hx1 : x < 1 := by
      have : exp (-(2 * D * q)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hq.out])
      nlinarith
    have hs := hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg hx0]; exact hx1)
    have hs' := hs.mul_left (-q)
    have hterm : ∀ n : ℕ, -q * (x ^ (n + 1) / ((n : ℝ) + 1)) = term a D n q := by
      intro n
      unfold term
      rw [show x ^ (n + 1) = a ^ (n + 1) * exp (-((2 * D * ((n : ℝ) + 1)) * q)) by
        rw [mul_pow, ← exp_nat_mul]; congr 2; push_cast; ring]
      ring
    simp only [hterm] at hs'
    rw [hs'.tsum_eq]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  -- interchange sum and integral
  have hint : ∀ n, Integrable (term a D n) (volume.restrict (Ioi 0)) := by
    intro n
    have hb : 0 < 2 * D * ((n : ℝ) + 1) := by positivity
    exact (integrableOn_Ioi_mul_exp_neg_mul hb).const_mul _
  have hsum : Summable fun n => ∫ q in Ioi (0 : ℝ), ‖term a D n q‖ := by
    simp only [integral_norm_term ha0 hD]
    refine Summable.div_const ?_ _
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_geometric_of_lt_one ha0 ha1).mul_left a)
    rw [pow_succ', div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ ((n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith [n.cast_nonneg (α := ℝ)])
    have : 0 ≤ a * a ^ n := by positivity
    nlinarith
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  simp only [integral_term hD]
  rw [tsum_div_const, tsum_neg, trilog, neg_div]

end Lifshitz
