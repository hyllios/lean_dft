/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# `∫₀^∞ log (1 + a² / s²) ds = π |a|`

This integral represents the absolute value as a superposition of the functions
`a ↦ log (1 + a² / s²)`. Applied to the eigenvalues of a Hermitian matrix `H`, it writes the trace
norm `Tr |H|` as an integral of `log det (1 + H² / s²)`, which turns determinant inequalities into
trace-norm inequalities.

The antiderivative is `G(s) = s log (s² + a²) - 2 s log s + 2 |a| arctan (s / |a|)`, which vanishes
at `s = 0` and tends to `π |a|` as `s → ∞`.

## Main results

* `Real.integrableOn_log_one_add_sq_div_sq`: the integrand is integrable on `(0, ∞)`.
* `Real.integral_log_one_add_sq_div_sq`: `∫ s in Ioi 0, log (1 + a² / s²) = π |a|`.
-/

open Filter Set MeasureTheory Topology

namespace Real

/-- The integrand is nonnegative. -/
lemma log_one_add_sq_div_sq_nonneg (a s : ℝ) : 0 ≤ log (1 + a ^ 2 / s ^ 2) := by
  have : 0 ≤ a ^ 2 / s ^ 2 := by positivity
  exact log_nonneg (by linarith)

/-- The antiderivative of `s ↦ log (1 + a² / s²)` on `[0, ∞)`. -/
private noncomputable def logAntideriv (a : ℝ) (s : ℝ) : ℝ :=
  s * log (s ^ 2 + a ^ 2) - 2 * (s * log s) + 2 * |a| * arctan (s / |a|)

private lemma logAntideriv_zero (a : ℝ) : logAntideriv a 0 = 0 := by
  simp [logAntideriv]

private lemma continuous_logAntideriv {a : ℝ} (ha : a ≠ 0) : Continuous (logAntideriv a) := by
  have hpos : ∀ s : ℝ, s ^ 2 + a ^ 2 ≠ 0 := fun s => by positivity
  unfold logAntideriv
  have hl : Continuous fun s : ℝ => log (s ^ 2 + a ^ 2) :=
    ((continuous_pow 2).add continuous_const).log hpos
  exact ((continuous_id.mul hl).sub (continuous_const.mul continuous_mul_log)).add
    (continuous_const.mul (continuous_arctan.comp (continuous_id.div_const _)))

private lemma hasDerivAt_logAntideriv {a : ℝ} (ha : a ≠ 0) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (logAntideriv a) (log (1 + a ^ 2 / s ^ 2)) s := by
  have hpos : s ^ 2 + a ^ 2 ≠ 0 := by positivity
  have habs : |a| ≠ 0 := abs_ne_zero.mpr ha
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + a ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const (a ^ 2)
  have h2 := (hasDerivAt_id' s).mul (h1.log hpos)
  have h3 := (hasDerivAt_mul_log hs.ne').const_mul 2
  have h4 := ((hasDerivAt_id' s).div_const |a|).arctan.const_mul (2 * |a|)
  have h := (h2.sub h3).add h4
  convert h using 1
  · rfl
  · have hlog : log (1 + a ^ 2 / s ^ 2) = log (s ^ 2 + a ^ 2) - 2 * log s := by
      rw [show 1 + a ^ 2 / s ^ 2 = (s ^ 2 + a ^ 2) / s ^ 2 by field_simp, log_div hpos
        (by positivity), log_pow]
      push_cast; ring
    rw [hlog]
    have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
    have hd : 1 + (s / |a|) ^ 2 = (s ^ 2 + a ^ 2) / a ^ 2 := by
      rw [div_pow, ha2]; field_simp; ring
    rw [hd]
    have ha' : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
    field_simp
    ring

private lemma logAntideriv_eq {a : ℝ} {s : ℝ} (hs : 0 < s) :
    logAntideriv a s = s * log (1 + a ^ 2 / s ^ 2) + 2 * |a| * arctan (s / |a|) := by
  have hpos : s ^ 2 + a ^ 2 ≠ 0 := by positivity
  rw [logAntideriv, show 1 + a ^ 2 / s ^ 2 = (s ^ 2 + a ^ 2) / s ^ 2 by field_simp,
    log_div hpos (by positivity), log_pow]
  push_cast; ring

private lemma tendsto_logAntideriv {a : ℝ} (ha : a ≠ 0) :
    Tendsto (logAntideriv a) atTop (𝓝 (π * |a|)) := by
  have habs : 0 < |a| := abs_pos.mpr ha
  -- `s log (1 + a²/s²) → 0`
  have h0 : Tendsto (fun s : ℝ => s * log (1 + a ^ 2 / s ^ 2)) atTop (𝓝 0) := by
    have hup : Tendsto (fun s : ℝ => a ^ 2 / s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with s hs
      exact mul_nonneg hs.le (log_one_add_sq_div_sq_nonneg a s)
    · filter_upwards [eventually_gt_atTop 0] with s hs
      have hl := log_le_sub_one_of_pos (show 0 < 1 + a ^ 2 / s ^ 2 by positivity)
      calc s * log (1 + a ^ 2 / s ^ 2) ≤ s * (a ^ 2 / s ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hs.le
        _ = a ^ 2 / s := by field_simp
  have harc : Tendsto (fun s : ℝ => arctan (s / |a|)) atTop (𝓝 (π / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
      (tendsto_id.atTop_div_const habs)
  have hsum := h0.add (harc.const_mul (2 * |a|))
  rw [show π * |a| = 0 + 2 * |a| * (π / 2) by ring]
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact (logAntideriv_eq hs).symm

/-- `s ↦ log (1 + a² / s²)` is integrable on `(0, ∞)`. -/
theorem integrableOn_log_one_add_sq_div_sq (a : ℝ) :
    IntegrableOn (fun s => log (1 + a ^ 2 / s ^ 2)) (Ioi 0) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  exact integrableOn_Ioi_deriv_of_nonneg (continuous_logAntideriv ha).continuousWithinAt
    (fun s hs => hasDerivAt_logAntideriv ha (mem_Ioi.mp hs))
    (fun s _ => log_one_add_sq_div_sq_nonneg a s)
    (tendsto_logAntideriv ha)

/-- `∫₀^∞ log (1 + a² / s²) ds = π |a|`. -/
theorem integral_log_one_add_sq_div_sq (a : ℝ) :
    ∫ s in Ioi 0, log (1 + a ^ 2 / s ^ 2) = π * |a| := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (continuous_logAntideriv ha).continuousWithinAt
    (fun s hs => hasDerivAt_logAntideriv ha (mem_Ioi.mp hs))
    (fun s _ => log_one_add_sq_div_sq_nonneg a s)
    (tendsto_logAntideriv ha), logAntideriv_zero, sub_zero]

end Real
