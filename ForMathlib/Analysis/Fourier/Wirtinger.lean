/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.Fourier.AddCircle

/-! # Wirtinger's inequality on the interval of length 2π -/

open MeasureTheory Set Real

namespace Interval

private lemma inL2 {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioc 0 (2 * π))) := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  exact ((hf.norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-- The nonzero integer frequencies have modulus at least one. -/
theorem wirtinger {f g : ℝ → ℂ} (h : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (hp : f (2 * π) = f 0) (hm : ∫ t in (0 : ℝ)..2 * π, f t = 0) :
    (∫ t in (0 : ℝ)..2 * π, ‖f t‖ ^ 2) ≤ ∫ t in (0 : ℝ)..2 * π, ‖g t‖ ^ 2 := by
  have ht : 0 < 2 * π := by positivity
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (h t).continuousAt
  apply le_of_mul_le_mul_left _ (inv_pos.mpr (sub_pos.mpr ht))
  refine hasSum_le ?_ (hasSum_sq_fourierCoeffOn ht (inL2 hf))
    (hasSum_sq_fourierCoeffOn ht (inL2 hg))
  intro n
  by_cases hn : n = 0
  · subst n
    simpa [fourierCoeffOn_eq_integral, hm] using sq_nonneg ‖fourierCoeffOn ht g 0‖
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [fourierCoeffOn_of_hasDerivAt ht hn (fun t _ ↦ h t) (hg.intervalIntegrable _ _), hp]
  have hi : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  simp only [sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero, Complex.ofReal_mul,
    Complex.ofReal_ofNat, norm_mul, norm_div, norm_one, norm_neg, Complex.norm_I,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_intCast,
    abs_of_pos pi_pos, mul_one]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 * π * ‖fourierCoeffOn ht g n‖)]

end Interval
