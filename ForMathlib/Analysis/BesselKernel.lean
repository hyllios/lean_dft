/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Bessel kernel of `-½Δ + λ`

For `λ > 0` on a real inner product space `E` of dimension `n`, the Green function of `-½Δ + λ` is
the heat-kernel subordination integral
`G_λ(x) = ∫₀^∞ (2π t)^{-n/2} e^{-|x|²/(2t)} e^{-λ t} dt`.
This file proves the properties needed for the regularity bootstrap of Kato's theorem (stage K3 of
the Kato regularity proposal (`git show 8f005a9:docs/proposals/kato-regularity-2026-11.md`)).

All bounds reduce to the inverse-Gamma integral `∫₀^∞ t^{-m} e^{-a/t} dt = a^{1-m} Γ(m-1)` and to
the inequality `|x|²/(2t) + λ t ≥ |x|²/(4t) + c |x|`, `c = √(λ/2)`.

## Main results

* `integral_rpow_neg_mul_exp_neg_div`: the inverse-Gamma integral.
* `besselKernel`, `besselKernel_pos`, `besselKernel_le`: definition, positivity and the bound
  `G_λ(x) ≤ C |x|^{2-n} e^{-c|x|}` (`n ≥ 3`).
* `memLp_besselKernel`: `G_λ ∈ L^q` for `1 ≤ q < n/(n-2)`.
* `besselGrad`, `hasFDerivAt_besselKernel`: the gradient kernel; `G_λ` is differentiable off `0`
  with gradient `besselGrad`.
* `norm_besselGrad_le`: `|∇G_λ(x)| ≤ C |x|^{1-n} e^{-c|x|}`.
* `norm_besselGrad_sub_le`: `|∇G_λ(x) - ∇G_λ(x')| ≤ C |x - x'| |x|^{-n}` for `|x - x'| ≤ |x|/2`.
* `memLp_besselGrad`: `∇G_λ ∈ L^q` for `1 ≤ q < n/(n-1)`.
* `integrable_besselKernel`, `integral_besselKernel`: `∫ G_λ = 1/λ`.
* `fourier_besselKernel`: `𝓕 G_λ (ξ) = 1/(2π²|ξ|² + λ)`.
* `norm_besselGrad_sub_le_exp`, `exists_norm_besselGrad_sub_le`, `exists_norm_besselGrad_le`:
  the decaying difference and size bounds in the form used by the bootstrap.
-/

namespace ForMathlib

open MeasureTheory Set Filter Topology Real Module FourierTransform

/-! ### The inverse-Gamma integral -/

/-- `∫₀^∞ t^{-m} e^{-a/t} dt = a^{1-m} Γ(m-1)` for `m > 1`, `a > 0`. -/
theorem integral_rpow_neg_mul_exp_neg_div {m a : ℝ} (hm : 1 < m) (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t ^ (-m) * exp (-(a / t)) = a ^ (1 - m) * Gamma (m - 1) := by
  rw [← integral_comp_rpow_Ioi (fun t => t ^ (-m) * exp (-(a / t))) (p := -1) (by norm_num)]
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := m - 1) (r := a) (by linarith) ha
  rw [show (1 / a) ^ (m - 1) = a ^ (1 - m) by
    rw [one_div, inv_rpow ha.le, ← rpow_neg ha.le]; ring_nf] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  simp only [smul_eq_mul]
  rw [← rpow_mul hx.le, rpow_neg_one, div_inv_eq_mul]
  have : x ^ ((-1 : ℝ) - 1) * x ^ ((-1 : ℝ) * -m) = x ^ (m - 1 - 1) := by
    rw [← rpow_add hx]; ring_nf
  rw [abs_neg, abs_one, one_mul, ← mul_assoc, this]

lemma integrableOn_rpow_neg_mul_exp_neg_div {m a : ℝ} (hm : 1 < m) (ha : 0 < a) :
    IntegrableOn (fun t => t ^ (-m) * exp (-(a / t))) (Ioi (0 : ℝ)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_rpow_neg_mul_exp_neg_div hm ha]
  exact (mul_pos (rpow_pos_of_pos ha _) (Gamma_pos_of_pos (by linarith))).ne'

/-! ### The kernel -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (E) in
/-- The dimension of `E` as a real number. -/
noncomputable abbrev dimR : ℝ := finrank ℝ E

/-- The integrand `(2π t)^{-n/2} e^{-|x|²/(2t)} e^{-λ t}`. -/
noncomputable def besselIntegrand (lam : ℝ) (x : E) (t : ℝ) : ℝ :=
  (2 * π * t) ^ (-dimR E / 2) * exp (-(‖x‖ ^ 2 / (2 * t))) * exp (-(lam * t))

/-- **The Bessel kernel** of `-½Δ + λ`: `G_λ(x) = ∫₀^∞ (2π t)^{-n/2} e^{-|x|²/(2t)} e^{-λ t} dt`. -/
noncomputable def besselKernel (lam : ℝ) (x : E) : ℝ :=
  ∫ t in Ioi (0 : ℝ), besselIntegrand lam x t

lemma besselIntegrand_pos (lam : ℝ) (x : E) {t : ℝ} (ht : 0 < t) : 0 < besselIntegrand lam x t := by
  unfold besselIntegrand; have := rpow_pos_of_pos (by positivity : 0 < 2 * π * t) (-dimR E / 2)
  positivity

/-- `r²/(2t) + λ t ≥ r²/(4t) + √(λ/2) r`. -/
lemma exp_neg_le {lam t r : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    exp (-(r ^ 2 / (2 * t))) * exp (-(lam * t)) ≤
      exp (-(√(lam / 2) * r)) * exp (-((r ^ 2 / 4) / t)) := by
  rw [← exp_add, ← exp_add, exp_le_exp]
  set c := √(lam / 2)
  have hc : c ^ 2 = lam / 2 := sq_sqrt (by positivity)
  have e : (r - 2 * c * t) ^ 2 / (4 * t) = r ^ 2 / (4 * t) - c * r + c ^ 2 * t := by
    field_simp; ring
  have h2 : r ^ 2 / (2 * t) = 2 * (r ^ 2 / (4 * t)) := by field_simp; ring
  have h3 : (r ^ 2 / 4) / t = r ^ 2 / (4 * t) := by field_simp
  have h0 : 0 ≤ (r - 2 * c * t) ^ 2 / (4 * t) := by positivity
  rw [hc] at e
  nlinarith [mul_pos hlam ht]

/-- The dominating function: `(2π)^{-n/2} e^{-c r} t^{-n/2} e^{-(r²/4)/t}`. -/
lemma besselIntegrand_le {lam : ℝ} (hlam : 0 < lam) (x : E) {t : ℝ} (ht : 0 < t) :
    besselIntegrand lam x t ≤ (2 * π) ^ (-dimR E / 2) * exp (-(√(lam / 2) * ‖x‖)) *
      (t ^ (-(dimR E / 2)) * exp (-((‖x‖ ^ 2 / 4) / t))) := by
  unfold besselIntegrand
  rw [mul_rpow (by positivity) ht.le, neg_div]
  have h := exp_neg_le (r := ‖x‖) hlam ht
  have hp : 0 ≤ (2 * π) ^ (-(dimR E / 2)) * t ^ (-(dimR E / 2)) := by positivity
  calc (2 * π) ^ (-(dimR E / 2)) * t ^ (-(dimR E / 2)) * exp (-(‖x‖ ^ 2 / (2 * t))) *
        exp (-(lam * t))
      = (2 * π) ^ (-(dimR E / 2)) * t ^ (-(dimR E / 2)) *
          (exp (-(‖x‖ ^ 2 / (2 * t))) * exp (-(lam * t))) := by ring
    _ ≤ (2 * π) ^ (-(dimR E / 2)) * t ^ (-(dimR E / 2)) *
          (exp (-(√(lam / 2) * ‖x‖)) * exp (-((‖x‖ ^ 2 / 4) / t))) :=
        mul_le_mul_of_nonneg_left h hp
    _ = _ := by ring

variable (E) in
/-- The constant of the kernel bound: `(2π)^{-n/2} 4^{n/2-1} Γ(n/2-1)`. -/
noncomputable def besselConst : ℝ :=
  (2 * π) ^ (-dimR E / 2) * 4 ^ (dimR E / 2 - 1) * Gamma (dimR E / 2 - 1)

lemma measurable_besselIntegrand (lam : ℝ) (x : E) : Measurable (besselIntegrand lam x) := by
  unfold besselIntegrand; fun_prop

lemma integrableOn_besselIntegrand {lam : ℝ} (hlam : 0 < lam) (hn : 3 ≤ finrank ℝ E) {x : E}
    (hx : x ≠ 0) : IntegrableOn (besselIntegrand lam x) (Ioi (0 : ℝ)) := by
  have hm : 1 < dimR E / 2 := by
    have : (3 : ℝ) ≤ dimR E := by exact_mod_cast hn
    linarith
  have ha : 0 < ‖x‖ ^ 2 / 4 := by have := norm_pos_iff.mpr hx; positivity
  refine Integrable.mono' (((integrableOn_rpow_neg_mul_exp_neg_div hm ha).const_mul
    ((2 * π) ^ (-dimR E / 2) * exp (-(√(lam / 2) * ‖x‖))))) ?_ ?_
  · exact (measurable_besselIntegrand lam x).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : 0 < t) => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (besselIntegrand_pos lam x ht)]
    exact (besselIntegrand_le hlam x ht).trans_eq (by ring)

/-- `G_λ(x) > 0` for `x ≠ 0`. -/
theorem besselKernel_pos {lam : ℝ} (hlam : 0 < lam) (hn : 3 ≤ finrank ℝ E) {x : E} (hx : x ≠ 0) :
    0 < besselKernel lam x := by
  unfold besselKernel
  rw [integral_pos_iff_support_of_nonneg_ae _ (integrableOn_besselIntegrand hlam hn hx)]
  · have : Ioi (0 : ℝ) ⊆ Function.support (besselIntegrand lam x) :=
      fun t ht => (besselIntegrand_pos lam x ht).ne'
    rw [Measure.restrict_apply' measurableSet_Ioi]
    calc (0 : ENNReal) < volume (Ioi (0 : ℝ)) := by simp
      _ = volume (Function.support (besselIntegrand lam x) ∩ Ioi 0) := by
          rw [inter_eq_right.mpr this]
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t ht => (besselIntegrand_pos lam x ht).le)

lemma besselKernel_nonneg (lam : ℝ) (x : E) : 0 ≤ besselKernel lam x :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht => (besselIntegrand_pos lam x ht).le

/-- **The kernel bound**: `G_λ(x) ≤ C |x|^{2-n} e^{-c|x|}` with `c = √(λ/2)`, `n ≥ 3`, `x ≠ 0`. -/
theorem besselKernel_le {lam : ℝ} (hlam : 0 < lam) (hn : 3 ≤ finrank ℝ E) {x : E} (hx : x ≠ 0) :
    besselKernel lam x ≤ besselConst E * ‖x‖ ^ (2 - dimR E) * exp (-(√(lam / 2) * ‖x‖)) := by
  have hm : 1 < dimR E / 2 := by
    have : (3 : ℝ) ≤ dimR E := by exact_mod_cast hn
    linarith
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ha : 0 < ‖x‖ ^ 2 / 4 := by positivity
  unfold besselKernel
  refine (integral_mono_of_nonneg ?_ ((integrableOn_rpow_neg_mul_exp_neg_div hm ha).const_mul
    ((2 * π) ^ (-dimR E / 2) * exp (-(√(lam / 2) * ‖x‖)))) ?_).trans_eq ?_
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t ht => (besselIntegrand_pos lam x ht).le)
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t ht => besselIntegrand_le hlam x ht)
  · rw [integral_const_mul, integral_rpow_neg_mul_exp_neg_div hm ha, besselConst]
    have h4 : (‖x‖ ^ 2 / 4) ^ (1 - dimR E / 2) =
        4 ^ (dimR E / 2 - 1) * ‖x‖ ^ (2 - dimR E) := by
      rw [div_rpow (by positivity) (by norm_num), ← rpow_natCast, ← rpow_mul hr.le,
        div_eq_mul_inv, ← rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
      push_cast; ring_nf
    rw [h4]; ring

/-! ### The gradient -/

/-- The scalar profile of the gradient, `∫₀^∞ (2π t)^{-n/2} t^{-1} e^{-|x|²/(2t)} e^{-λ t} dt`. -/
noncomputable def besselGradProfile (lam : ℝ) (x : E) : ℝ :=
  ∫ t in Ioi (0 : ℝ), besselIntegrand lam x t * t⁻¹

/-- **The gradient kernel**
`∇G_λ(x) = -(∫₀^∞ (2π t)^{-n/2} t^{-1} e^{-|x|²/(2t)} e^{-λ t} dt) x`. -/
noncomputable def besselGrad (lam : ℝ) (x : E) : E := -besselGradProfile lam x • x

lemma rpow_neg_mul_inv {t a : ℝ} (ht : 0 < t) : t ^ (-a) * t⁻¹ = t ^ (-(a + 1)) := by
  rw [← rpow_neg_one, ← rpow_add ht]; ring_nf

/-- Without the exponential decay: for `ρ ≤ |y|`,
`(2π t)^{-n/2} e^{-|y|²/(2t)} e^{-λ t} ≤ (2π)^{-n/2} t^{-n/2} e^{-(ρ²/2)/t}`. -/
lemma besselIntegrand_le_of_le {lam : ℝ} (hlam : 0 ≤ lam) {y : E} {t ρ : ℝ} (ht : 0 < t)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ‖y‖) :
    besselIntegrand lam y t ≤
      (2 * π) ^ (-dimR E / 2) * (t ^ (-(dimR E / 2)) * exp (-((ρ ^ 2 / 2) / t))) := by
  unfold besselIntegrand
  rw [mul_rpow (by positivity) ht.le, neg_div]
  have h1 : exp (-(‖y‖ ^ 2 / (2 * t))) ≤ exp (-((ρ ^ 2 / 2) / t)) := by
    rw [exp_le_exp, neg_le_neg_iff, div_div]
    gcongr
  have h2 : exp (-(lam * t)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hA : 0 ≤ (2 * π) ^ (-(dimR E / 2)) * t ^ (-(dimR E / 2)) := by positivity
  calc (2 * π) ^ (-(dimR E / 2)) * t ^ (-(dimR E / 2)) * exp (-(‖y‖ ^ 2 / (2 * t))) *
        exp (-(lam * t))
      = ((2 * π) ^ (-(dimR E / 2)) * t ^ (-(dimR E / 2))) *
          (exp (-(‖y‖ ^ 2 / (2 * t))) * exp (-(lam * t))) := by ring
    _ ≤ ((2 * π) ^ (-(dimR E / 2)) * t ^ (-(dimR E / 2))) *
          (exp (-((ρ ^ 2 / 2) / t)) * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (exp_pos _).le (exp_pos _).le) hA
    _ = _ := by ring

/-- The same bound multiplied by `t⁻¹`. -/
lemma besselIntegrand_mul_inv_le_of_le {lam : ℝ} (hlam : 0 ≤ lam) {y : E} {t ρ : ℝ} (ht : 0 < t)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ‖y‖) :
    besselIntegrand lam y t * t⁻¹ ≤
      (2 * π) ^ (-dimR E / 2) * (t ^ (-(dimR E / 2 + 1)) * exp (-((ρ ^ 2 / 2) / t))) := by
  have h := mul_le_mul_of_nonneg_right (besselIntegrand_le_of_le hlam ht hρ0 hρ)
    (inv_nonneg.mpr ht.le)
  refine h.trans_eq ?_
  rw [← rpow_neg_mul_inv ht]; ring

lemma one_lt_half_dim_add_one (hn : 1 ≤ finrank ℝ E) : 1 < dimR E / 2 + 1 := by
  have : (1 : ℝ) ≤ dimR E := by exact_mod_cast hn
  linarith

lemma integrableOn_besselIntegrand_mul_inv {lam : ℝ} (hlam : 0 ≤ lam) (hn : 1 ≤ finrank ℝ E)
    {x : E} (hx : x ≠ 0) :
    IntegrableOn (fun t => besselIntegrand lam x t * t⁻¹) (Ioi (0 : ℝ)) := by
  have ha : 0 < ‖x‖ ^ 2 / 2 := by have := norm_pos_iff.mpr hx; positivity
  refine Integrable.mono' ((integrableOn_rpow_neg_mul_exp_neg_div
    (one_lt_half_dim_add_one hn) ha).const_mul ((2 * π) ^ (-dimR E / 2)))
    ((measurable_besselIntegrand lam x).mul measurable_inv).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : 0 < t) => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (besselIntegrand_pos lam x ht) (inv_pos.mpr ht))]
  exact besselIntegrand_mul_inv_le_of_le hlam ht (norm_nonneg x) le_rfl

lemma besselGradProfile_nonneg (lam : ℝ) (x : E) : 0 ≤ besselGradProfile lam x :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht =>
    (mul_pos (besselIntegrand_pos lam x ht) (inv_pos.mpr ht)).le

variable (E) in
/-- The constant of the gradient bound: `(2π)^{-n/2} 4^{n/2} Γ(n/2)`. -/
noncomputable def besselGradConst : ℝ :=
  (2 * π) ^ (-dimR E / 2) * 4 ^ (dimR E / 2) * Gamma (dimR E / 2)

/-- **The gradient bound**: `|∇G_λ(x)| ≤ C |x|^{1-n} e^{-c|x|}`, `c = √(λ/2)`, for `x ≠ 0`. -/
theorem norm_besselGrad_le {lam : ℝ} (hlam : 0 < lam) (hn : 1 ≤ finrank ℝ E) {x : E}
    (hx : x ≠ 0) :
    ‖besselGrad lam x‖ ≤ besselGradConst E * ‖x‖ ^ (1 - dimR E) * exp (-(√(lam / 2) * ‖x‖)) := by
  have hm := one_lt_half_dim_add_one hn
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ha : 0 < ‖x‖ ^ 2 / 4 := by positivity
  have hprof : besselGradProfile lam x ≤ (2 * π) ^ (-dimR E / 2) *
      exp (-(√(lam / 2) * ‖x‖)) * ((‖x‖ ^ 2 / 4) ^ (1 - (dimR E / 2 + 1)) *
        Gamma (dimR E / 2 + 1 - 1)) := by
    unfold besselGradProfile
    rw [← integral_rpow_neg_mul_exp_neg_div hm ha, ← integral_const_mul]
    refine integral_mono_of_nonneg ?_ ((integrableOn_rpow_neg_mul_exp_neg_div hm ha).const_mul _) ?_
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht =>
        (mul_pos (besselIntegrand_pos lam x ht) (inv_pos.mpr ht)).le)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun t (ht : 0 < t) => ?_)
      have h := mul_le_mul_of_nonneg_right (besselIntegrand_le hlam x ht) (inv_nonneg.mpr ht.le)
      refine h.trans_eq ?_
      beta_reduce
      rw [← rpow_neg_mul_inv ht]; ring
  rw [besselGrad, norm_smul, norm_neg, Real.norm_eq_abs,
    abs_of_nonneg (besselGradProfile_nonneg lam x)]
  refine (mul_le_mul_of_nonneg_right hprof hr.le).trans_eq ?_
  have h4 : (‖x‖ ^ 2 / 4) ^ (1 - (dimR E / 2 + 1)) = 4 ^ (dimR E / 2) * ‖x‖ ^ (-dimR E) := by
    rw [div_rpow (by positivity) (by norm_num), ← rpow_natCast, ← rpow_mul hr.le,
      div_eq_mul_inv, ← rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    push_cast; ring_nf
  rw [h4, besselGradConst, show dimR E / 2 + 1 - 1 = dimR E / 2 by ring,
    show ‖x‖ ^ (1 - dimR E) = ‖x‖ ^ (-dimR E) * ‖x‖ by
      rw [show 1 - dimR E = -dimR E + 1 by ring, rpow_add hr, rpow_one]]
  ring

/-- The derivative of the integrand in `x`. -/
noncomputable def besselIntegrandDeriv (lam : ℝ) (x : E) (t : ℝ) : E →L[ℝ] ℝ :=
  -(besselIntegrand lam x t * t⁻¹) • innerSL ℝ x

lemma hasFDerivAt_besselIntegrand (lam : ℝ) (x : E) {t : ℝ} (ht : 0 < t) :
    HasFDerivAt (fun y => besselIntegrand lam y t) (besselIntegrandDeriv lam x t) x := by
  have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const ((2 * t)⁻¹)).neg.exp.const_mul
    ((2 * π * t) ^ (-dimR E / 2))).mul_const (exp (-(lam * t)))
  unfold besselIntegrand besselIntegrandDeriv
  convert h using 1
  · funext y; simp [div_eq_mul_inv]
  · ext v
    simp [besselIntegrand, div_eq_mul_inv]
    field_simp

/-- **The kernel is differentiable off `0`, with gradient `besselGrad`**. -/
theorem hasFDerivAt_besselKernel [FiniteDimensional ℝ E] {lam : ℝ} (hlam : 0 < lam)
    (hn : 3 ≤ finrank ℝ E) {x : E}
    (hx : x ≠ 0) :
    HasFDerivAt (besselKernel lam) (innerSL ℝ (besselGrad lam x)) x := by
  have hn1 : 1 ≤ finrank ℝ E := by omega
  set r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hball : ∀ y ∈ Metric.ball x (r / 2), r / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 3 * r / 2 := fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    constructor
    · have := norm_sub_norm_le x y; rw [norm_sub_rev] at hy; linarith
    · have := norm_le_norm_add_norm_sub' y x
      have := norm_sub_le_norm_sub_add_norm_sub y x x
      linarith [norm_le_insert' y x]
  have ha : 0 < (r / 2) ^ 2 / 2 := by positivity
  set bound : ℝ → ℝ := fun t => 3 * r / 2 * ((2 * π) ^ (-dimR E / 2) *
    (t ^ (-(dimR E / 2 + 1)) * exp (-(((r / 2) ^ 2 / 2) / t))))
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun y t => besselIntegrand lam y t) (F' := fun y t => besselIntegrandDeriv lam y t)
    (bound := bound) (Metric.ball_mem_nhds x (by positivity : 0 < r / 2))
    (Eventually.of_forall fun y => (measurable_besselIntegrand lam y).aestronglyMeasurable)
    (integrableOn_besselIntegrand hlam hn hx)
    ((((measurable_besselIntegrand lam x).mul measurable_inv).neg.smul_const
      (innerSL ℝ x)).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : 0 < t) y hy => by
      obtain ⟨h1, h2⟩ := hball y hy
      simp only [besselIntegrandDeriv, norm_smul, norm_neg, innerSL_apply_norm, Real.norm_eq_abs,
        abs_of_pos (mul_pos (besselIntegrand_pos lam y ht) (inv_pos.mpr ht))]
      have hb := besselIntegrand_mul_inv_le_of_le hlam.le ht (by positivity) h1
      simp only [bound]
      rw [mul_comm]
      exact mul_le_mul h2 hb
        (mul_pos (besselIntegrand_pos lam y ht) (inv_pos.mpr ht)).le (by positivity)))
    ((integrableOn_rpow_neg_mul_exp_neg_div (one_lt_half_dim_add_one hn1) ha).const_mul
      ((2 * π) ^ (-dimR E / 2)) |>.const_mul (3 * r / 2))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : 0 < t) y _ =>
      hasFDerivAt_besselIntegrand lam y ht))
  have hint : ∫ t in Ioi (0 : ℝ), besselIntegrandDeriv lam x t = innerSL ℝ (besselGrad lam x) := by
    simp only [besselIntegrandDeriv]
    rw [integral_smul_const, integral_neg]
    simp [besselGrad, besselGradProfile, map_smul]
  rw [hint] at h
  exact h

variable (E) in
/-- The constant of the gradient difference bound: `(2π)^{-n/2} 8^{n/2} (Γ(n/2) + 18 Γ(n/2+1))`. -/
noncomputable def besselGradDiffConst : ℝ :=
  (2 * π) ^ (-dimR E / 2) * 8 ^ (dimR E / 2) * (Gamma (dimR E / 2) + 18 * Gamma (dimR E / 2 + 1))

/-- **The difference bound for the gradient kernel**: if `x ≠ 0` and `|x - x'| ≤ |x|/2`, then
`|∇G_λ(x) - ∇G_λ(x')| ≤ C |x - x'| |x|^{-n}`. -/
theorem norm_besselGrad_sub_le [CompleteSpace E] {lam : ℝ} (hlam : 0 ≤ lam)
    (hn : 1 ≤ finrank ℝ E) {x x' : E}
    (hx : x ≠ 0) (hxx' : ‖x - x'‖ ≤ ‖x‖ / 2) :
    ‖besselGrad lam x - besselGrad lam x'‖ ≤
      besselGradDiffConst E * ‖x - x'‖ * ‖x‖ ^ (-dimR E) := by
  set r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  set d := dimR E
  have hd : (1 : ℝ) ≤ d := by simp only [d, dimR]; exact_mod_cast hn
  set a := (r / 2) ^ 2 / 2
  have ha : 0 < a := by positivity
  set S := Metric.closedBall x (r / 2)
  have hS : ∀ y ∈ S, r / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 3 * r / 2 := fun y hy => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    constructor
    · have := norm_sub_norm_le x y; rw [norm_sub_rev] at hy; linarith
    · have := norm_sub_le_norm_sub_add_norm_sub y x 0
      simp only [sub_zero] at this; linarith
  have hx'S : x' ∈ S := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hxx'
  have hxS : x ∈ S := Metric.mem_closedBall_self (by positivity)
  -- The per-`t` map and its derivative.
  set Φ : ℝ → E → E := fun t y => (besselIntegrand lam y t * t⁻¹) • y
  set M : ℝ → ℝ := fun t => (2 * π) ^ (-d / 2) * (t ^ (-(d / 2 + 1)) * exp (-(a / t))) +
    (2 * π) ^ (-d / 2) * (9 * r ^ 2 / 4) * (t ^ (-(d / 2 + 1 + 1)) * exp (-(a / t)))
  have hstep : ∀ t, 0 < t → ‖Φ t x' - Φ t x‖ ≤ M t * ‖x' - x‖ := by
    intro t ht
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fun y => (besselIntegrand lam y t * t⁻¹) • ContinuousLinearMap.id ℝ E +
        (t⁻¹ • besselIntegrandDeriv lam y t).smulRight y)
      (fun y _ => (((hasFDerivAt_besselIntegrand lam y ht).mul_const t⁻¹).smul
        (hasFDerivAt_id y)).hasFDerivWithinAt) (fun y hy => ?_) (convex_closedBall x (r / 2))
      hxS hx'S
    obtain ⟨h1, h2⟩ := hS y hy
    have hs := besselIntegrand_mul_inv_le_of_le hlam ht (by positivity) h1
    have hs0 : 0 ≤ besselIntegrand lam y t * t⁻¹ :=
      (mul_pos (besselIntegrand_pos lam y ht) (inv_pos.mpr ht)).le
    have hD : ‖t⁻¹ • besselIntegrandDeriv lam y t‖ =
        t⁻¹ * (besselIntegrand lam y t * t⁻¹) * ‖y‖ := by
      simp only [besselIntegrandDeriv, norm_smul, norm_neg, innerSL_apply_norm, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht), abs_of_nonneg hs0]; ring
    calc _ ≤ ‖(besselIntegrand lam y t * t⁻¹) • ContinuousLinearMap.id ℝ E‖ +
          ‖(t⁻¹ • besselIntegrandDeriv lam y t).smulRight y‖ := norm_add_le _ _
      _ ≤ (besselIntegrand lam y t * t⁻¹) * 1 +
            t⁻¹ * (besselIntegrand lam y t * t⁻¹) * ‖y‖ * ‖y‖ := by
          rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, hD, Real.norm_eq_abs,
            abs_of_nonneg hs0]
          gcongr
          exact ContinuousLinearMap.norm_id_le
      _ = (besselIntegrand lam y t * t⁻¹) * (1 + t⁻¹ * ‖y‖ ^ 2) := by ring
      _ ≤ ((2 * π) ^ (-d / 2) * (t ^ (-(d / 2 + 1)) * exp (-(a / t)))) *
            (1 + t⁻¹ * (9 * r ^ 2 / 4)) := by
          gcongr
          nlinarith [norm_nonneg y]
      _ = M t := by
          simp only [M]
          rw [← rpow_neg_mul_inv (a := d / 2 + 1) ht]; ring
  -- Integrability.
  have hJ1 := integrableOn_rpow_neg_mul_exp_neg_div (one_lt_half_dim_add_one hn) ha
  have hJ2 := integrableOn_rpow_neg_mul_exp_neg_div (m := d / 2 + 1 + 1) (by linarith) ha
  have hM : IntegrableOn M (Ioi (0 : ℝ)) := (hJ1.const_mul _).add (hJ2.const_mul _)
  have hΦ : ∀ y, y ≠ 0 → IntegrableOn (fun t => Φ t y) (Ioi (0 : ℝ)) := fun y hy =>
    (integrableOn_besselIntegrand_mul_inv hlam hn hy).smul_const y
  have hgrad : ∀ y, besselGrad lam y = -∫ t in Ioi (0 : ℝ), Φ t y := fun y => by
    simp only [Φ, besselGrad, besselGradProfile]
    rw [integral_smul_const, neg_smul]
  have hx' : x' ≠ 0 := by
    intro h; have := (hS x' hx'S).1; rw [h, norm_zero] at this; linarith
  rw [hgrad, hgrad, neg_sub_neg, ← integral_sub (hΦ x' hx') (hΦ x hx)]
  refine (norm_integral_le_of_norm_le (hM.mul_const ‖x' - x‖)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hstep))).trans_eq ?_
  rw [integral_mul_const, integral_add (hJ1.const_mul _) (hJ2.const_mul _), integral_const_mul,
    integral_const_mul, integral_rpow_neg_mul_exp_neg_div (one_lt_half_dim_add_one hn) ha,
    integral_rpow_neg_mul_exp_neg_div (m := d / 2 + 1 + 1) (by linarith) ha, norm_sub_rev]
  have ha' : a = r ^ 2 / 8 := by simp only [a]; ring
  have e1 : a ^ (1 - (d / 2 + 1)) = 8 ^ (d / 2) * r ^ (-d) := by
    rw [ha', div_rpow (by positivity) (by norm_num), ← rpow_natCast, ← rpow_mul hr.le,
      div_eq_mul_inv, ← rpow_neg (by norm_num : (0 : ℝ) ≤ 8)]
    push_cast; ring_nf
  have e2 : (9 * r ^ 2 / 4) * a ^ (1 - (d / 2 + 1 + 1)) = 18 * (8 ^ (d / 2) * r ^ (-d)) := by
    rw [show 1 - (d / 2 + 1 + 1) = (1 - (d / 2 + 1)) + (-1 : ℝ) by ring, rpow_add ha, e1,
      rpow_neg_one, ha']
    field_simp; ring
  rw [show d / 2 + 1 - 1 = d / 2 by ring, show d / 2 + 1 + 1 - 1 = d / 2 + 1 by ring,
    besselGradDiffConst]
  change ((2 * π) ^ (-d / 2) * (a ^ (1 - (d / 2 + 1)) * Gamma (d / 2)) +
      (2 * π) ^ (-d / 2) * (9 * r ^ 2 / 4) * (a ^ (1 - (d / 2 + 1 + 1)) * Gamma (d / 2 + 1))) *
        ‖x - x'‖ = (2 * π) ^ (-d / 2) * 8 ^ (d / 2) * (Gamma (d / 2) + 18 * Gamma (d / 2 + 1)) *
          ‖x - x'‖ * r ^ (-d)
  rw [show (2 * π) ^ (-d / 2) * (9 * r ^ 2 / 4) * (a ^ (1 - (d / 2 + 1 + 1)) * Gamma (d / 2 + 1)) =
    (2 * π) ^ (-d / 2) * ((9 * r ^ 2 / 4) * a ^ (1 - (d / 2 + 1 + 1))) * Gamma (d / 2 + 1) by ring,
    e1, e2]
  ring

/-! ### Measurability and `L^q` -/

variable [MeasurableSpace E] [BorelSpace E]

lemma measurable_besselIntegrand_uncurry (lam : ℝ) :
    Measurable (Function.uncurry (besselIntegrand (E := E) lam)) := by
  unfold besselIntegrand; fun_prop

lemma stronglyMeasurable_besselKernel (lam : ℝ) : StronglyMeasurable (besselKernel (E := E) lam) :=
  (measurable_besselIntegrand_uncurry lam).stronglyMeasurable.integral_prod_right

variable [FiniteDimensional ℝ E]

/-- Radial functions `(C |x|^a e^{-c|x|})^q` are integrable when `n - 1 + a q > -1`. -/
lemma integrable_radial_rpow [Nontrivial E] {C c a q : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hq : 0 < q) (h : -1 < dimR E - 1 + a * q) :
    Integrable (fun x : E => (C * ‖x‖ ^ a * exp (-(c * ‖x‖))) ^ q) := by
  rw [integrable_fun_norm_addHaar volume (f := fun r => (C * r ^ a * exp (-(c * r))) ^ q)]
  have h1 : 1 ≤ finrank ℝ E := Module.finrank_pos
  refine IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (b := c * q)
    (s := dimR E - 1 + a * q) h one_pos (by positivity)).const_mul (C ^ q))
    (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
  symm
  simp only [smul_eq_mul, rpow_one]
  rw [mul_rpow (by positivity) (by positivity), mul_rpow hC (by positivity),
    ← rpow_mul hr.le, ← Real.exp_mul, ← rpow_natCast, Nat.cast_sub h1,
    show dimR E - 1 + a * q = ((finrank ℝ E : ℝ) - ((1 : ℕ) : ℝ)) + a * q by simp [dimR],
    rpow_add hr]
  ring_nf

/-- A strongly measurable function bounded by `C |x|^a e^{-c|x|}` off `0` is in `L^q` when
`n - 1 + a q > -1`. -/
lemma memLp_of_le_radial {F : Type*} [NormedAddCommGroup F] [Nontrivial E] {f : E → F}
    (hf : StronglyMeasurable f) {C c a q : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hq : 0 < q)
    (h : -1 < dimR E - 1 + a * q) (hb : ∀ x, x ≠ 0 → ‖f x‖ ≤ C * ‖x‖ ^ a * exp (-(c * ‖x‖))) :
    MemLp f (ENNReal.ofReal q) := by
  rw [← integrable_norm_rpow_iff hf.aestronglyMeasurable (by simpa using hq)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le]
  refine (integrable_radial_rpow hC hc hq h).mono'
    ((hf.norm.measurable.pow_const q).aestronglyMeasurable) ?_
  have hnull : ∀ᵐ x : E ∂volume, x ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
  filter_upwards [hnull] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact rpow_le_rpow (norm_nonneg _) (hb x hx) hq.le

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma besselConst_nonneg (hn : 3 ≤ finrank ℝ E) : 0 ≤ besselConst E := by
  unfold besselConst
  have : 0 < dimR E / 2 - 1 := by
    have : (3 : ℝ) ≤ dimR E := by exact_mod_cast hn
    linarith
  have := Gamma_pos_of_pos this
  positivity

/-- **`G_λ ∈ L^q`** for `1 ≤ q < n/(n-2)`, `n ≥ 3`. -/
theorem memLp_besselKernel {lam : ℝ} (hlam : 0 < lam) (hn : 3 ≤ finrank ℝ E) {q : ℝ}
    (hq : 1 ≤ q) (hqn : (dimR E - 2) * q < dimR E) :
    MemLp (besselKernel (E := E) lam) (ENNReal.ofReal q) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hexp : -1 < dimR E - 1 + (2 - dimR E) * q := by
    have : (2 - dimR E) * q = -((dimR E - 2) * q) := by ring
    linarith
  have hc : 0 < √(lam / 2) := sqrt_pos.mpr (by positivity)
  refine memLp_of_le_radial (a := 2 - dimR E) (q := q) (stronglyMeasurable_besselKernel lam)
    (besselConst_nonneg hn) hc (by linarith) hexp fun x hx => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (besselKernel_nonneg lam x)]
  exact besselKernel_le hlam hn hx

omit [FiniteDimensional ℝ E] in
lemma measurable_besselGradIntegrand_uncurry (lam : ℝ) :
    Measurable (Function.uncurry fun (x : E) (t : ℝ) => besselIntegrand lam x t * t⁻¹) := by
  unfold besselIntegrand; fun_prop

lemma stronglyMeasurable_besselGrad (lam : ℝ) : StronglyMeasurable (besselGrad (E := E) lam) :=
  ((measurable_besselGradIntegrand_uncurry lam).stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Ioi (0 : ℝ)))).neg.smul stronglyMeasurable_id

/-- **`∇G_λ ∈ L^q`** for `1 ≤ q < n/(n-1)`, `n ≥ 3`. -/
theorem memLp_besselGrad {lam : ℝ} (hlam : 0 < lam) (hn : 3 ≤ finrank ℝ E) {q : ℝ}
    (hq : 1 ≤ q) (hqn : (dimR E - 1) * q < dimR E) :
    MemLp (besselGrad (E := E) lam) (ENNReal.ofReal q) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hexp : -1 < dimR E - 1 + (1 - dimR E) * q := by
    have : (1 - dimR E) * q = -((dimR E - 1) * q) := by ring
    linarith
  have hC : 0 ≤ besselGradConst E := by
    unfold besselGradConst
    have : 0 < dimR E / 2 := by
      have : (3 : ℝ) ≤ dimR E := by exact_mod_cast hn
      linarith
    have := Gamma_pos_of_pos this
    positivity
  have hc : 0 < √(lam / 2) := sqrt_pos.mpr (by positivity)
  exact memLp_of_le_radial (a := 1 - dimR E) (q := q) (stronglyMeasurable_besselGrad lam) hC hc
    (by linarith) hexp fun x hx => norm_besselGrad_le hlam (by omega) hx

/-! ### Integral and Fourier transform -/

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma besselIntegrand_eq (lam : ℝ) (x : E) (t : ℝ) :
    besselIntegrand lam x t = ((2 * π * t) ^ (-dimR E / 2) * exp (-(lam * t))) *
      exp (-(1 / (2 * t)) * ‖x‖ ^ 2) := by
  unfold besselIntegrand
  rw [show -(1 / (2 * t)) * ‖x‖ ^ 2 = -(‖x‖ ^ 2 / (2 * t)) by ring]
  ring

/-- Each time slice is a normalised Gaussian times `e^{-λ t}`. -/
lemma integral_besselIntegrand_slice (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x : E, besselIntegrand lam x t = exp (-(lam * t)) := by
  simp_rw [besselIntegrand_eq]
  rw [integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity : 0 < 1 / (2 * t)),
    show π / (1 / (2 * t)) = 2 * π * t by field_simp, neg_div, rpow_neg (by positivity)]
  have hp : 0 < (2 * π * t) ^ (dimR E / 2) := by positivity
  field_simp

lemma integrable_besselIntegrand_slice (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E => besselIntegrand lam x t) :=
  Integrable.of_integral_ne_zero (by
    rw [integral_besselIntegrand_slice lam ht]; exact (exp_pos _).ne')

/-- The integrand is integrable on `E × (0, ∞)`. -/
lemma integrable_besselIntegrand_prod {lam : ℝ} (hlam : 0 < lam) :
    Integrable (Function.uncurry (besselIntegrand (E := E) lam))
      ((volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [integrable_prod_iff' (measurable_besselIntegrand_uncurry lam).aestronglyMeasurable]
  refine ⟨(ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht =>
    integrable_besselIntegrand_slice lam ht), ?_⟩
  refine (exp_neg_integrableOn_Ioi 0 hlam).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  simp only [Function.uncurry_apply_pair, Real.norm_eq_abs]
  have : ∀ x : E, |besselIntegrand lam x t| = besselIntegrand lam x t :=
    fun x => abs_of_pos (besselIntegrand_pos lam x ht)
  simp_rw [this]
  rw [integral_besselIntegrand_slice lam ht, neg_mul]

/-- **`G_λ` is integrable.** -/
theorem integrable_besselKernel {lam : ℝ} (hlam : 0 < lam) :
    Integrable (besselKernel (E := E) lam) :=
  (integrable_besselIntegrand_prod hlam).integral_prod_left

/-- **`∫ G_λ = 1/λ`.** -/
theorem integral_besselKernel {lam : ℝ} (hlam : 0 < lam) :
    ∫ x : E, besselKernel lam x = 1 / lam := by
  unfold besselKernel
  rw [integral_integral_swap (integrable_besselIntegrand_prod hlam),
    setIntegral_congr_fun measurableSet_Ioi fun t ht => integral_besselIntegrand_slice lam ht]
  have h := integral_exp_mul_Ioi (a := -lam) (by linarith) 0
  simp only [mul_zero, exp_zero, neg_div_neg_eq, neg_mul] at h
  rw [h]

/-- The Fourier transform of one time slice. -/
lemma fourier_besselIntegrand_slice (lam : ℝ) {t : ℝ} (ht : 0 < t) (ξ : E) :
    ∫ v : E, Complex.exp (↑(-2 * π * inner ℝ v ξ) * Complex.I) * (besselIntegrand lam v t : ℂ) =
      Complex.exp (-(((lam + 2 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * t)) := by
  have hb : 0 < 1 / (2 * t) := by positivity
  have hg := fourier_gaussian_innerProductSpace (V := E) (b := ((1 / (2 * t) : ℝ) : ℂ))
    (by simpa using hb) ξ
  rw [Real.fourier_eq'] at hg
  simp_rw [smul_eq_mul] at hg
  have hK : ∀ v : E, Complex.exp (↑(-2 * π * inner ℝ v ξ) * Complex.I) *
      (besselIntegrand lam v t : ℂ) =
      (((2 * π * t) ^ (-dimR E / 2) * exp (-(lam * t)) : ℝ) : ℂ) *
        (Complex.exp (↑(-2 * π * inner ℝ v ξ) * Complex.I) *
          Complex.exp (-(((1 / (2 * t) : ℝ) : ℂ)) * (‖v‖ : ℂ) ^ 2)) := fun v => by
    rw [besselIntegrand_eq]
    push_cast [Complex.ofReal_exp]
    ring_nf
  simp_rw [hK]
  rw [integral_const_mul, hg]
  have hpb : (π : ℂ) / ((1 / (2 * t) : ℝ) : ℂ) = ((2 * π * t : ℝ) : ℂ) := by
    push_cast; field_simp
  have hcpow : ((π : ℂ) / ((1 / (2 * t) : ℝ) : ℂ)) ^ ((finrank ℝ E : ℂ) / 2) =
      (((2 * π * t) ^ (dimR E / 2) : ℝ) : ℂ) := by
    rw [hpb, Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  rw [hcpow]
  have hone : (((2 * π * t) ^ (-dimR E / 2) : ℝ) : ℂ) *
      (((2 * π * t) ^ (dimR E / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, neg_div, rpow_neg (by positivity),
      inv_mul_cancel₀ (by positivity : (0 : ℝ) < (2 * π * t) ^ (dimR E / 2)).ne',
      Complex.ofReal_one]
  calc (((2 * π * t) ^ (-dimR E / 2) * exp (-(lam * t)) : ℝ) : ℂ) *
        ((((2 * π * t) ^ (dimR E / 2) : ℝ) : ℂ) *
          Complex.exp (-(π : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / ((1 / (2 * t) : ℝ) : ℂ)))
      = ((((2 * π * t) ^ (-dimR E / 2) : ℝ) : ℂ) * (((2 * π * t) ^ (dimR E / 2) : ℝ) : ℂ)) *
          (Complex.exp (-((lam * t : ℝ) : ℂ)) *
            Complex.exp (-(π : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / ((1 / (2 * t) : ℝ) : ℂ))) := by
        push_cast [Complex.ofReal_exp]; ring
    _ = _ := by
        rw [hone, one_mul, ← Complex.exp_add]
        congr 1
        push_cast; field_simp; ring

/-- **The Fourier transform of the Bessel kernel**: `𝓕 G_λ (ξ) = 1/(2π²|ξ|² + λ)`, with Mathlib's
convention `𝓕 f (ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`. -/
theorem fourier_besselKernel {lam : ℝ} (hlam : 0 < lam) (ξ : E) :
    (𝓕 (fun x : E => (besselKernel lam x : ℂ)) : E → ℂ) ξ =
      1 / (2 * π ^ 2 * ‖ξ‖ ^ 2 + lam) := by
  rw [Real.fourier_eq']
  simp_rw [smul_eq_mul]
  have hG : ∀ v : E, (besselKernel lam v : ℂ) =
      ∫ t in Ioi (0 : ℝ), (besselIntegrand lam v t : ℂ) := fun v => integral_ofReal.symm
  simp_rw [hG, ← integral_const_mul]
  have hint : Integrable (Function.uncurry fun (v : E) (t : ℝ) =>
      Complex.exp (↑(-2 * π * inner ℝ v ξ) * Complex.I) * (besselIntegrand lam v t : ℂ))
      ((volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine (integrable_besselIntegrand_prod hlam).norm.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact ((by fun_prop : Measurable fun p : E × ℝ =>
        Complex.exp (↑(-2 * π * inner ℝ p.1 ξ) * Complex.I)).mul
        (Complex.measurable_ofReal.comp
          (measurable_besselIntegrand_uncurry lam))).aestronglyMeasurable
    · obtain ⟨v, t⟩ := p
      simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, le_refl]
  rw [integral_integral_swap hint,
    setIntegral_congr_fun measurableSet_Ioi fun t ht => fourier_besselIntegrand_slice lam ht ξ]
  have hre : (-(((lam + 2 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ))).re < 0 := by
    simp only [Complex.neg_re, Complex.ofReal_re]; nlinarith [sq_nonneg ‖ξ‖, pi_pos]
  simp_rw [← neg_mul]
  rw [integral_exp_mul_complex_Ioi hre 0]
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  push_cast
  ring

/-! ### Exponentially decaying bounds in existential form (for the bootstrap) -/

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- With exponential decay, for `ρ ≤ |y|`:
`(2π t)^{-n/2} t^{-1} e^{-|y|²/(2t)} e^{-λ t} ≤ (2π)^{-n/2} e^{-cρ} t^{-n/2-1} e^{-(ρ²/4)/t}`. -/
lemma besselIntegrand_mul_inv_le_decay {lam : ℝ} (hlam : 0 < lam) {y : E} {t ρ : ℝ} (ht : 0 < t)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ‖y‖) :
    besselIntegrand lam y t * t⁻¹ ≤ (2 * π) ^ (-dimR E / 2) * exp (-(√(lam / 2) * ρ)) *
      (t ^ (-(dimR E / 2 + 1)) * exp (-((ρ ^ 2 / 4) / t))) := by
  have h := besselIntegrand_le hlam y ht
  have hc : 0 ≤ √(lam / 2) := sqrt_nonneg _
  have e1 : exp (-(√(lam / 2) * ‖y‖)) ≤ exp (-(√(lam / 2) * ρ)) := by
    rw [exp_le_exp, neg_le_neg_iff]; exact mul_le_mul_of_nonneg_left hρ hc
  have e2 : exp (-((‖y‖ ^ 2 / 4) / t)) ≤ exp (-((ρ ^ 2 / 4) / t)) := by
    rw [exp_le_exp, neg_le_neg_iff]; gcongr
  have h' : besselIntegrand lam y t ≤ (2 * π) ^ (-dimR E / 2) * exp (-(√(lam / 2) * ρ)) *
      (t ^ (-(dimR E / 2)) * exp (-((ρ ^ 2 / 4) / t))) := by
    refine h.trans ?_
    have hA : 0 ≤ (2 * π) ^ (-dimR E / 2) := by positivity
    have hT : 0 ≤ t ^ (-(dimR E / 2)) := by positivity
    gcongr
  refine (mul_le_mul_of_nonneg_right h' (inv_nonneg.mpr ht.le)).trans_eq ?_
  rw [← rpow_neg_mul_inv ht]; ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma besselGradConst_nonneg (hn : 1 ≤ finrank ℝ E) : 0 ≤ besselGradConst E := by
  unfold besselGradConst
  have : 0 < dimR E / 2 := by
    have : (1 : ℝ) ≤ dimR E := by exact_mod_cast hn
    linarith
  have := Gamma_pos_of_pos this
  positivity

variable (E) in
/-- The constant of the decaying difference bound: `(2π)^{-n/2} 16^{n/2} (Γ(n/2) + 36 Γ(n/2+1))`. -/
noncomputable def besselGradDiffConstExp : ℝ :=
  (2 * π) ^ (-dimR E / 2) * 16 ^ (dimR E / 2) *
    (Gamma (dimR E / 2) + 36 * Gamma (dimR E / 2 + 1))

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The decaying difference bound for the gradient kernel**: if `x ≠ 0` and `|x - x'| ≤ |x|/2`,
then `|∇G_λ(x) - ∇G_λ(x')| ≤ C |x - x'| |x|^{-n} e^{-(c/2)|x|}`, `c = √(λ/2)`. -/
theorem norm_besselGrad_sub_le_exp {lam : ℝ} (hlam : 0 < lam) (hn : 1 ≤ finrank ℝ E) {x x' : E}
    (hx : x ≠ 0) (hxx' : ‖x - x'‖ ≤ ‖x‖ / 2) :
    ‖besselGrad lam x - besselGrad lam x'‖ ≤ besselGradDiffConstExp E * ‖x - x'‖ *
      ‖x‖ ^ (-dimR E) * exp (-(√(lam / 2) / 2 * ‖x‖)) := by
  set r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  set d := dimR E
  have hd : (1 : ℝ) ≤ d := by simp only [d, dimR]; exact_mod_cast hn
  set a := (r / 2) ^ 2 / 4
  have ha : 0 < a := by positivity
  set E0 := exp (-(√(lam / 2) * (r / 2)))
  set S := Metric.closedBall x (r / 2)
  have hS : ∀ y ∈ S, r / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 3 * r / 2 := fun y hy => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    constructor
    · have := norm_sub_norm_le x y; rw [norm_sub_rev] at hy; linarith
    · have := norm_sub_le_norm_sub_add_norm_sub y x 0
      simp only [sub_zero] at this; linarith
  have hx'S : x' ∈ S := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hxx'
  have hxS : x ∈ S := Metric.mem_closedBall_self (by positivity)
  set Φ : ℝ → E → E := fun t y => (besselIntegrand lam y t * t⁻¹) • y
  set M : ℝ → ℝ := fun t => (2 * π) ^ (-d / 2) * E0 * (t ^ (-(d / 2 + 1)) * exp (-(a / t))) +
    (2 * π) ^ (-d / 2) * E0 * (9 * r ^ 2 / 4) * (t ^ (-(d / 2 + 1 + 1)) * exp (-(a / t)))
  have hstep : ∀ t, 0 < t → ‖Φ t x' - Φ t x‖ ≤ M t * ‖x' - x‖ := by
    intro t ht
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fun y => (besselIntegrand lam y t * t⁻¹) • ContinuousLinearMap.id ℝ E +
        (t⁻¹ • besselIntegrandDeriv lam y t).smulRight y)
      (fun y _ => (((hasFDerivAt_besselIntegrand lam y ht).mul_const t⁻¹).smul
        (hasFDerivAt_id y)).hasFDerivWithinAt) (fun y hy => ?_) (convex_closedBall x (r / 2))
      hxS hx'S
    obtain ⟨h1, h2⟩ := hS y hy
    have hs := besselIntegrand_mul_inv_le_decay hlam ht (by positivity) h1
    have hs0 : 0 ≤ besselIntegrand lam y t * t⁻¹ :=
      (mul_pos (besselIntegrand_pos lam y ht) (inv_pos.mpr ht)).le
    have hD : ‖t⁻¹ • besselIntegrandDeriv lam y t‖ =
        t⁻¹ * (besselIntegrand lam y t * t⁻¹) * ‖y‖ := by
      simp only [besselIntegrandDeriv, norm_smul, norm_neg, innerSL_apply_norm, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht), abs_of_nonneg hs0]; ring
    calc _ ≤ ‖(besselIntegrand lam y t * t⁻¹) • ContinuousLinearMap.id ℝ E‖ +
          ‖(t⁻¹ • besselIntegrandDeriv lam y t).smulRight y‖ := norm_add_le _ _
      _ ≤ (besselIntegrand lam y t * t⁻¹) * 1 +
            t⁻¹ * (besselIntegrand lam y t * t⁻¹) * ‖y‖ * ‖y‖ := by
          rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, hD, Real.norm_eq_abs,
            abs_of_nonneg hs0]
          gcongr
          exact ContinuousLinearMap.norm_id_le
      _ = (besselIntegrand lam y t * t⁻¹) * (1 + t⁻¹ * ‖y‖ ^ 2) := by ring
      _ ≤ ((2 * π) ^ (-d / 2) * E0 * (t ^ (-(d / 2 + 1)) * exp (-(a / t)))) *
            (1 + t⁻¹ * (9 * r ^ 2 / 4)) := by
          gcongr
          nlinarith [norm_nonneg y]
      _ = M t := by
          simp only [M]
          rw [← rpow_neg_mul_inv (a := d / 2 + 1) ht]; ring
  have hJ1 := integrableOn_rpow_neg_mul_exp_neg_div (one_lt_half_dim_add_one hn) ha
  have hJ2 := integrableOn_rpow_neg_mul_exp_neg_div (m := d / 2 + 1 + 1) (by linarith) ha
  have hM : IntegrableOn M (Ioi (0 : ℝ)) := (hJ1.const_mul _).add (hJ2.const_mul _)
  have hΦ : ∀ y, y ≠ 0 → IntegrableOn (fun t => Φ t y) (Ioi (0 : ℝ)) := fun y hy =>
    (integrableOn_besselIntegrand_mul_inv hlam.le hn hy).smul_const y
  have hgrad : ∀ y, besselGrad lam y = -∫ t in Ioi (0 : ℝ), Φ t y := fun y => by
    simp only [Φ, besselGrad, besselGradProfile]
    rw [integral_smul_const, neg_smul]
  have hx' : x' ≠ 0 := by
    intro h; have := (hS x' hx'S).1; rw [h, norm_zero] at this; linarith
  rw [hgrad, hgrad, neg_sub_neg, ← integral_sub (hΦ x' hx') (hΦ x hx)]
  refine (norm_integral_le_of_norm_le (hM.mul_const ‖x' - x‖)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hstep))).trans_eq ?_
  rw [integral_mul_const, integral_add (hJ1.const_mul _) (hJ2.const_mul _), integral_const_mul,
    integral_const_mul, integral_rpow_neg_mul_exp_neg_div (one_lt_half_dim_add_one hn) ha,
    integral_rpow_neg_mul_exp_neg_div (m := d / 2 + 1 + 1) (by linarith) ha, norm_sub_rev]
  have ha' : a = r ^ 2 / 16 := by simp only [a]; ring
  have e1 : a ^ (1 - (d / 2 + 1)) = 16 ^ (d / 2) * r ^ (-d) := by
    rw [ha', div_rpow (by positivity) (by norm_num), ← rpow_natCast, ← rpow_mul hr.le,
      div_eq_mul_inv, ← rpow_neg (by norm_num : (0 : ℝ) ≤ 16)]
    push_cast; ring_nf
  have e2 : (9 * r ^ 2 / 4) * a ^ (1 - (d / 2 + 1 + 1)) = 36 * (16 ^ (d / 2) * r ^ (-d)) := by
    rw [show 1 - (d / 2 + 1 + 1) = (1 - (d / 2 + 1)) + (-1 : ℝ) by ring, rpow_add ha, e1,
      rpow_neg_one, ha']
    field_simp; ring
  have eE : E0 = exp (-(√(lam / 2) / 2 * r)) := by simp only [E0]; ring_nf
  rw [show d / 2 + 1 - 1 = d / 2 by ring, show d / 2 + 1 + 1 - 1 = d / 2 + 1 by ring,
    besselGradDiffConstExp]
  change ((2 * π) ^ (-d / 2) * E0 * (a ^ (1 - (d / 2 + 1)) * Gamma (d / 2)) +
      (2 * π) ^ (-d / 2) * E0 * (9 * r ^ 2 / 4) *
        (a ^ (1 - (d / 2 + 1 + 1)) * Gamma (d / 2 + 1))) * ‖x - x'‖ =
      (2 * π) ^ (-d / 2) * 16 ^ (d / 2) * (Gamma (d / 2) + 36 * Gamma (d / 2 + 1)) *
        ‖x - x'‖ * r ^ (-d) * exp (-(√(lam / 2) / 2 * r))
  rw [show (2 * π) ^ (-d / 2) * E0 * (9 * r ^ 2 / 4) *
      (a ^ (1 - (d / 2 + 1 + 1)) * Gamma (d / 2 + 1)) = (2 * π) ^ (-d / 2) * E0 *
        ((9 * r ^ 2 / 4) * a ^ (1 - (d / 2 + 1 + 1))) * Gamma (d / 2 + 1) by ring, e1, e2, eE]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Decaying difference bound, existential form** (for the K4 Hölder lemma). -/
theorem exists_norm_besselGrad_sub_le {lam : ℝ} (hlam : 0 < lam) (hn : 3 ≤ finrank ℝ E) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ x x' : E, x ≠ 0 → ‖x - x'‖ ≤ ‖x‖ / 2 →
      ‖besselGrad lam x - besselGrad lam x'‖ ≤
        C * ‖x - x'‖ * ‖x‖ ^ (-dimR E) * exp (-(c * ‖x‖)) := by
  refine ⟨besselGradDiffConstExp E, √(lam / 2) / 2, ?_, by positivity,
    fun x x' hx h => norm_besselGrad_sub_le_exp hlam (by omega) hx h⟩
  unfold besselGradDiffConstExp
  have h0 : 0 < dimR E / 2 := by
    have : (3 : ℝ) ≤ dimR E := by exact_mod_cast hn
    linarith
  have := Gamma_pos_of_pos h0
  have := Gamma_pos_of_pos (by linarith : 0 < dimR E / 2 + 1)
  positivity

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- **Size bound for the gradient kernel, existential form** (for the K4 bootstrap). -/
theorem exists_norm_besselGrad_le {lam : ℝ} (hlam : 0 < lam) (hn : 3 ≤ finrank ℝ E) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ x : E, x ≠ 0 →
      ‖besselGrad lam x‖ ≤ C * ‖x‖ ^ (1 - dimR E) * exp (-(c * ‖x‖)) :=
  ⟨besselGradConst E, √(lam / 2), besselGradConst_nonneg (by omega), sqrt_pos.mpr (by positivity),
    fun _ hx => norm_besselGrad_le hlam (by omega) hx⟩

end ForMathlib

