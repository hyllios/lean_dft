/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.BesselKernel
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Weak solutions of `(-½Δ + λ) u = f` on `ℝⁿ` (K3.3, abstract part)

The operator `-½Δ + λ` acts on Schwartz functions as the Fourier multiplier
`2π² ‖ξ‖² + λ` (Mathlib's convention `𝓕 f(ξ) = ∫ e^{-2πi⟨x,ξ⟩} f(x) dx`). Its inverse is the
Fourier multiplier `1 / (2π² ‖ξ‖² + λ)`, which is convolution with the Bessel kernel `G_λ`.
An `L²` function `u` that solves `(-½Δ + λ) u = f` weakly, tested against Schwartz functions,
is therefore `G_λ ⋆ f` almost everywhere.

## Main results

* `besselOp`, `besselInv`: the multipliers `2π²‖ξ‖² + λ` and its inverse on Schwartz functions;
  `besselOp_besselInv`.
* `besselKernel_conv_eq_besselInv`: `G_λ ⋆ g = besselInv g` for Schwartz `g`.
* `integral_conj_mul_besselConv`: `∫ conj g · (G_λ ⋆ f) = ∫ conj (G_λ ⋆ g) · f` for Schwartz `g`
  and `f ∈ L²` (Fubini).
* `ae_eq_besselConv_of_weak`: **representation of weak solutions**: if `u, f ∈ L²` and
  `∫ conj ((-½Δ + λ) η) · u = ∫ conj η · f` for every Schwartz `η`, then `u = G_λ ⋆ f` a.e.
* `integral_besselKernel_mul_fderiv`: `G_λ` has weak gradient `besselGrad` (integration by parts
  for each slice of the heat-kernel integral, then Fubini).
* `integrable_prod_conv`, `locallyIntegrable_conv`, `ae_integrable_conv`: Fubini bounds for
  `k ⋆ f` with integrable `k` and `f ∈ L²`.
* `integral_fderiv_mul_besselConv`: the weak gradient of `G_λ ⋆ f` is `⟪∇G_λ, ·⟫ ⋆ f`.
* `ae_eq_conv_besselKernel_of_weak`, `ae_eq_conv_besselGrad_of_weak`: **real forms** in the
  convention of `bootstrap_convolution`: `u =ᵐ f ⋆[lsmul ℝ ℝ] G_λ` and, for a weak derivative `D`
  of `u` in the form of `contDiff_one_of_weakDeriv`, `(D ·)♯ =ᵐ f ⋆[lsmul ℝ ℝ] ∇G_λ`.
* `ae_eq_of_integral_smul_eq`: uniqueness of weak derivatives.
-/

namespace ForMathlib

open MeasureTheory SchwartzMap Real FourierTransform Convolution Complex Function ComplexConjugate
open scoped ContDiff ENNReal
open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The multiplier `2π² ‖ξ‖² + λ` -/

/-- The symbol `2π² ‖ξ‖² + λ` of `-½Δ + λ`. -/
noncomputable def besselSymbol (lam : ℝ) (ξ : E) : ℂ := ((2 * π ^ 2 * ‖ξ‖ ^ 2 + lam : ℝ) : ℂ)

/-- The inverse symbol `1 / (2π² ‖ξ‖² + λ)`. -/
noncomputable def besselSymbolInv (lam : ℝ) (ξ : E) : ℂ :=
  (((2 * π ^ 2 * ‖ξ‖ ^ 2 + lam)⁻¹ : ℝ) : ℂ)

lemma besselSymbol_hasTemperateGrowth (lam : ℝ) :
    (besselSymbol (E := E) lam).HasTemperateGrowth := by
  unfold besselSymbol; fun_prop

lemma besselSymbolInv_hasTemperateGrowth {lam : ℝ} (hlam : 0 < lam) :
    (besselSymbolInv (E := E) lam).HasTemperateGrowth := by
  set s : ℝ := π * Real.sqrt (2 / lam)
  have hs2 : s ^ 2 = 2 * π ^ 2 / lam := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have heq : besselSymbolInv (E := E) lam =
      fun ξ => ((lam⁻¹ * (1 + ‖s • ξ‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) := by
    funext ξ
    have hr : (2 * π ^ 2 * ‖ξ‖ ^ 2 + lam)⁻¹ = lam⁻¹ * (1 + ‖s • ξ‖ ^ 2) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hs2]
      field_simp
      ring
    simp only [besselSymbolInv, hr]
  rw [heq]
  have h1 : (fun ξ : E => (1 + ‖s • ξ‖ ^ 2) ^ (-1 : ℝ)).HasTemperateGrowth :=
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (-1)).comp
      ((ContinuousLinearMap.lsmul ℝ ℝ s : E →L[ℝ] E).hasTemperateGrowth)
  exact Complex.hasTemperateGrowth_ofReal.comp ((HasTemperateGrowth.const lam⁻¹).mul h1)

omit [InnerProductSpace ℝ E] in
lemma besselSymbol_mul_inv {lam : ℝ} (hlam : 0 < lam) (ξ : E) :
    besselSymbol lam ξ * besselSymbolInv lam ξ = 1 := by
  simp only [besselSymbol, besselSymbolInv]
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `-½Δ + λ` on Schwartz functions, as a Fourier multiplier. -/
noncomputable def besselOp (lam : ℝ) (η : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  𝓕⁻ (smulLeftCLM ℂ (besselSymbol lam) (𝓕 η))

/-- `(-½Δ + λ)⁻¹` on Schwartz functions, as a Fourier multiplier. -/
noncomputable def besselInv (lam : ℝ) (g : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  𝓕⁻ (smulLeftCLM ℂ (besselSymbolInv lam) (𝓕 g))

lemma fourier_besselInv (lam : ℝ) (g : 𝓢(E, ℂ)) :
    𝓕 (besselInv lam g) = smulLeftCLM ℂ (besselSymbolInv lam) (𝓕 g) := by
  rw [besselInv]; exact FourierInvPair.fourier_fourierInv_eq _

lemma besselOp_besselInv {lam : ℝ} (hlam : 0 < lam) (g : 𝓢(E, ℂ)) :
    besselOp lam (besselInv lam g) = g := by
  rw [besselOp, fourier_besselInv]
  have h0 : 𝓕⁻ (𝓕 g) = g := FourierPair.fourierInv_fourier_eq g
  conv_rhs => rw [← h0]
  congr 1
  ext ξ
  rw [smulLeftCLM_apply_apply (besselSymbol_hasTemperateGrowth lam),
    smulLeftCLM_apply_apply (besselSymbolInv_hasTemperateGrowth hlam), smul_eq_mul, smul_eq_mul,
    ← mul_assoc, besselSymbol_mul_inv hlam, one_mul]

/-! ### The Bessel kernel inverts `-½Δ + λ` -/

/-- The Bessel kernel as a complex function. -/
noncomputable def besselKernelC (lam : ℝ) (x : E) : ℂ := (besselKernel lam x : ℂ)

lemma integrable_besselKernelC {lam : ℝ} (hlam : 0 < lam) :
    Integrable (besselKernelC (E := E) lam) :=
  (integrable_besselKernel hlam).ofReal

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma besselKernel_neg (lam : ℝ) (x : E) : besselKernel lam (-x) = besselKernel lam x := by
  simp [besselKernel, besselIntegrand, norm_neg]

/-- **`G_λ ⋆ g = (-½Δ + λ)⁻¹ g`** for Schwartz `g`. -/
theorem besselKernel_conv_eq_besselInv {lam : ℝ} (hlam : 0 < lam) (g : 𝓢(E, ℂ)) :
    (besselKernelC lam ⋆[ContinuousLinearMap.mul ℂ ℂ] (g : E → ℂ)) = besselInv lam g := by
  set c := besselKernelC (E := E) lam ⋆[ContinuousLinearMap.mul ℂ ℂ] (g : E → ℂ)
  have hG := integrable_besselKernelC (E := E) hlam
  have hc_int : Integrable c := hG.integrable_convolution _ g.integrable
  have hc_cont : Continuous c := by
    refine BddAbove.continuous_convolution_right_of_integrable _ ?_ hG g.continuous
    obtain ⟨C, hC⟩ := g.toBoundedContinuousFunction.isBounded_range.exists_norm_le
    exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC _ ⟨x, rfl⟩⟩
  have hFc : 𝓕 c = 𝓕 (besselInv lam g : E → ℂ) := by
    funext ξ
    rw [show (𝓕 c : E → ℂ) ξ = (𝓕 (besselKernelC lam : E → ℂ) : E → ℂ) ξ *
        (𝓕 (g : E → ℂ) : E → ℂ) ξ from Real.fourier_mul_convolution_eq hG g.integrable ξ]
    rw [← fourier_coe (besselInv lam g), fourier_besselInv,
      smulLeftCLM_apply_apply (besselSymbolInv_hasTemperateGrowth hlam), smul_eq_mul]
    congr 1
    rw [show besselKernelC (E := E) lam = fun x => (besselKernel lam x : ℂ) from rfl,
      fourier_besselKernel hlam, besselSymbolInv]
    push_cast
    rw [one_div]
  have h1 := hc_cont.fourierInv_fourier_eq hc_int
    (by rw [hFc, ← fourier_coe]; exact (𝓕 (besselInv lam g)).integrable)
  have h2 := (besselInv lam g).continuous.fourierInv_fourier_eq (besselInv lam g).integrable
    (by rw [← fourier_coe]; exact (𝓕 (besselInv lam g)).integrable)
  rw [← h1, hFc, h2]

/-! ### Fubini for `G_λ ⋆ f` with `f ∈ L²` -/

lemma integrable_besselKernel_sub {lam : ℝ} (hlam : 0 < lam) (y : E) :
    Integrable fun x => besselKernel lam (x - y) :=
  (integrable_besselKernel hlam).comp_sub_right y

/-- The smoothed weight `h(y) = ∫ ‖ψ x‖ G(x - y) dx` of a bounded integrable `ψ`: integrable and
bounded, hence in `L²`. -/
lemma memLp_two_besselWeight {lam : ℝ} (hlam : 0 < lam) {ψ : E → ℂ} (hψ : Integrable ψ)
    {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B) :
    MemLp (fun y => ∫ x, ‖ψ x‖ * besselKernel lam (x - y)) 2 := by
  have hprod : Integrable (fun p : E × E => ‖ψ p.2‖ * besselKernel lam (p.1 - p.2))
      (volume.prod volume) :=
    hψ.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (integrable_besselKernel hlam)
  have hint : Integrable (fun y => ∫ x, ‖ψ x‖ * besselKernel lam (x - y)) := by
    refine hprod.integral_prod_left.congr (Filter.Eventually.of_forall fun y => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [← besselKernel_neg, neg_sub]
  have hbd : ∀ y, ‖∫ x, ‖ψ x‖ * besselKernel lam (x - y)‖ ≤ B * ∫ x : E, besselKernel lam x := by
    intro y
    have h0 : ∀ x, 0 ≤ ‖ψ x‖ * besselKernel lam (x - y) := fun x =>
      mul_nonneg (norm_nonneg _) (besselKernel_nonneg _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg h0), ← integral_sub_right_eq_self
      (fun x : E => besselKernel lam x) y, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall h0)
      ((integrable_besselKernel_sub hlam y).const_mul B) (Filter.Eventually.of_forall fun x => ?_)
    exact mul_le_mul_of_nonneg_right (hB x) (besselKernel_nonneg _ _)
  refine (memLp_two_iff_integrable_sq hint.aestronglyMeasurable).mpr ?_
  refine (hint.norm.const_mul (B * ∫ x : E, besselKernel lam x)).mono'
    (hint.aestronglyMeasurable.pow 2) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_pow, sq, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hbd y) (norm_nonneg _)

/-- **Integrability on `E × E`** of `ψ(x) G(x - y) f(y)` for bounded integrable `ψ` and
`f ∈ L²`. -/
theorem integrable_prod_besselConv {lam : ℝ} (hlam : 0 < lam) {ψ : E → ℂ} (hψ : Integrable ψ)
    {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B) {f : E → ℂ} (hf : MemLp f 2) :
    Integrable (fun p : E × E => ψ p.1 * (besselKernelC lam (p.1 - p.2) * f p.2))
      (volume.prod volume) := by
  have hmeas : AEStronglyMeasurable
      (fun p : E × E => ψ p.1 * (besselKernelC lam (p.1 - p.2) * f p.2)) (volume.prod volume) := by
    refine hψ.aestronglyMeasurable.comp_fst.mul (AEStronglyMeasurable.mul ?_
      hf.aestronglyMeasurable.comp_snd)
    exact (Complex.continuous_ofReal.comp_stronglyMeasurable
      (stronglyMeasurable_besselKernel lam)).aestronglyMeasurable.comp_measurable measurable_sub
  refine (integrable_prod_iff' hmeas).mpr ⟨Filter.Eventually.of_forall fun y => ?_, ?_⟩
  · refine (((integrable_besselKernel_sub hlam y).const_mul (B * ‖f y‖)).mono'
      ?_ (Filter.Eventually.of_forall fun x => ?_))
    · refine hψ.aestronglyMeasurable.mul (AEStronglyMeasurable.mul ?_
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : E => f y) volume))
      exact (Complex.continuous_ofReal.comp_stronglyMeasurable
        (stronglyMeasurable_besselKernel lam)).aestronglyMeasurable.comp_measurable
          (measurable_id.sub_const y)
    simp only [besselKernelC, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (besselKernel_nonneg lam _)]
    calc ‖ψ x‖ * (besselKernel lam (x - y) * ‖f y‖)
        ≤ B * (besselKernel lam (x - y) * ‖f y‖) :=
          mul_le_mul_of_nonneg_right (hB x) (by positivity [besselKernel_nonneg lam (x - y)])
      _ = B * ‖f y‖ * besselKernel lam (x - y) := by ring
  · have hw := memLp_two_besselWeight hlam hψ hB
    have := (hf.norm.integrable_mul hw)
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.mul_apply, besselKernelC, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (besselKernel_nonneg lam _)]
    rw [← integral_const_mul]
    congr 1; funext x; ring

lemma besselConv_eq_integral (lam : ℝ) (f : E → ℂ) (x : E) :
    (besselKernelC lam ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x =
      ∫ y, besselKernelC lam (x - y) * f y := by
  rw [convolution_eq_swap]; rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma besselKernelC_sub_comm (lam : ℝ) (x y : E) :
    besselKernelC lam (x - y) = besselKernelC lam (y - x) := by
  simp only [besselKernelC]; rw [← neg_sub, besselKernel_neg]

/-- `x ↦ ψ x · (G_λ ⋆ f)(x)` is integrable for bounded integrable `ψ` and `f ∈ L²`. -/
lemma integrable_mul_besselConv {lam : ℝ} (hlam : 0 < lam) {ψ : E → ℂ} (hψ : Integrable ψ)
    {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B) {f : E → ℂ} (hf : MemLp f 2) :
    Integrable fun x => ψ x * (besselKernelC lam ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x := by
  refine (integrable_prod_besselConv hlam hψ hB hf).integral_prod_left.congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [besselConv_eq_integral, ← integral_const_mul]

/-- **Symmetry of `G_λ ⋆`**: `∫ conj g · (G_λ ⋆ f) = ∫ conj (G_λ ⋆ g) · f` for Schwartz `g` and
`f ∈ L²`. -/
theorem integral_conj_mul_besselConv {lam : ℝ} (hlam : 0 < lam) (g : 𝓢(E, ℂ)) {f : E → ℂ}
    (hf : MemLp f 2) :
    ∫ x, conj (g x) * (besselKernelC lam ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x =
      ∫ y, conj ((besselKernelC lam ⋆[ContinuousLinearMap.mul ℂ ℂ] (g : E → ℂ)) y) * f y := by
  obtain ⟨B, hB⟩ := g.toBoundedContinuousFunction.isBounded_range.exists_norm_le
  have hB' : ∀ x, ‖conj (g x)‖ ≤ B := fun x => by
    rw [RCLike.norm_conj]; exact hB _ ⟨x, rfl⟩
  have hI := integrable_prod_besselConv hlam
    (conjCLE.toContinuousLinearMap.integrable_comp g.integrable) hB' hf
  have hL : ∀ x, conj (g x) * (besselKernelC lam ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x =
      ∫ y, conj (g x) * (besselKernelC lam (x - y) * f y) := fun x => by
    rw [besselConv_eq_integral, integral_const_mul]
  have hR : ∀ y, conj ((besselKernelC lam ⋆[ContinuousLinearMap.mul ℂ ℂ] (g : E → ℂ)) y) * f y =
      ∫ x, conj (g x) * (besselKernelC lam (x - y) * f y) := fun y => by
    rw [besselConv_eq_integral, ← integral_conj, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [map_mul, besselKernelC, Complex.conj_ofReal]
    rw [show besselKernel lam (y - x) = besselKernel lam (x - y) by
      rw [← neg_sub, besselKernel_neg]]
    ring
  simp_rw [hL, hR]
  exact integral_integral_swap hI

/-- **Representation of weak solutions of `(-½Δ + λ) u = f`.** If `u, f ∈ L²` and
`∫ conj ((-½Δ + λ) η) · u = ∫ conj η · f` for every Schwartz `η`, then `u = G_λ ⋆ f` a.e. -/
theorem ae_eq_besselConv_of_weak {lam : ℝ} (hlam : 0 < lam) {u f : E → ℂ} (hu : MemLp u 2)
    (hf : MemLp f 2)
    (h : ∀ η : 𝓢(E, ℂ), ∫ x, conj (besselOp lam η x) * u x = ∫ x, conj (η x) * f x) :
    u =ᵐ[volume] (besselKernelC lam ⋆[ContinuousLinearMap.mul ℂ ℂ] f) := by
  set c := besselKernelC (E := E) lam ⋆[ContinuousLinearMap.mul ℂ ℂ] f
  have hc_loc : LocallyIntegrable c := by
    refine (locallyIntegrable_iff (μ := volume)).mpr fun K hK => ?_
    have hKm : MeasurableSet K := hK.isClosed.measurableSet
    have hind : Integrable (K.indicator fun _ => (1 : ℂ)) :=
      (integrable_indicator_iff hKm).mpr (integrableOn_const hK.measure_lt_top.ne)
    have hI := integrable_mul_besselConv hlam hind (B := 1) (fun x => by
      by_cases hx : x ∈ K <;> simp [hx]) hf
    refine (integrable_indicator_iff hKm).mp (hI.congr (Filter.Eventually.of_forall fun x => ?_))
    by_cases hx : x ∈ K <;> simp [hx, c]
  have hzero := ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hu.locallyIntegrable (by norm_num)).sub hc_loc) ?_
  · filter_upwards [hzero] with x hx
    simpa [sub_eq_zero] using hx
  intro χ hχ hχc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ χ) := hχc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ χ) := by fun_prop
  set g : 𝓢(E, ℂ) := hg₁.toSchwartzMap hg₂
  have hgx : ∀ x, g x = (χ x : ℂ) := fun x => rfl
  have hconj : ∀ x, conj (g x) = (χ x : ℂ) := fun x => by rw [hgx, Complex.conj_ofReal]
  have key : ∫ x, conj (g x) * u x = ∫ x, conj (g x) * c x := by
    have h1 := h (besselInv lam g)
    rw [besselOp_besselInv hlam] at h1
    rw [h1, ← besselKernel_conv_eq_besselInv hlam g, ← integral_conj_mul_besselConv hlam g hf]
  obtain ⟨B, hB⟩ := g.toBoundedContinuousFunction.isBounded_range.exists_norm_le
  have hB' : ∀ x, ‖conj (g x)‖ ≤ B := fun x => by
    rw [RCLike.norm_conj]; exact hB _ ⟨x, rfl⟩
  have hi1 : Integrable fun x => conj (g x) * u x :=
    ((g.memLp 2).star).integrable_mul hu
  have hi2 : Integrable fun x => conj (g x) * c x :=
    integrable_mul_besselConv hlam
      (conjCLE.toContinuousLinearMap.integrable_comp g.integrable) hB' hf
  have : ∫ x, χ x • (u - c) x = (∫ x, conj (g x) * u x) - ∫ x, conj (g x) * c x := by
    refine Eq.trans ?_ (integral_sub hi1 hi2)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, hconj, Complex.real_smul]
    ring
  rw [this]
  exact sub_eq_zero.mpr key

/-! ### The weak gradient of `G_λ` -/

lemma integrable_besselGrad {lam : ℝ} (hlam : 0 < lam) (hn : 3 ≤ finrank ℝ E) :
    Integrable (besselGrad (E := E) lam) := by
  have h := memLp_besselGrad (E := E) hlam hn (q := 1) le_rfl (by
    have : (3 : ℝ) ≤ dimR E := by exact_mod_cast hn
    linarith)
  rw [ENNReal.ofReal_one] at h
  exact memLp_one_iff_integrable.mp h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma fderiv_besselIntegrand_apply (lam : ℝ) (x w : E) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (fun y => besselIntegrand lam y t) x w =
      -(besselIntegrand lam x t * t⁻¹) * inner ℝ x w := by
  rw [(hasFDerivAt_besselIntegrand lam x ht).fderiv]
  simp [besselIntegrandDeriv]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous_besselIntegrand_left (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    Continuous fun y : E => besselIntegrand lam y t :=
  continuous_iff_continuousAt.mpr fun x =>
    (hasFDerivAt_besselIntegrand lam x ht).continuousAt

/-- **`G_λ` has weak gradient `besselGrad`**: `∫ G ∂_w ζ = -∫ ζ ⟪∇G, w⟫` for `C¹` compactly
supported `ζ`. -/
theorem integral_besselKernel_mul_fderiv {lam : ℝ} (hlam : 0 < lam) (hn : 3 ≤ finrank ℝ E)
    {ζ : E → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) (w : E) :
    ∫ x, besselKernel lam x * fderiv ℝ ζ x w = -∫ x, ζ x * inner ℝ (besselGrad lam x) w := by
  have hn1 : 1 ≤ finrank ℝ E := by omega
  set μt := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  have hDζc : Continuous fun x => fderiv ℝ ζ x w :=
    (hζ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDζs : HasCompactSupport fun x => fderiv ℝ ζ x w :=
    (hζc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] ℝ => L w) (by simp)
  obtain ⟨C1, hC1⟩ := hDζc.bounded_above_of_compact_support hDζs
  obtain ⟨C0, hC0⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  -- the left side as a double integral
  have hIL : Integrable (Function.uncurry fun x t => besselIntegrand lam x t * fderiv ℝ ζ x w)
      ((volume : Measure E).prod μt) := by
    refine ((integrable_besselIntegrand_prod hlam).norm.mul_const C1).mono' ?_
      (Filter.Eventually.of_forall fun p => ?_)
    · exact ((measurable_besselIntegrand_uncurry lam).aestronglyMeasurable).mul
        (hDζc.aestronglyMeasurable.comp_fst)
    · show ‖besselIntegrand lam p.1 p.2 * fderiv ℝ ζ p.1 w‖ ≤
        ‖Function.uncurry (besselIntegrand (E := E) lam) p‖ * C1
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC1 p.1) (norm_nonneg _)
  have hL : ∫ x, besselKernel lam x * fderiv ℝ ζ x w =
      ∫ t in Set.Ioi (0 : ℝ), ∫ x, besselIntegrand lam x t * fderiv ℝ ζ x w := by
    rw [← integral_integral_swap hIL]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show besselKernel lam x * _ = ∫ t, besselIntegrand lam x t * fderiv ℝ ζ x w ∂μt
    rw [integral_mul_const]; rfl
  -- the right side as a double integral
  set F : E → ℝ → ℝ := fun x t => -(besselIntegrand lam x t * t⁻¹) * inner ℝ x w * ζ x
  have hFmeas : AEStronglyMeasurable (Function.uncurry F) ((volume : Measure E).prod μt) := by
    refine (((((measurable_besselIntegrand_uncurry lam).mul
      (measurable_inv.comp measurable_snd)).neg).mul
      ((continuous_id.inner continuous_const).measurable.comp measurable_fst)).aestronglyMeasurable
      ).mul
      (hζ.continuous.aestronglyMeasurable.comp_fst)
  have hnormF : ∀ x, ∫ t, ‖F x t‖ ∂μt =
      besselGradProfile lam x * (|inner ℝ x w| * |ζ x|) := fun x => by
    rw [besselGradProfile, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    simp only [F, norm_mul, norm_neg, Real.norm_eq_abs,
      abs_of_pos (besselIntegrand_pos lam x ht), abs_of_pos (inv_pos.mpr ht)]
    ring
  have hIR : Integrable (Function.uncurry F) ((volume : Measure E).prod μt) := by
    refine (integrable_prod_iff hFmeas).mpr ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
    · by_cases hx : x = 0
      · simp [F, hx]
      · have h0 : Integrable (fun t => besselIntegrand lam x t * t⁻¹) μt :=
          integrableOn_besselIntegrand_mul_inv hlam.le hn1 hx
        exact ((h0.neg).mul_const (inner ℝ x w)).mul_const (ζ x)
    · refine (((integrable_besselGrad hlam hn).norm.mul_const (‖w‖ * C0))).mono'
        (hFmeas.norm.integral_prod_right') (Filter.Eventually.of_forall fun x => ?_)
      show ‖∫ t, ‖F x t‖ ∂μt‖ ≤ _
      rw [hnormF, Real.norm_eq_abs, abs_of_nonneg (by
        have := besselGradProfile_nonneg lam x; positivity)]
      have hg : ‖besselGrad lam x‖ = besselGradProfile lam x * ‖x‖ := by
        simp [besselGrad, norm_smul, abs_of_nonneg (besselGradProfile_nonneg lam x)]
      rw [hg]
      have h1 := abs_real_inner_le_norm x w
      have h2 : |ζ x| ≤ C0 := by have := hC0 x; rwa [Real.norm_eq_abs] at this
      have hp := besselGradProfile_nonneg lam x
      calc besselGradProfile lam x * (|inner ℝ x w| * |ζ x|)
          ≤ besselGradProfile lam x * ((‖x‖ * ‖w‖) * C0) := by gcongr
        _ = besselGradProfile lam x * ‖x‖ * (‖w‖ * C0) := by ring
  have hR : ∫ x, ζ x * inner ℝ (besselGrad lam x) w =
      ∫ t in Set.Ioi (0 : ℝ), ∫ x, F x t := by
    rw [← integral_integral_swap hIR]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [F, besselGrad, besselGradProfile, inner_smul_left, conj_trivial]
    rw [← integral_neg, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    ring
  -- integration by parts for each `t`
  have hIBP : ∀ t ∈ Set.Ioi (0 : ℝ), ∫ x, besselIntegrand lam x t * fderiv ℝ ζ x w =
      -∫ x, F x t := fun t (ht : 0 < t) => by
    have hcont := continuous_besselIntegrand_left (E := E) lam ht
    have hfd : Continuous fun x => fderiv ℝ (fun y => besselIntegrand lam y t) x w := by
      simp_rw [fderiv_besselIntegrand_apply lam _ w ht]
      exact ((hcont.mul continuous_const).neg).mul (continuous_id.inner continuous_const)
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun y => besselIntegrand lam y t) (g := ζ) (v := w)
      ((hfd.mul hζ.continuous).integrable_of_hasCompactSupport (hζc.mul_left))
      ((hcont.mul hDζc).integrable_of_hasCompactSupport (hDζs.mul_left))
      ((hcont.mul hζ.continuous).integrable_of_hasCompactSupport (hζc.mul_left))
      (fun x _ => (hasFDerivAt_besselIntegrand lam x ht).differentiableAt)
      (fun x _ => (hζ.differentiable (by norm_num)) x)
    rw [this]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [F, fderiv_besselIntegrand_apply lam x w ht]
  rw [hL, hR, ← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioi hIBP

/-! ### Fubini for a general kernel, and the weak gradient of `G_λ ⋆ f` -/

/-- **Integrability on `E × E`** of `ψ(x) k(x - y) f(y)` for an integrable kernel `k`, bounded
integrable `ψ` and `f ∈ L²`. -/
theorem integrable_prod_conv {k : E → ℂ} (hk : Integrable k) (hkm : StronglyMeasurable k)
    {ψ : E → ℂ} (hψ : Integrable ψ) {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B) {f : E → ℂ} (hf : MemLp f 2) :
    Integrable (fun p : E × E => ψ p.1 * (k (p.1 - p.2) * f p.2)) (volume.prod volume) := by
  have hkn : Integrable fun z => ‖k (-z)‖ := hk.comp_neg.norm
  have hmeas : AEStronglyMeasurable
      (fun p : E × E => ψ p.1 * (k (p.1 - p.2) * f p.2)) (volume.prod volume) :=
    hψ.aestronglyMeasurable.comp_fst.mul
      ((hkm.comp_measurable measurable_sub).aestronglyMeasurable.mul
      hf.aestronglyMeasurable.comp_snd)
  -- the weight `h y = ∫ ‖ψ x‖ ‖k (x - y)‖`
  have hprod : Integrable (fun p : E × E => ‖ψ p.2‖ * ‖k (-(p.1 - p.2))‖) (volume.prod volume) :=
    hψ.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hkn
  have hint : Integrable (fun y => ∫ x, ‖ψ x‖ * ‖k (x - y)‖) := by
    refine hprod.integral_prod_left.congr (Filter.Eventually.of_forall fun y => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [neg_sub]
  have hbd : ∀ y, ‖∫ x, ‖ψ x‖ * ‖k (x - y)‖‖ ≤ B * ∫ x, ‖k x‖ := by
    intro y
    have h0 : ∀ x, 0 ≤ ‖ψ x‖ * ‖k (x - y)‖ := fun x => by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg h0), ← integral_sub_right_eq_self
      (fun x : E => ‖k x‖) y, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall h0)
      ((hk.norm.comp_sub_right y).const_mul B) (Filter.Eventually.of_forall fun x => ?_)
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  have hw : MemLp (fun y => ∫ x, ‖ψ x‖ * ‖k (x - y)‖) 2 := by
    refine (memLp_two_iff_integrable_sq hint.aestronglyMeasurable).mpr ?_
    refine (hint.norm.const_mul (B * ∫ x, ‖k x‖)).mono'
      (hint.aestronglyMeasurable.pow 2) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_pow, sq, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbd y) (norm_nonneg _)
  refine (integrable_prod_iff' hmeas).mpr ⟨Filter.Eventually.of_forall fun y => ?_, ?_⟩
  · refine (((hk.norm.comp_sub_right y).const_mul (B * ‖f y‖)).mono'
      ?_ (Filter.Eventually.of_forall fun x => ?_))
    · exact hψ.aestronglyMeasurable.mul (AEStronglyMeasurable.mul
        ((hkm.comp_measurable (measurable_id.sub_const y)).aestronglyMeasurable)
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : E => f y) volume))
    · simp only [norm_mul]
      calc ‖ψ x‖ * (‖k (x - y)‖ * ‖f y‖) ≤ B * (‖k (x - y)‖ * ‖f y‖) :=
            mul_le_mul_of_nonneg_right (hB x) (by positivity)
        _ = B * ‖f y‖ * ‖k (x - y)‖ := by ring
  · refine (hf.norm.integrable_mul hw).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.mul_apply, norm_mul]
    rw [← integral_const_mul]
    congr 1; funext x; ring

/-- The gradient kernel in direction `w`, `x ↦ ⟪∇G_λ(x), w⟫`, as a complex function. -/
noncomputable def besselGradC (lam : ℝ) (w : E) (x : E) : ℂ := (inner ℝ (besselGrad lam x) w : ℂ)

lemma integrable_besselGradC {lam : ℝ} (hlam : 0 < lam) (hn : 3 ≤ finrank ℝ E) (w : E) :
    Integrable (besselGradC (E := E) lam w) := by
  refine (((integrable_besselGrad hlam hn).norm.mul_const ‖w‖)).mono'
    ((Complex.continuous_ofReal.comp_stronglyMeasurable
      ((stronglyMeasurable_besselGrad lam).inner stronglyMeasurable_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [besselGradC, Complex.norm_real, Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

lemma stronglyMeasurable_besselGradC (lam : ℝ) (w : E) :
    StronglyMeasurable (besselGradC (E := E) lam w) :=
  Complex.continuous_ofReal.comp_stronglyMeasurable
    ((stronglyMeasurable_besselGrad lam).inner stronglyMeasurable_const)

omit [FiniteDimensional ℝ E] in
lemma stronglyMeasurable_besselKernelC (lam : ℝ) :
    StronglyMeasurable (besselKernelC (E := E) lam) :=
  Complex.continuous_ofReal.comp_stronglyMeasurable (stronglyMeasurable_besselKernel lam)

/-- **The weak gradient of `G_λ ⋆ f`** is `∇G_λ ⋆ f`, for `f ∈ L²`: for `C¹` compactly supported
`ζ`, `∫ ∂_w ζ · (G_λ ⋆ f) = -∫ ζ · (⟪∇G_λ, w⟫ ⋆ f)`. -/
theorem integral_fderiv_mul_besselConv {lam : ℝ} (hlam : 0 < lam) (hn : 3 ≤ finrank ℝ E)
    {f : E → ℂ} (hf : MemLp f 2) {ζ : E → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (w : E) :
    ∫ x, (fderiv ℝ ζ x w : ℂ) * (besselKernelC lam ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x =
      -∫ x, (ζ x : ℂ) * (besselGradC lam w ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x := by
  have hDζc : Continuous fun x => fderiv ℝ ζ x w :=
    (hζ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDζs : HasCompactSupport fun x => fderiv ℝ ζ x w :=
    (hζc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] ℝ => L w) (by simp)
  obtain ⟨C1, hC1⟩ := hDζc.bounded_above_of_compact_support hDζs
  obtain ⟨C0, hC0⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  have hψ1 : Integrable fun x => (fderiv ℝ ζ x w : ℂ) :=
    (hDζc.integrable_of_hasCompactSupport hDζs).ofReal
  have hψ0 : Integrable fun x => (ζ x : ℂ) :=
    (hζ.continuous.integrable_of_hasCompactSupport hζc).ofReal
  have hI1 := integrable_prod_conv (integrable_besselKernelC hlam)
    (stronglyMeasurable_besselKernelC lam) hψ1 (B := C1)
    (fun x => by rw [Complex.norm_real]; exact hC1 x) hf
  have hI2 := integrable_prod_conv (integrable_besselGradC hlam hn w)
    (stronglyMeasurable_besselGradC lam w) hψ0 (B := C0)
    (fun x => by rw [Complex.norm_real]; exact hC0 x) hf
  have hconv : ∀ (k : E → ℂ) (ψ : E → ℂ) x, ψ x * (k ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x =
      ∫ y, ψ x * (k (x - y) * f y) := fun k ψ x => by
    rw [convolution_eq_swap, ← integral_const_mul]; rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall fun x => hconv (besselKernelC lam)
      (fun x => (fderiv ℝ ζ x w : ℂ)) x),
    integral_congr_ae (Filter.Eventually.of_forall fun x => hconv (besselGradC lam w)
      (fun x => (ζ x : ℂ)) x)]
  rw [integral_integral_swap hI1]
  conv_rhs => rw [integral_integral_swap hI2]
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  -- the weak gradient of `G` translated by `y`
  have hζy : ContDiff ℝ 1 fun z => ζ (z + y) := hζ.comp (contDiff_id.add contDiff_const)
  have hζyc : HasCompactSupport fun z => ζ (z + y) := hζc.comp_homeomorph (Homeomorph.addRight y)
  have hG := integral_besselKernel_mul_fderiv hlam hn hζy hζyc w
  have hfd : ∀ z, fderiv ℝ (fun z => ζ (z + y)) z w = fderiv ℝ ζ (z + y) w := fun z => by
    rw [fderiv_comp_add_right]
  simp_rw [hfd] at hG
  have h1 : ∫ x, (fderiv ℝ ζ x w : ℂ) * (besselKernelC lam (x - y) * f y) =
      ((∫ z, besselKernel lam z * fderiv ℝ ζ (z + y) w : ℝ) : ℂ) * f y := by
    rw [← integral_sub_right_eq_self (fun x => (fderiv ℝ ζ x w : ℂ) *
      (besselKernelC lam (x - y) * f y)) (-y), ← integral_complex_ofReal, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [sub_neg_eq_add, add_sub_cancel_right, besselKernelC]
    push_cast; ring
  have h2 : ∫ x, (ζ x : ℂ) * (besselGradC lam w (x - y) * f y) =
      ((∫ z, ζ (z + y) * inner ℝ (besselGrad lam z) w : ℝ) : ℂ) * f y := by
    rw [← integral_sub_right_eq_self (fun x => (ζ x : ℂ) *
      (besselGradC lam w (x - y) * f y)) (-y), ← integral_complex_ofReal, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [sub_neg_eq_add, add_sub_cancel_right, besselGradC]
    push_cast; ring
  show (∫ x, (fderiv ℝ ζ x w : ℂ) * (besselKernelC lam (x - y) * f y)) =
    -∫ x, (ζ x : ℂ) * (besselGradC lam w (x - y) * f y)
  rw [h1, h2, hG]
  push_cast; ring

/-! ### Local integrability and a.e. existence of the convolutions -/

lemma integrable_indicator_ball (r : ℝ) :
    Integrable ((Metric.ball (0 : E) r).indicator fun _ => (1 : ℂ)) :=
  (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)

lemma norm_indicator_one_le {α : Type*} (s : Set α) (x : α) :
    ‖s.indicator (fun _ => (1 : ℂ)) x‖ ≤ 1 := by
  by_cases hx : x ∈ s <;> simp [hx]

/-- `k ⋆ f` is locally integrable for integrable `k` and `f ∈ L²`. -/
lemma locallyIntegrable_conv {k : E → ℂ} (hk : Integrable k) (hkm : StronglyMeasurable k)
    {f : E → ℂ} (hf : MemLp f 2) :
    LocallyIntegrable (k ⋆[ContinuousLinearMap.mul ℂ ℂ] f) := by
  refine (locallyIntegrable_iff (μ := volume)).mpr fun K hK => ?_
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hind : Integrable (K.indicator fun _ => (1 : ℂ)) :=
    (integrable_indicator_iff hKm).mpr (integrableOn_const hK.measure_lt_top.ne)
  have hI := (integrable_prod_conv hk hkm hind (B := 1) (norm_indicator_one_le K) hf)
    |>.integral_prod_left
  refine (integrable_indicator_iff hKm).mp (hI.congr (Filter.Eventually.of_forall fun x => ?_))
  simp only
  rw [integral_const_mul]
  by_cases hx : x ∈ K <;> simp [hx, convolution_eq_swap]

/-- For a.e. `x`, `y ↦ k (x - y) f y` is integrable. -/
lemma ae_integrable_conv {k : E → ℂ} (hk : Integrable k) (hkm : StronglyMeasurable k)
    {f : E → ℂ} (hf : MemLp f 2) : ∀ᵐ x, Integrable fun y => k (x - y) * f y := by
  have : ∀ n : ℕ, ∀ᵐ x, x ∈ Metric.ball (0 : E) n → Integrable fun y => k (x - y) * f y := by
    intro n
    have hI := (integrable_prod_conv hk hkm (integrable_indicator_ball (n : ℝ)) (B := 1)
      (norm_indicator_one_le _) hf).prod_right_ae
    filter_upwards [hI] with x hx hxb
    simpa [hxb] using hx
  rw [← ae_all_iff] at this
  filter_upwards [this] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact hx n (by simpa using hn)

/-! ### Real-valued statements in the convention `f ⋆[lsmul ℝ ℝ] G` -/

lemma convC_ofReal_eq (k f : E → ℝ) (x : E) :
    ((fun t => (k t : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] fun t => (f t : ℂ)) x =
      ((f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] k) x : ℂ) := by
  rw [convolution_eq_swap, convolution_def, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp [mul_comm]

/-- **Representation, real form**: if `u, f ∈ L²` are real and
`∫ conj ((-½Δ + λ) η) · u = ∫ conj η · f` for every Schwartz `η`, then `u = f ⋆ G_λ` a.e. -/
theorem ae_eq_conv_besselKernel_of_weak {lam : ℝ} (hlam : 0 < lam) {u f : E → ℝ}
    (hu : MemLp u 2) (hf : MemLp f 2)
    (h : ∀ η : 𝓢(E, ℂ), ∫ x, conj (besselOp lam η x) * (u x : ℂ) = ∫ x, conj (η x) * (f x : ℂ)) :
    u =ᵐ[volume] (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] besselKernel lam) := by
  have hc := ae_eq_besselConv_of_weak hlam (u := fun x => (u x : ℂ)) (f := fun x => (f x : ℂ))
    hu.ofReal hf.ofReal h
  filter_upwards [hc] with x hx
  have := convC_ofReal_eq (besselKernel lam) f x
  rw [show besselKernelC (E := E) lam = fun t => (besselKernel lam t : ℂ) from rfl] at hx
  rw [this] at hx
  exact_mod_cast hx

/-- Uniqueness of weak derivatives (tested against smooth compactly supported functions). -/
lemma ae_eq_of_integral_smul_eq {a b : E → ℝ} (ha : LocallyIntegrable a)
    (hb : LocallyIntegrable b)
    (h : ∀ ζ : E → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → ∫ x, ζ x * a x = ∫ x, ζ x * b x) :
    a =ᵐ[volume] b := by
  have := ae_eq_zero_of_integral_contDiff_smul_eq_zero (ha.sub hb) fun ζ hζ hζc => by
    have hia : Integrable fun x => ζ x * a x := by
      simpa [smul_eq_mul] using ha.integrable_smul_left_of_hasCompactSupport hζ.continuous hζc
    have hib : Integrable fun x => ζ x * b x := by
      simpa [smul_eq_mul] using hb.integrable_smul_left_of_hasCompactSupport hζ.continuous hζc
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub hia hib, h ζ hζ hζc, sub_self]
  filter_upwards [this] with x hx
  simpa [sub_eq_zero] using hx

/-- **Gradient representation, real form.** Under the hypotheses of
`ae_eq_conv_besselKernel_of_weak`, if `D` is a weak derivative of `u`
(`∫ u ∂_w ζ = -∫ ζ D(·) w`, the form of `contDiff_one_of_weakDeriv`), then the gradient
`x ↦ (D x)♯` is `f ⋆ ∇G_λ` a.e. -/
theorem ae_eq_conv_besselGrad_of_weak {lam : ℝ} (hlam : 0 < lam) (hn : 3 ≤ finrank ℝ E)
    {u f : E → ℝ} (hu : MemLp u 2) (hf : MemLp f 2)
    (h : ∀ η : 𝓢(E, ℂ), ∫ x, conj (besselOp lam η x) * (u x : ℂ) = ∫ x, conj (η x) * (f x : ℂ))
    {D : E → (E →L[ℝ] ℝ)} (hD : ∀ w, LocallyIntegrable fun x => D x w)
    (hweak : ∀ ζ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ → ∀ w : E,
      ∫ x, u x * fderiv ℝ ζ x w = -∫ x, ζ x * D x w) :
    (fun x => (InnerProductSpace.toDual ℝ E).symm (D x)) =ᵐ[volume]
      (f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)] besselGrad lam) := by
  have hrep := ae_eq_conv_besselKernel_of_weak hlam hu hf h
  set cw : E → E → ℝ := fun w =>
    f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] fun z => inner ℝ (besselGrad lam z) w
  have hcwC : ∀ w x, (cw w x : ℂ) =
      (besselGradC lam w ⋆[ContinuousLinearMap.mul ℂ ℂ] fun t => (f t : ℂ)) x := fun w x =>
    (convC_ofReal_eq (fun z => inner ℝ (besselGrad lam z) w) f x).symm
  -- componentwise
  have hcomp : ∀ w, (fun x => D x w) =ᵐ[volume] cw w := by
    intro w
    have hloc : LocallyIntegrable (cw w) := by
      have hC := locallyIntegrable_conv (integrable_besselGradC hlam hn w)
        (stronglyMeasurable_besselGradC lam w) hf.ofReal
      have hm : AEStronglyMeasurable (cw w) volume := by
        have := Complex.continuous_re.comp_aestronglyMeasurable hC.aestronglyMeasurable
        refine this.congr (Filter.Eventually.of_forall fun x => ?_)
        exact (congrArg Complex.re (hcwC w x)).symm.trans (Complex.ofReal_re _)
      refine hC.mono hm (Filter.Eventually.of_forall fun x => le_of_eq ?_)
      rw [← Complex.norm_real]
      exact congrArg norm (hcwC w x)
    refine ae_eq_of_integral_smul_eq (hD w) hloc fun ζ hζ hζc => ?_
    have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by norm_cast)
    have h1 := hweak ζ hζ hζc w
    -- `∫ u ∂_w ζ` through the representation
    have h2 : ∫ x, u x * fderiv ℝ ζ x w =
        ∫ x, fderiv ℝ ζ x w * (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] besselKernel lam) x :=
      integral_congr_ae (hrep.mono fun x hx => by
        show u x * _ = _ * _
        rw [hx, mul_comm])
    have h3 := integral_fderiv_mul_besselConv hlam hn hf.ofReal hζ1 hζc w
    have h4 : ((∫ x, fderiv ℝ ζ x w * (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] besselKernel lam) x :
        ℝ) : ℂ) = -((∫ x, ζ x * cw w x : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal, ← integral_complex_ofReal]
      convert h3 using 2
      · funext x
        rw [Complex.ofReal_mul, ← convC_ofReal_eq]; rfl
      · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [Complex.ofReal_mul, hcwC]
        rfl
    have h5 := Complex.ofReal_injective (h4.trans (Complex.ofReal_neg _).symm)
    linarith [h1, h2, h5]
  -- vector form
  set b := stdOrthonormalBasis ℝ E
  have hall : ∀ᵐ x, ∀ i, D x (b i) = cw (b i) x := ae_all_iff.mpr fun i => hcomp (b i)
  have hint : ∀ᵐ x, Integrable fun t => f t • besselGrad lam (x - t) := by
    have hnorm := ae_integrable_conv (k := fun z => (‖besselGrad lam z‖ : ℂ))
      (integrable_besselGrad hlam hn).norm.ofReal
      (Complex.continuous_ofReal.comp_stronglyMeasurable (stronglyMeasurable_besselGrad lam).norm)
      hf.ofReal
    filter_upwards [hnorm] with x hx
    refine Integrable.mono' hx.norm ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact hf.aestronglyMeasurable.smul ((stronglyMeasurable_besselGrad lam).comp_measurable
        (measurable_const.sub measurable_id)).aestronglyMeasurable
    · simp [norm_smul, mul_comm]
  filter_upwards [hall, hint] with x hx hix
  refine InnerProductSpace.ext_inner_right_basis b.toBasis fun i => ?_
  rw [OrthonormalBasis.coe_toBasis, InnerProductSpace.toDual_symm_apply, hx i, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply]
  rw [real_inner_comm, ← integral_inner hix]
  simp only [cw, convolution_def, ContinuousLinearMap.lsmul_apply, inner_smul_right, smul_eq_mul,
    real_inner_comm]

end ForMathlib
