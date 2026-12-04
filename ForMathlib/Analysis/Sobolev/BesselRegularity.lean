/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.BesselKernel
import ForMathlib.Analysis.BesselBootstrap
import ForMathlib.Analysis.Sobolev.ContinuousWeakGrad

/-!
# Regularity from a Bessel-potential representation

The analytic core of K5 in the Kato regularity proposal (`git show
8f005a9:docs/proposals/kato-regularity-2026-11.md`), stated abstractly. Let `u`
and its weak gradient `v` be square integrable and represented as `u = f ⋆ G_λ`, `v = f ⋆ ∇G_λ`
with `|f| ≤ A (|u| + |v|)`. Then `f ⋆ G_λ` is a `C¹` representative of `u` whose gradient
`f ⋆ ∇G_λ` is Hölder continuous with every exponent `α < 1`.

## Main results

* `ForMathlib.bessel_regularity`.
-/

namespace ForMathlib

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma memLp_besselKernel_of_lt (hn : 3 ≤ Module.finrank ℝ E) {lam : ℝ} (hlam : 0 < lam)
    (q : ℝ) (hq : 1 ≤ q) (hqn : q < Module.finrank ℝ E / (Module.finrank ℝ E - 1)) :
    MemLp (besselKernel (E := E) lam) (ENNReal.ofReal q) := by
  have h3 : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  refine memLp_besselKernel hlam hn hq ?_
  rw [lt_div_iff₀ (by linarith)] at hqn
  simp only [dimR] at *
  nlinarith

lemma memLp_besselGrad_of_lt (hn : 3 ≤ Module.finrank ℝ E) {lam : ℝ} (hlam : 0 < lam)
    (q : ℝ) (hq : 1 ≤ q) (hqn : q < Module.finrank ℝ E / (Module.finrank ℝ E - 1)) :
    MemLp (besselGrad (E := E) lam) (ENNReal.ofReal q) := by
  have h3 : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  refine memLp_besselGrad hlam hn hq ?_
  rw [lt_div_iff₀ (by linarith)] at hqn
  simp only [dimR] at *
  nlinarith

/-- The weighted kernel `e^{c|z|} G_λ` is in `L^q` for `1 ≤ q < n/(n-1)` when `c < √(λ/2)`. -/
lemma memLp_exp_mul_besselKernel (hn : 3 ≤ Module.finrank ℝ E) {lam : ℝ} (hlam : 0 < lam)
    {c : ℝ} (hc : c < Real.sqrt (lam / 2)) (q : ℝ) (hq : 1 ≤ q)
    (hqn : q < Module.finrank ℝ E / (Module.finrank ℝ E - 1)) :
    MemLp (fun z : E => Real.exp (c * ‖z‖) * besselKernel lam z) (ENNReal.ofReal q) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have h3 : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hqn' : (dimR E - 2) * q < dimR E := by
    rw [lt_div_iff₀ (by linarith)] at hqn
    simp only [dimR] at *
    nlinarith
  have hexp : -1 < dimR E - 1 + (2 - dimR E) * q := by
    have : (2 - dimR E) * q = -((dimR E - 2) * q) := by ring
    linarith
  refine memLp_of_le_radial (f := fun z : E => Real.exp (c * ‖z‖) * besselKernel lam z)
    (a := 2 - dimR E) (q := q) (c := Real.sqrt (lam / 2) - c)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).stronglyMeasurable).mul
      (stronglyMeasurable_besselKernel lam))
    (besselConst_nonneg hn) (by linarith) (by linarith) hexp fun x hx => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (besselKernel_nonneg lam x)]
  calc Real.exp (c * ‖x‖) * besselKernel lam x ≤ Real.exp (c * ‖x‖) *
        (besselConst E * ‖x‖ ^ (2 - dimR E) * Real.exp (-(Real.sqrt (lam / 2) * ‖x‖))) :=
        mul_le_mul_of_nonneg_left (besselKernel_le hlam hn hx) (Real.exp_pos _).le
    _ = _ := by
        rw [mul_comm, mul_assoc, ← Real.exp_add]
        ring_nf

/-- The weighted gradient kernel `e^{c|z|} ∇G_λ` is in `L^q` for `1 ≤ q < n/(n-1)` when
`c < √(λ/2)`. -/
lemma memLp_exp_smul_besselGrad (hn : 3 ≤ Module.finrank ℝ E) {lam : ℝ} (hlam : 0 < lam)
    {c : ℝ} (hc : c < Real.sqrt (lam / 2)) (q : ℝ) (hq : 1 ≤ q)
    (hqn : q < Module.finrank ℝ E / (Module.finrank ℝ E - 1)) :
    MemLp (fun z : E => Real.exp (c * ‖z‖) • besselGrad lam z) (ENNReal.ofReal q) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have h3 : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hqn' : (dimR E - 1) * q < dimR E := by
    rw [lt_div_iff₀ (by linarith)] at hqn
    simp only [dimR] at *
    nlinarith
  have hexp : -1 < dimR E - 1 + (1 - dimR E) * q := by
    have : (1 - dimR E) * q = -((dimR E - 1) * q) := by ring
    linarith
  refine memLp_of_le_radial (f := fun z : E => Real.exp (c * ‖z‖) • besselGrad lam z)
    (a := 1 - dimR E) (q := q) (c := Real.sqrt (lam / 2) - c)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).stronglyMeasurable).smul
      (stronglyMeasurable_besselGrad lam))
    (besselGradConst_nonneg (le_trans (by norm_num) hn)) (by linarith) (by linarith) hexp
    fun x hx => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (c * ‖x‖) * ‖besselGrad lam x‖ ≤ Real.exp (c * ‖x‖) *
        (besselGradConst E * ‖x‖ ^ (1 - dimR E) * Real.exp (-(Real.sqrt (lam / 2) * ‖x‖))) :=
        mul_le_mul_of_nonneg_left (norm_besselGrad_le hlam (le_trans (by norm_num) hn) hx)
          (Real.exp_pos _).le
    _ = _ := by
        rw [mul_comm, mul_assoc, ← Real.exp_add]
        ring_nf

/-- **Regularity from a Bessel-potential representation** (K5, abstract form). -/
theorem bessel_regularity (hn : 3 ≤ Module.finrank ℝ E) {lam : ℝ} (hlam : 0 < lam)
    {u : E → ℝ} {v : E → E} {f : E → ℝ} {A : ℝ} (hu : MemLp u 2) (hv : MemLp v 2)
    (hf : AEStronglyMeasurable f) (hfb : ∀ᵐ x, ‖f x‖ ≤ A * (‖u x‖ + ‖v x‖))
    (huG : u =ᵐ[volume] f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] besselKernel lam)
    (hvK : v =ᵐ[volume] f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)] besselGrad lam)
    (hweak : ∀ ζ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ → ∀ w : E,
      ∫ x, u x * fderiv ℝ ζ x w = -∫ x, ζ x * inner ℝ (v x) w) :
    ContDiff ℝ 1 (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] besselKernel lam) ∧
      (∀ x, fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] besselKernel lam) x =
        innerSL ℝ ((f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)] besselGrad lam) x)) ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∃ C, ∀ x x',
        ‖(f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)] besselGrad lam) x -
          (f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)] besselGrad lam) x'‖ ≤
          C * ‖x - x'‖ ^ α := by
  set L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
  set ut := f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] besselKernel lam
  set vt := f ⋆[L] besselGrad lam
  have hn2 : 2 ≤ Module.finrank ℝ E := le_trans (by norm_num) hn
  obtain ⟨-, -, hfinf, hutc, hvtc, -, -⟩ := bootstrap_convolution hn2
    (memLp_besselKernel_of_lt hn hlam) (memLp_besselGrad_of_lt hn hlam) hu hv hf hfb huG hvK
  -- the weak identity for the continuous representatives
  have hweak' : ∀ ζ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ → ∀ w : E,
      ∫ x, ut x * fderiv ℝ ζ x w = -∫ x, ζ x * (innerSL ℝ (vt x)) w := by
    intro ζ hζ hζc w
    have h1 : (fun x => ut x * fderiv ℝ ζ x w) =ᵐ[volume] fun x => u x * fderiv ℝ ζ x w :=
      huG.mono fun x hx => by simp only [hx]
    have h2 : (fun x => ζ x * (innerSL ℝ (vt x)) w) =ᵐ[volume] fun x => ζ x * inner ℝ (v x) w :=
      hvK.mono fun x hx => by simp only [innerSL_apply_apply, hx]
    rw [integral_congr_ae h1, integral_congr_ae h2]
    exact hweak ζ hζ hζc w
  have hD : Continuous fun x => innerSL ℝ (vt x) := (innerSL ℝ).continuous.comp hvtc
  obtain ⟨hC1, hfd⟩ := contDiff_one_of_weakDeriv hutc hD hweak'
  refine ⟨hC1, fun x => congrFun hfd x, fun α hα0 hα1 => ?_⟩
  have hS : eLpNormEssSup f volume ≠ ⊤ := by
    rw [← eLpNorm_exponent_top]; exact hfinf.eLpNorm_lt_top.ne
    exact hf
  obtain ⟨B, hB⟩ : ∃ B, ∀ᵐ t, ‖f t‖ ≤ B :=
    ⟨_, (ae_le_eLpNormEssSup (f := f) (μ := volume)).mono fun t ht => by
      rw [← toReal_eNorm]; exact ENNReal.toReal_mono hS ht⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨C1, c1, hC1', hc1, hsize⟩ := exists_norm_besselGrad_le (E := E) hlam hn
  obtain ⟨C2, c2, hC2', hc2, hdiff⟩ := exists_norm_besselGrad_sub_le (E := E) hlam hn
  have hKi : Integrable (besselGrad (E := E) lam) := by
    have := memLp_besselGrad_of_lt hn hlam 1 le_rfl (by
      have h3 : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
      rw [lt_div_iff₀ (by linarith)]; linarith)
    exact memLp_one_iff_integrable.mp (by simpa using this)
  refine holder_convolution (C := max C1 C2) (c := min c1 c2) (le_max_of_le_left hC1')
    (lt_min hc1 hc2) hKi (fun x hx => ?_) (fun x x' hx hxx => ?_) hf hB hα0 hα1
  · refine (hsize x hx).trans ?_
    gcongr
    · exact le_max_left _ _
    · exact min_le_left _ _
  · refine (hdiff x x' hx hxx).trans ?_
    gcongr
    · exact le_max_right _ _
    · exact min_le_right _ _

end ForMathlib
