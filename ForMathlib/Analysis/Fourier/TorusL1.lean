/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusMul
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Uniqueness of Fourier coefficients for integrable functions on the torus

Two integrable functions on the torus `(ℝ/ℤ)^d` with the same Fourier coefficients
`f̂(n) = ∫ e^{-2πi n·t} f(t) dt` agree almost everywhere. In particular, an integrable function
whose coefficients are square summable is (a.e.) the `L²` function `ofCoeff` with these
coefficients. This is the step that identifies functions on `Λ` known only to be in `L¹` (the
density marginal, the current, `V_ee(x_j - x_k) Ψ`) with the coefficient sequences used in the
momentum-space formalization of arXiv:2611.22942.

All statements here are *pending approval* (`docs/AGENTS.md` §4).

## Main results

* `ae_eq_of_mFourierCoeff_eq`: uniqueness in `L¹`.
* `ae_eq_ofCoeff_of_mFourierCoeff_eq`: an `L¹` function with `ℓ²` coefficients `c` is
  `ofCoeff c` a.e.
-/

namespace ForMathlib

open MeasureTheory UnitAddTorus Filter Topology
open scoped NNReal

variable {d : Type*} [Fintype d]

/-- Integration against an integrable function whose Fourier coefficients all vanish kills every
continuous function (trigonometric polynomials are dense in `C(UnitAddTorus d, ℂ)`). -/
theorem integral_cont_mul_eq_zero {h : UnitAddTorus d → ℂ} (hh : Integrable h (torusMeasure d))
    (hc : ∀ n, mFourierCoeff h n = 0) (g : C(UnitAddTorus d, ℂ)) :
    ∫ t, g t * h t ∂torusMeasure d = 0 := by
  set L := integralMulCLM h hh
  have hker : (Submodule.span ℂ (Set.range (mFourier (d := d)))).topologicalClosure ≤
      LinearMap.ker (L : C(UnitAddTorus d, ℂ) →ₗ[ℂ] ℂ) := by
    refine Submodule.topologicalClosure_minimal _ ?_ L.isClosed_ker
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, L,
      integralMulCLM_apply]
    have := hc (-n)
    rw [mFourierCoeff, neg_neg] at this
    exact this
  have hg : g ∈ LinearMap.ker (L : C(UnitAddTorus d, ℂ) →ₗ[ℂ] ℂ) :=
    hker (by rw [span_mFourier_closure_eq_top]; trivial)
  simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, L, integralMulCLM_apply] using hg

/-- An integrable function on the torus whose Fourier coefficients all vanish is zero a.e. -/
theorem ae_eq_zero_of_mFourierCoeff_eq_zero {h : UnitAddTorus d → ℂ}
    (hh : Integrable h (torusMeasure d)) (hc : ∀ n, mFourierCoeff h n = 0) :
    h =ᵐ[torusMeasure d] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero hh fun K hK => ?_
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := fun n => Nat.one_div_pos_of_nat
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let φ : ℕ → C(UnitAddTorus d, ℂ) := fun n =>
    ⟨fun t => (((thickenedIndicator (hδ n) K t : ℝ≥0) : ℝ) : ℂ),
      Complex.continuous_ofReal.comp
        (NNReal.continuous_coe.comp (thickenedIndicator (hδ n) K).continuous)⟩
  have hlim : Tendsto (fun n => ∫ t, φ n t * h t ∂torusMeasure d) atTop
      (𝓝 (∫ t, K.indicator h t ∂torusMeasure d)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => ‖h t‖)
      (fun n => (integrable_cont_mul (φ n) hh).aestronglyMeasurable) hh.norm
      (fun n => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      simp only [φ, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq]
      exact_mod_cast thickenedIndicator_le_one (hδ n) K t
    · have h1 := tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure hδ hδlim K) t
      rw [hK.isClosed.closure_eq] at h1
      have h2 := (((Complex.continuous_ofReal.comp NNReal.continuous_coe).tendsto _).comp
        h1).mul_const (h t)
      have e : K.indicator h t =
          (Complex.ofReal ∘ NNReal.toReal) (K.indicator (fun _ => (1 : ℝ≥0)) t) * h t := by
        by_cases ht : t ∈ K <;> simp [ht]
      rw [e]
      exact h2
  have h0 : ∀ n, ∫ t, φ n t * h t ∂torusMeasure d = 0 := fun n =>
    integral_cont_mul_eq_zero hh hc (φ n)
  rw [← integral_indicator hK.measurableSet]
  exact tendsto_nhds_unique hlim (by simp only [h0]; exact tendsto_const_nhds)

/-- Fourier coefficients of a difference of integrable functions. -/
theorem mFourierCoeff_sub {f g : UnitAddTorus d → ℂ} (hf : Integrable f (torusMeasure d))
    (hg : Integrable g (torusMeasure d)) (n : d → ℤ) :
    mFourierCoeff (f - g) n = mFourierCoeff f n - mFourierCoeff g n := by
  have hf' := integrable_cont_mul (mFourier (-n)) hf
  have hg' := integrable_cont_mul (mFourier (-n)) hg
  simp only [mFourierCoeff, Pi.sub_apply, smul_eq_mul, mul_sub]
  exact integral_sub hf' hg'

/-- **Uniqueness of Fourier coefficients in `L¹`**: integrable functions on the torus with the
same Fourier coefficients are equal almost everywhere. -/
theorem ae_eq_of_mFourierCoeff_eq {f g : UnitAddTorus d → ℂ} (hf : Integrable f (torusMeasure d))
    (hg : Integrable g (torusMeasure d)) (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) :
    f =ᵐ[torusMeasure d] g := by
  have h0 := ae_eq_zero_of_mFourierCoeff_eq_zero (hf.sub hg) fun n => by
    rw [mFourierCoeff_sub hf hg, h, sub_self]
  filter_upwards [h0] with t ht
  simpa [sub_eq_zero] using ht

/-- An integrable function whose Fourier coefficients `c` are square summable is, almost
everywhere, the `L²` function `ofCoeff c` with these coefficients. -/
theorem ae_eq_ofCoeff_of_mFourierCoeff_eq {f : UnitAddTorus d → ℂ}
    (hf : Integrable f (torusMeasure d)) (c : (d → ℤ) → ℂ) (hc : Summable fun n => ‖c n‖ ^ 2)
    (h : ∀ n, mFourierCoeff f n = c n) : f =ᵐ[torusMeasure d] ofCoeff c hc :=
  ae_eq_of_mFourierCoeff_eq hf (integrable_torusL2 _) fun n => by
    rw [h, mFourierCoeff_ofCoeff]

end ForMathlib
