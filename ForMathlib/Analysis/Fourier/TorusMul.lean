/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusContinuous

/-!
# Fourier coefficients of products on the torus

Multiplying by a character shifts the Fourier coefficients, and multiplying an `L²` function by a
continuous function with absolutely summable coefficients convolves the coefficients:
`(g f)^(n) = ∑_q ĝ(q) f̂(n - q)`.

## Main results

* `ForMathlib.mFourierCoeff_mFourier_mul`
* `ForMathlib.mFourierCoeff_contOfCoeff_mul`
-/

namespace ForMathlib

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate

variable {d : Type*} [Fintype d]

/-- Multiplying by `mFourier m` shifts the coefficients by `m`. -/
theorem mFourierCoeff_mFourier_mul (m : d → ℤ) (f : UnitAddTorus d → ℂ) (n : d → ℤ) :
    mFourierCoeff (fun t => mFourier m t * f t) n = mFourierCoeff f (n - m) := by
  unfold mFourierCoeff
  congr 1
  funext t
  have hnm : -(n - m) = -n + m := by abel
  rw [smul_eq_mul, smul_eq_mul, hnm, mFourier_add, mul_assoc]

/-- An `L²` function on the torus is integrable (the measure is a probability measure). -/
theorem integrable_torusL2 (f : TorusL2 d) : Integrable f (torusMeasure d) :=
  (Lp.memLp f).integrable one_le_two

/-- A continuous function times an integrable function is integrable on the torus. -/
theorem integrable_cont_mul (g : C(UnitAddTorus d, ℂ)) {h : UnitAddTorus d → ℂ}
    (hh : Integrable h (torusMeasure d)) :
    Integrable (fun t => g t * h t) (torusMeasure d) :=
  hh.bdd_mul g.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => g.norm_coe_le_norm t)

/-- Integration against an integrable function, as a continuous linear functional on
`C(UnitAddTorus d, ℂ)` with the sup norm. -/
noncomputable def integralMulCLM (h : UnitAddTorus d → ℂ) (hh : Integrable h (torusMeasure d)) :
    C(UnitAddTorus d, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ t, g t * h t ∂torusMeasure d
      map_add' := fun g g' => by
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add (integrable_cont_mul g hh) (integrable_cont_mul g' hh)
      map_smul' := fun a g => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact integral_const_mul a _ }
    (∫ t, ‖h t‖ ∂torusMeasure d) fun g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖∫ t, g t * h t ∂torusMeasure d‖
          ≤ ∫ t, ‖g‖ * ‖h t‖ ∂torusMeasure d := by
            refine norm_integral_le_of_norm_le (hh.norm.const_mul _)
              (Filter.Eventually.of_forall fun t => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm t) (norm_nonneg _)
        _ = (∫ t, ‖h t‖ ∂torusMeasure d) * ‖g‖ := by
            rw [integral_const_mul, mul_comm]

theorem integralMulCLM_apply (h : UnitAddTorus d → ℂ) (hh : Integrable h (torusMeasure d))
    (g : C(UnitAddTorus d, ℂ)) :
    integralMulCLM h hh g = ∫ t, g t * h t ∂torusMeasure d := rfl

/-- Multiplying an `L²` function by `contOfCoeff c` convolves the coefficients with `c`. -/
theorem mFourierCoeff_contOfCoeff_mul (c : (d → ℤ) → ℂ) (hc : Summable c) (f : TorusL2 d)
    (n : d → ℤ) :
    mFourierCoeff (fun t => contOfCoeff c hc t * f t) n = ∑' q, c q * mFourierCoeff f (n - q) := by
  have hh : Integrable (fun t => mFourier (-n) t * f t) (torusMeasure d) :=
    integrable_cont_mul _ (integrable_torusL2 f)
  have hs := (summable_smul_mFourier hc).hasSum.mapL (integralMulCLM _ hh)
  have hterm : ∀ q, integralMulCLM _ hh (c q • mFourier q) = c q * mFourierCoeff f (n - q) := by
    intro q
    rw [integralMulCLM_apply, ← mFourierCoeff_mFourier_mul, mFourierCoeff, ← integral_const_mul]
    congr 1
    funext t
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    ring
  have hlhs : integralMulCLM _ hh (∑' q, c q • mFourier q) =
      mFourierCoeff (fun t => contOfCoeff c hc t * f t) n := by
    rw [integralMulCLM_apply, mFourierCoeff]
    congr 1
    funext t
    simp only [contOfCoeff, smul_eq_mul]
    ring
  simp only [hterm, hlhs] at hs
  exact hs.tsum_eq.symm

/-- A character times an `L²` function is in `L²`. -/
theorem memLp_mFourier_mul (m : d → ℤ) (f : TorusL2 d) :
    MemLp (fun t => mFourier m t * f t) 2 (torusMeasure d) := by
  refine (Lp.memLp f).of_le_mul (c := 1)
    ((mFourier m).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun t => ?_)
  have h1 : ‖mFourier m t‖ ≤ 1 := by
    simpa only [mFourier_norm] using (mFourier m).norm_coe_le_norm t
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- **Parseval** with a shift: `∫ conj f · (mFourier m · g) = ∑ₙ conj (f̂ n) · ĝ(n - m)`. -/
theorem integral_conj_mul_mFourier_mul (f g : TorusL2 d) (m : d → ℤ) :
    ∫ t, conj (f t) * (mFourier m t * g t) ∂torusMeasure d =
      ∑' n, conj (mFourierCoeff f n) * mFourierCoeff g (n - m) := by
  have hG := memLp_mFourier_mul m g
  have h : HasSum (fun n => conj (mFourierCoeff f n) * mFourierCoeff (hG.toLp _) n)
      (∫ t, conj (f t) * hG.toLp _ t ∂torusMeasure d) := hasSum_prod_mFourierCoeff _ _
  have hcoeff : ∀ n, mFourierCoeff (hG.toLp _) n = mFourierCoeff g (n - m) := fun n => by
    rw [mFourierCoeff_congr_ae hG.coeFn_toLp, mFourierCoeff_mFourier_mul]
  have hint : ∫ t, conj (f t) * hG.toLp _ t ∂torusMeasure d =
      ∫ t, conj (f t) * (mFourier m t * g t) ∂torusMeasure d :=
    integral_congr_ae (hG.coeFn_toLp.mono fun t ht => by simp only [ht])
  simp only [hcoeff, hint] at h
  exact h.tsum_eq.symm

/-- The coefficients of `(∑ⱼ gⱼ) f` are the sums of the coefficients of `gⱼ f`, for continuous
`gⱼ` and `f ∈ L²`. -/
theorem mFourierCoeff_sum_mul {ι : Type*} (s : Finset ι) (g : ι → UnitAddTorus d → ℂ)
    (hg : ∀ j, Continuous (g j)) (f : TorusL2 d) (n : d → ℤ) :
    mFourierCoeff (fun t => (∑ j ∈ s, g j t) * f t) n =
      ∑ j ∈ s, mFourierCoeff (fun t => g j t * f t) n := by
  unfold mFourierCoeff
  simp only [Finset.sum_mul, Finset.smul_sum]
  refine integral_finsetSum s fun j _ => ?_
  have h := integrable_cont_mul (mFourier (-n))
    (integrable_cont_mul ⟨g j, hg j⟩ (integrable_torusL2 f))
  simp only [smul_eq_mul, ContinuousMap.coe_mk] at h ⊢
  exact h

end ForMathlib

namespace DFT.Continuum.Torus.TDDFT

open ForMathlib UnitAddTorus MeasureTheory

/-- Fourier coefficients of a sum of integrable functions. -/
theorem mFourierCoeff_add_of_integrable {d : Type*} [Fintype d] {f g : UnitAddTorus d → ℂ}
    (hf : Integrable f (torusMeasure d)) (hg : Integrable g (torusMeasure d)) (n : d → ℤ) :
    mFourierCoeff (fun y => f y + g y) n = mFourierCoeff f n + mFourierCoeff g n := by
  have hf' := integrable_cont_mul (mFourier (-n)) hf
  have hg' := integrable_cont_mul (mFourier (-n)) hg
  simp only [mFourierCoeff, smul_eq_mul, mul_add]
  exact integral_add hf' hg'

/-- Fourier coefficients of a constant multiple. -/
theorem mFourierCoeff_const_mul' {d : Type*} [Fintype d] (c : ℂ) (f : UnitAddTorus d → ℂ)
    (n : d → ℤ) : mFourierCoeff (fun y => c * f y) n = c * mFourierCoeff f n := by
  simp only [mFourierCoeff, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext y
  ring

end DFT.Continuum.Torus.TDDFT
