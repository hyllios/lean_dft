/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusCoeff

/-!
# Continuous functions on the torus with summable Fourier coefficients

An absolutely summable coefficient sequence `c` defines the continuous function
`∑ₙ c n · exp(2πi n·x)` on the torus `(ℝ/ℤ)^d`. Its Fourier coefficients are `c`, it is the
continuous representative of `ofCoeff c`, and for continuous functions "almost everywhere" and
"everywhere" agree, because the normalized Haar measure charges every nonempty open set.

## Main definitions and results

* `ForMathlib.contOfCoeff`: the continuous function with summable coefficients `c`.
* `ForMathlib.contOfCoeff_apply`, `ForMathlib.mFourier_apply_coe`: point values as Fourier series,
  with `mFourier n (x mod 1) = exp(2πi n·x)` for `x ∈ ℝ^d`.
* `ForMathlib.mFourierCoeff_contOfCoeff`, `ForMathlib.toLp_contOfCoeff`.
* `ForMathlib.ae_le_re_iff_forall`: a lower bound on the real part holds a.e. iff everywhere.
* `ForMathlib.mFourierCoeff_conj`: the coefficients of `conj ∘ f` are `conj (f̂(-n))`.
-/

namespace ForMathlib

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate

variable {d : Type*} [Fintype d]

/-- The normalized Haar measure on the torus is a probability measure. -/
instance isProbabilityMeasure_torusMeasure : IsProbabilityMeasure (torusMeasure d) := by
  unfold torusMeasure; infer_instance

/-- The normalized Haar measure on the torus charges every nonempty open set. -/
instance isOpenPosMeasure_torusMeasure : (torusMeasure d).IsOpenPosMeasure := by
  unfold torusMeasure; infer_instance

omit [Fintype d] in
/-- Absolutely summable coefficients are square summable. -/
theorem summable_sq_of_summable {c : (d → ℤ) → ℂ} (hc : Summable c) :
    Summable fun n => ‖c n‖ ^ 2 := by
  have hn : Summable fun n => ‖c n‖ := summable_norm_iff.mpr hc
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (hn.mul_left (∑' m, ‖c m‖))
  have hle : ‖c n‖ ≤ ∑' m, ‖c m‖ := hn.le_tsum n (fun m _ => norm_nonneg _)
  rw [sq]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- For summable coefficients, the series `∑ₙ c n • mFourier n` converges in `C(𝕋ᵈ, ℂ)`. -/
theorem summable_smul_mFourier {c : (d → ℤ) → ℂ} (hc : Summable c) :
    Summable fun n => c n • (mFourier n : C(UnitAddTorus d, ℂ)) := by
  refine Summable.of_norm ?_
  simpa only [norm_smul, mFourier_norm, mul_one] using summable_norm_iff.mpr hc

/-- The continuous function `∑ₙ c n • mFourier n` on the torus, for summable coefficients.
`_hc` is not used in the body; it guarantees that the `tsum` in `C(UnitAddTorus d, ℂ)` converges
(`summable_smul_mFourier`), so that the `tsum` is the genuine sum rather than Mathlib's default
value `0` for non-summable families. -/
noncomputable def contOfCoeff (c : (d → ℤ) → ℂ) (_hc : Summable c) : C(UnitAddTorus d, ℂ) :=
  ∑' n, c n • mFourier n

/-- Point values of `contOfCoeff c` are the Fourier series of `c`. -/
theorem contOfCoeff_apply (c : (d → ℤ) → ℂ) (hc : Summable c) (x : UnitAddTorus d) :
    contOfCoeff c hc x = ∑' n, c n * mFourier n x := by
  change (∑' n, c n • mFourier n : C(UnitAddTorus d, ℂ)) x = _
  have h := ((summable_smul_mFourier hc).hasSum.mapL
    (ContinuousMap.evalCLM (R := ℂ) (M := ℂ) x)).tsum_eq
  simpa only [Function.comp_def, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
    smul_eq_mul] using h.symm

/-- At the image of `x ∈ ℝ^d`, `mFourier n` is `exp(2πi n·x)`. -/
theorem mFourier_apply_coe (n : d → ℤ) (x : d → ℝ) :
    mFourier n (fun i => (x i : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (x i : ℂ)) := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one, div_one,
    Finset.mul_sum, ← Complex.exp_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

omit [Fintype d] in
/-- Every point of the torus is the image of a point of `ℝ^d`. -/
theorem exists_coe_eq (t : UnitAddTorus d) : ∃ x : d → ℝ, (fun i => (x i : UnitAddCircle)) = t := by
  choose x hx using fun i => QuotientAddGroup.mk_surjective (t i)
  exact ⟨x, funext hx⟩

/-- The elements of `torusBasis` are the monomials `mFourier n`, as elements of `TorusL2 d`. -/
theorem torusBasis_apply (n : d → ℤ) :
    torusBasis n = ContinuousMap.toLp 2 (torusMeasure d) ℂ (mFourier n) :=
  congrFun (coe_mFourierBasis (d := d)) n

/-- `contOfCoeff c` is `ofCoeff c` in `L²` (stated before `mFourierCoeff_contOfCoeff`, which
uses it). -/
private theorem toLp_contOfCoeff_aux (c : (d → ℤ) → ℂ) (hc : Summable c) :
    ContinuousMap.toLp 2 (torusMeasure d) ℂ (contOfCoeff c hc) =
      ofCoeff c (summable_sq_of_summable hc) := by
  have h1 : HasSum (fun n => ContinuousMap.toLp 2 (torusMeasure d) ℂ (c n • mFourier n))
      (ContinuousMap.toLp 2 (torusMeasure d) ℂ (contOfCoeff c hc)) :=
    (summable_smul_mFourier hc).hasSum.mapL (ContinuousMap.toLp 2 (torusMeasure d) ℂ)
  have h2 : HasSum (fun n => c n • torusBasis n) (ofCoeff c (summable_sq_of_summable hc)) := by
    rw [ofCoeff_eq_torusBasis_repr_symm]
    exact torusBasis.hasSum_repr_symm ⟨c, memℓp_gen (by simpa using summable_sq_of_summable hc)⟩
  have h3 : (fun n => ContinuousMap.toLp 2 (torusMeasure d) ℂ (c n • mFourier n)) =
      fun n => c n • torusBasis n := by
    funext n
    rw [map_smul, torusBasis_apply]
  rw [h3] at h1
  exact h1.unique h2

/-- The Fourier coefficients of `contOfCoeff c` are `c`. -/
theorem mFourierCoeff_contOfCoeff (c : (d → ℤ) → ℂ) (hc : Summable c) (n : d → ℤ) :
    mFourierCoeff (contOfCoeff c hc) n = c n := by
  have h := mFourierCoeff_toLp (contOfCoeff c hc) n
  rw [← h]
  change mFourierCoeff (ContinuousMap.toLp 2 (torusMeasure d) ℂ (contOfCoeff c hc)) n = c n
  rw [toLp_contOfCoeff_aux, mFourierCoeff_ofCoeff]

/-- `contOfCoeff c` is the continuous representative of `ofCoeff c`. -/
theorem toLp_contOfCoeff (c : (d → ℤ) → ℂ) (hc : Summable c) :
    ContinuousMap.toLp 2 (torusMeasure d) ℂ (contOfCoeff c hc) =
      ofCoeff c (summable_sq_of_summable hc) :=
  toLp_contOfCoeff_aux c hc

/-- For a continuous function, a lower bound on the real part holds almost everywhere iff it holds
everywhere. -/
theorem ae_le_re_iff_forall (g : C(UnitAddTorus d, ℂ)) (a : ℝ) :
    (∀ᵐ t ∂torusMeasure d, a ≤ (g t).re) ↔ ∀ t, a ≤ (g t).re := by
  refine ⟨fun h => ?_, fun h => Filter.Eventually.of_forall h⟩
  have hU : IsOpen {t | (g t).re < a} :=
    isOpen_lt (Complex.continuous_re.comp g.continuous) continuous_const
  have h0 : torusMeasure d {t | (g t).re < a} = 0 := by
    rw [ae_iff] at h
    simpa only [not_le] using h
  have hE : {t | (g t).re < a} = ∅ := (hU.measure_eq_zero_iff (torusMeasure d)).mp h0
  intro t
  by_contra ht
  have : t ∈ {t | (g t).re < a} := not_le.mp ht
  rw [hE] at this
  exact this

/-- The Fourier coefficients of `conj ∘ f` are `conj (f̂(-n))`. -/
theorem mFourierCoeff_conj (f : UnitAddTorus d → ℂ) (n : d → ℤ) :
    mFourierCoeff (fun t => conj (f t)) n = conj (mFourierCoeff f (-n)) := by
  simp only [mFourierCoeff, neg_neg]
  rw [← integral_conj]
  congr 1
  funext t
  rw [mFourier_neg, smul_eq_mul, smul_eq_mul, map_mul]

/-- An `L²` function on the torus satisfies `f̂(-n) = conj (f̂ n)` for all `n` iff it is real
almost everywhere. -/
theorem forall_mFourierCoeff_neg_iff_ae_im (F : TorusL2 d) :
    (∀ n, mFourierCoeff F (-n) = conj (mFourierCoeff F n)) ↔
      ∀ᵐ t ∂torusMeasure d, (F t).im = 0 := by
  constructor
  · intro h
    have hmeas : AEStronglyMeasurable (fun t => conj (F t)) (torusMeasure d) :=
      Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F)
    have hG : MemLp (fun t => conj (F t)) 2 (torusMeasure d) :=
      (Lp.memLp F).congr_norm hmeas (Filter.Eventually.of_forall fun t => by simp)
    have hGF : hG.toLp _ = F := by
      refine eq_of_mFourierCoeff_eq fun n => ?_
      rw [mFourierCoeff_congr_ae hG.coeFn_toLp, mFourierCoeff_conj, h n,
        Complex.conj_conj]
    have hae : (fun t => conj (F t)) =ᵐ[torusMeasure d] F := by
      have h1 := hG.coeFn_toLp
      rw [hGF] at h1
      exact h1.symm
    exact hae.mono fun t ht => Complex.conj_eq_iff_im.mp ht
  · intro h n
    have hae : (fun t => conj (F t)) =ᵐ[torusMeasure d] F :=
      h.mono fun t ht => Complex.conj_eq_iff_im.mpr ht
    rw [← mFourierCoeff_congr_ae hae, mFourierCoeff_conj, neg_neg]

end ForMathlib
