/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusSobolev
import ForMathlib.Analysis.Fourier.TorusCoeff
import ForMathlib.Analysis.Fourier.TorusContinuous

/-!
# From Fourier coefficients to functions on the torus

The objects of `TorusSobolev.lean` are Fourier coefficient sequences. Here they are identified with
actual `L²` functions on the box `Λ = [0,1]^D` with periodic boundary conditions, through Mathlib's
Fourier theory on `UnitAddTorus` (`ForMathlib.TorusCoeff`). Mathlib's coefficient
`mFourierCoeff f n = ∫ exp(-2πi n·x) f(x) dx` is the paper's `f̂(k) = ∫_Λ f(x) e^{-ikx} dx` at
`k = 2πn`, and our momentum labels `Mom D = Fin D → ℤ` are Mathlib's indices for `d = Fin D`.

## Main definitions and results

* `fnToL2`: a one-body coefficient sequence in `L²` as a function on `(ℝ/ℤ)^D`.
* `mFourierCoeff_fnToL2`, `exists_fnToL2_eq`: the correspondence is a bijection.
* `normL2Sq_eq_integral`: `‖f‖²_{L²}` is `∫_Λ |f(x)|² dx`.
* `MemHs.memL2`: every Sobolev class sits inside `L²`.
* `summable_of_memHs_two`: `H² ⊂ ℓ¹` in momentum space for `D ≤ 3`.
* `pointValue_eq_contOfCoeff`: `pointValue f x = ∑_k f̂(k) e^{ikx}` is the value at `x` of the
  continuous representative of `fnToL2 f` when the coefficients are summable;
  `fnToL2_eq_toLp`: `fnToL2 f` is that continuous function as an `L²` element.
* `forall_le_pointValue_iff_ae`: `c ≤ f(x)` for all `x` iff `c ≤ f` almost everywhere.
* `isReal_iff_ae`: `IsReal f` iff `fnToL2 f` is real almost everywhere.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

namespace DFT.Continuum.Torus.TDDFT

open MeasureTheory UnitAddTorus ForMathlib

variable {D : ℕ}

/-- The one-body function on the torus `(ℝ/ℤ)^D` with Fourier coefficients `f`. -/
noncomputable def fnToL2 (f : Fn D) (hf : MemL2 f) : TorusL2 (Fin D) := ofCoeff f hf

/-- The Fourier coefficients of `fnToL2 f` are `f`. -/
theorem mFourierCoeff_fnToL2 (f : Fn D) (hf : MemL2 f) (m : Mom D) :
    mFourierCoeff (fnToL2 f hf) m = f m :=
  mFourierCoeff_ofCoeff f hf m

/-- Every `L²` function on the torus comes from a coefficient sequence in `L²`. -/
theorem exists_fnToL2_eq (g : TorusL2 (Fin D)) : ∃ (f : Fn D) (hf : MemL2 f), fnToL2 f hf = g :=
  ⟨mFourierCoeff g, summable_sq_mFourierCoeff g, ofCoeff_mFourierCoeff g⟩

/-- `‖f‖²_{L²} = ∑_k |f̂(k)|² = ∫_Λ |f(x)|² dx`. -/
theorem normL2Sq_eq_integral (f : Fn D) (hf : MemL2 f) :
    normL2Sq f = ∫ x, ‖fnToL2 f hf x‖ ^ 2 ∂torusMeasure (Fin D) :=
  (integral_norm_sq_ofCoeff f hf).symm

/-- Every Sobolev class `H^s` is contained in `L²`. -/
theorem MemHs.memL2 {s : ℕ} {f : Fn D} (hf : MemHs s f) : MemL2 f := by
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hf
  have hk : 0 ≤ kSq m := by unfold kSq; positivity
  have hw : 1 ≤ 1 + kSq m ^ s := by have := pow_nonneg hk s; linarith
  exact le_mul_of_one_le_left (by positivity) hw

/-! ## Point values -/

section PointValue

open Set

/-- `H⁴ ⊂ H²`. -/
theorem memHs_two_of_memHs_four {f : Fn D} (hf : MemHs 4 f) : MemHs 2 f := by
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (hf.mul_left 2)
  have hk := kSq_nonneg m
  have hw : 1 + kSq m ^ 2 ≤ 2 * (1 + kSq m ^ 4) := by
    nlinarith [sq_nonneg (kSq m ^ 2 - 1), sq_nonneg (kSq m)]
  calc (1 + kSq m ^ 2) * ‖f m‖ ^ 2 ≤ (2 * (1 + kSq m ^ 4)) * ‖f m‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hw (by positivity)
    _ = 2 * ((1 + kSq m ^ 4) * ‖f m‖ ^ 2) := by ring

/-- The pointwise Cauchy–Schwarz step `a ≤ (1+k)⁻² + (1+k²) a²` for `k, a ≥ 0`. -/
theorem norm_le_bracket_add_weighted {k a : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) :
    a ≤ (1 + k) ^ (-(2 : ℝ)) + (1 + k ^ 2) * a ^ 2 := by
  have hp : 0 < (1 + k) ^ 2 := by positivity
  have h1 : (1 + k) ^ 2 ≤ 2 * (1 + k ^ 2) := by nlinarith [sq_nonneg (k - 1)]
  have h2 : 1 + k ^ 2 ≤ (1 + k) ^ 2 := by nlinarith
  have h3 : 0 ≤ ((1 + k ^ 2) * a - 1) ^ 2 := sq_nonneg _
  have h4 := mul_le_mul_of_nonneg_left h1 ha
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1 + k ^ 2) * a ^ 2)
  have key : a * (1 + k) ^ 2 ≤ 1 + (1 + k ^ 2) * a ^ 2 * (1 + k) ^ 2 := by nlinarith
  have heq : (1 + k) ^ (-(2 : ℝ)) + (1 + k ^ 2) * a ^ 2 =
      (1 + (1 + k ^ 2) * a ^ 2 * (1 + k) ^ 2) / (1 + k) ^ 2 := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
    field_simp
  rw [heq, le_div_iff₀ hp]
  exact key

/-- For `D ≤ 3`, coefficients in `H²` are absolutely summable (`∑ (1+|k|⁴)⁻¹ < ∞`). -/
theorem summable_of_memHs_two (hD : D ≤ 3) {f : Fn D} (hf : MemHs 2 f) : Summable f := by
  have hb : Summable fun m : Mom D => (1 + kSq m) ^ (-(2 : ℝ)) :=
    summable_bracket_rpow_neg (by have : (D : ℝ) ≤ 3 := (by exact_mod_cast hD); linarith)
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
    (hb.add hf))
  exact norm_le_bracket_add_weighted (kSq_nonneg m) (norm_nonneg (f m))

/-- `pointValue f x` is the continuous function with coefficients `f`, at `x mod 1`. -/
theorem pointValue_eq_contOfCoeff (f : Fn D) (hf : Summable f) (x : Fin D → ℝ) :
    pointValue f x = contOfCoeff f hf (fun a => (x a : UnitAddCircle)) := by
  rw [contOfCoeff_apply]
  simp only [pointValue, mFourier_apply_coe]

/-- For summable coefficients, `fnToL2 f` is the continuous function `contOfCoeff f`. -/
theorem fnToL2_eq_toLp (f : Fn D) (hf : Summable f) (hf2 : MemL2 f) :
    fnToL2 f hf2 = ContinuousMap.toLp 2 (torusMeasure (Fin D)) ℂ (contOfCoeff f hf) := by
  exact (toLp_contOfCoeff f hf).symm

/-- The positivity hypothesis of Theorem 2.6 is an almost-everywhere lower bound on the function. -/
theorem forall_le_pointValue_iff_ae (f : Fn D) (hf : Summable f) (hf2 : MemL2 f) (c : ℝ) :
    (∀ x : Fin D → ℝ, c ≤ (pointValue f x).re) ↔
      ∀ᵐ y ∂torusMeasure (Fin D), c ≤ (fnToL2 f hf2 y).re := by
  rw [fnToL2_eq_toLp f hf hf2]
  have hae := ContinuousMap.coeFn_toLp (p := 2) (μ := torusMeasure (Fin D)) (𝕜 := ℂ)
    (contOfCoeff f hf)
  rw [Filter.eventually_congr (hae.mono fun y hy => by rw [hy]), ae_le_re_iff_forall]
  constructor
  · intro h t
    obtain ⟨x, rfl⟩ := exists_coe_eq t
    rw [← pointValue_eq_contOfCoeff f hf]
    exact h x
  · intro h x
    rw [pointValue_eq_contOfCoeff f hf]
    exact h _

/-- `IsReal f` (`f̂(-k) = conj f̂(k)`) iff the function `fnToL2 f` is real almost everywhere. -/
theorem isReal_iff_ae (f : Fn D) (hf2 : MemL2 f) :
    IsReal f ↔ ∀ᵐ y ∂torusMeasure (Fin D), (fnToL2 f hf2 y).im = 0 := by
  rw [← forall_mFourierCoeff_neg_iff_ae_im]
  simp only [mFourierCoeff_fnToL2, IsReal]

end PointValue

end DFT.Continuum.Torus.TDDFT
