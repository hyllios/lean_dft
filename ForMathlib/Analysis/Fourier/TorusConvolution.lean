/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusPosition
import ForMathlib.Analysis.Fourier.TorusMul

/-!
# Convolution of Fourier coefficients on the torus and Young's inequality

The coefficients of a product of two functions on the torus are the convolution
`(f̂ ⋆ ĝ)(n) = ∑_q f̂(q) ĝ(n - q)` (`keConv`), and `‖f̂ ⋆ ĝ‖₂ ≤ ‖f̂‖₁ ‖ĝ‖₂` (`ke_young`, Young's
inequality, through Parseval for the product). Moved from
`DFT/Continuum/Torus/TDDFT/KrhoEstimate.lean` (decision D27: the plain convolution, not `K_ρ`);
the names keep the namespace `DFT.Continuum.Torus.TDDFT` until upstreamed.

All definitions and statements here are *pending approval* (repository rule `docs/AGENTS.md` §4).

## Main definitions and results

* `keConv`: the convolution of coefficient sequences.
* `ke_norm_contOfCoeff_le`: `|f(x)| ≤ ∑_k |f̂(k)|`.
* `ke_young`: `‖f̂ ⋆ ĝ‖₂ ≤ ‖f̂‖₁ ‖ĝ‖₂`.
-/

namespace DFT.Continuum.Torus.TDDFT

open MeasureTheory UnitAddTorus ForMathlib Set Complex
open scoped ComplexConjugate

variable {D : ℕ}

/-- The coefficients of a product: `(f̂ ⋆ ĝ)(n) = ∑_q f̂(q) ĝ(n - q)`. -/
noncomputable def keConv (f g : Fn D) : Fn D := fun n => ∑' q, f q * g (n - q)

/-- `|ρ(x)| ≤ ∑_k |ρ̂(k)|`. -/
theorem ke_norm_contOfCoeff_le {ρ : Fn D} (hρ : Summable ρ) (x : UnitAddTorus (Fin D)) :
    ‖contOfCoeff ρ hρ x‖ ≤ ∑' q, ‖ρ q‖ := by
  rw [contOfCoeff_apply]
  have hle : ∀ q, ‖ρ q * mFourier q x‖ ≤ ‖ρ q‖ := fun q => by
    rw [norm_mul]
    have : ‖mFourier q x‖ ≤ 1 := ((mFourier q).norm_coe_le_norm x).trans_eq mFourier_norm
    nlinarith [norm_nonneg (ρ q), norm_nonneg (mFourier q x)]
  have hs : Summable fun q => ‖ρ q * mFourier q x‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (summable_norm_iff.mpr hρ)
  exact (norm_tsum_le_tsum_norm hs).trans
    (Summable.tsum_le_tsum hle hs (summable_norm_iff.mpr hρ))

/-- A square-summable coefficient sequence is bounded: `|ĝ(m)| ≤ 1 + ∑ₙ |ĝ(n)|²`. -/
theorem norm_le_one_add_tsum {g : Fn D} (hg : MemL2 g) (m : Mom D) :
    ‖g m‖ ≤ 1 + ∑' n, ‖g n‖ ^ 2 := by
  have h1 : ‖g m‖ ^ 2 ≤ ∑' n, ‖g n‖ ^ 2 :=
    (show Summable fun n => ‖g n‖ ^ 2 from hg).le_tsum m (fun n _ => sq_nonneg _)
  nlinarith [sq_nonneg (‖g m‖ - 1), norm_nonneg (g m)]

/-- `∑_q ρ̂(q) ĝ(n - q)` converges absolutely for summable `ρ̂` and square-summable `ĝ`. -/
theorem summable_mul_sub {ρ g : Fn D} (hρ : Summable ρ) (hg : MemL2 g) (n : Mom D) :
    Summable fun q => ρ q * g (n - q) := by
  refine Summable.of_norm_bounded
    ((summable_norm_iff.mpr hρ).mul_right (1 + ∑' n, ‖g n‖ ^ 2)) (fun q => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_one_add_tsum hg _) (norm_nonneg _)

/-- **Young's inequality** `‖f̂ ⋆ ĝ‖₂ ≤ ‖f̂‖₁ ‖ĝ‖₂`, through Parseval for the product. -/
theorem ke_young {ρ : Fn D} (hρ : Summable ρ) {g : Fn D} (hg : MemL2 g) :
    MemL2 (keConv ρ g) ∧ normL2Sq (keConv ρ g) ≤ (∑' q, ‖ρ q‖) ^ 2 * normL2Sq g := by
  have hF : MemLp (fun t => contOfCoeff ρ hρ t * fnToL2 g hg t) 2 (torusMeasure (Fin D)) := by
    refine (Lp.memLp (fnToL2 g hg)).of_le_mul (c := ‖contOfCoeff ρ hρ‖)
      ((contOfCoeff ρ hρ).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((contOfCoeff ρ hρ).norm_coe_le_norm t) (norm_nonneg _)
  have hcoeff : ∀ n, mFourierCoeff (hF.toLp _) n = keConv ρ g n := fun n => by
    rw [mFourierCoeff_congr_ae hF.coeFn_toLp, mFourierCoeff_contOfCoeff_mul]
    simp only [mFourierCoeff_fnToL2, keConv]
  have hP : HasSum (fun n => ‖mFourierCoeff (hF.toLp _) n‖ ^ 2)
      (∫ t, ‖hF.toLp _ t‖ ^ 2 ∂torusMeasure (Fin D)) := hasSum_sq_mFourierCoeff (hF.toLp _)
  simp only [hcoeff] at hP
  refine ⟨hP.summable, ?_⟩
  rw [normL2Sq, hP.tsum_eq, normL2Sq_eq_integral g hg, ← integral_const_mul]
  have hi1 : Integrable (fun t => ‖hF.toLp _ t‖ ^ 2) (torusMeasure (Fin D)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hi2 : Integrable (fun t => ‖fnToL2 g hg t‖ ^ 2) (torusMeasure (Fin D)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  refine integral_mono_ae hi1 (hi2.const_mul _) (hF.coeFn_toLp.mono fun t ht => ?_)
  dsimp only
  rw [ht, norm_mul, mul_pow]
  have h1 := ke_norm_contOfCoeff_le hρ t
  gcongr

end DFT.Continuum.Torus.TDDFT
