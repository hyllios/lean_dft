/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Position.Momentum
import DFT.Continuum.Torus.TimeDependent.Density.Literal.RealExponents
import QM.ManyBody.Torus.Position.Product
import QM.ManyBody.Torus.Position.Marginal

/-!
# The position-space bounds of Lemmas 3.3 and 3.4

## Main results

* `position_marginal_Hs_bound` estimates the actual marginal with physical multiplier inputs.
* `position_product_Hs_bound` constructs the Hˢ representative of the L¹ product.
  Statements pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open MeasureTheory UnitAddTorus ForMathlib

variable {D N : ℕ} [NeZero N]
local notation3 "X" => TorusL2 (Fin N × Fin D)

omit [NeZero N] in
private theorem bracket_sq {s : ℝ} {f g : X}
    (hh : HasTotalMomMultiplier (fun q => (1 + kSq q) ^ (s / 2)) f g) (p) :
    ‖toWf g p‖ ^ 2 = totWeight s p * ‖toWf f p‖ ^ 2 := by
  rw [(hasTotalMomMultiplier_iff _ _ _).mp hh]
  simp only [rgMul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, totWeight]
  rw [← Real.rpow_mul_natCast (bracket_pos _).le]
  norm_num

/-- The physical bilinear marginal of Lemma 3.3 at all its real exponents. -/
theorem position_marginal_Hs_bound {s s₁ s₂ : ℝ} (hs : 0 ≤ s) (h₁ : s ≤ s₁)
    (h₂ : s ≤ s₂) (hSum : s + D / 2 < s₁ + s₂) :
    ∃ C ≥ (0 : ℝ), ∀ f g a b : X,
      HasTotalMomMultiplier (fun q => (1 + kSq q) ^ (s₁ / 2)) f a →
      HasTotalMomMultiplier (fun q => (1 + kSq q) ^ (s₂ / 2)) g b →
      MemHsR s (mFourierCoeff (rhoBilFn f g)) ∧
      √(normHsRSq s (mFourierCoeff (rhoBilFn f g))) ≤ C * ‖a‖ * ‖b‖ := by
  obtain ⟨C,hC,h⟩ := paper_lemma_3_3_real (N := N) hs h₁ h₂ hSum
  refine ⟨C,hC,fun f g a b ha hb => ?_⟩
  obtain ⟨_,hmem,hbnd⟩ := h (toWf f) (toWf g) (memL2N_toWf f) (memL2N_toWf g)
    ((memL2N_toWf a).congr (bracket_sq ha)) ((memL2N_toWf b).congr (bracket_sq hb))
  have he : mFourierCoeff (rhoBilFn f g) = rhoBil (toWf f) (toWf g) := by
    funext m
    simpa only [wfToL2_toWf] using mFourierCoeff_rhoBilFn _ _ (memL2N_toWf f) (memL2N_toWf g) m
  rw [he]
  refine ⟨hmem, ?_⟩
  rwa [← norm_sq_totalMomBracket _ _ _ ha, ← norm_sq_totalMomBracket _ _ _ hb,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hbnd

/-- The pointwise product in Lemma 3.4 has an Hˢ representative, with the exact regularity of
both inputs. All products and equalities of functions are taken on the full configuration torus. -/
theorem position_product_Hs_bound {s s₁ s₂ : ℝ} (hs : 0 ≤ s) (h₁ : s ≤ s₁)
    (h₂ : 0 ≤ s₂) (hSum : (D : ℝ) / 2 < s₁ + s₂) :
    ∃ C ≥ (0 : ℝ), ∀ (f : TorusL2 (Fin D)) (ψ A : X), MemHsR s₁ (mFourierCoeff f) →
      HasTotalMomMultiplier (fun q => (1 + kSq q) ^ (s₂ / 2)) ψ A → MemHsRN s (toWf A) →
      ∃ y : X, (⇑y =ᵐ[torusMeasure (Fin N × Fin D)] fun x => f (proj 0 x) * ψ x) ∧
        MemHsRN s (toWf y) ∧ √(normHsRSqN s (toWf y)) ≤
          C * √(normHsRSq s₁ (mFourierCoeff f)) * √(normHsRSqN s (toWf A)) := by
  obtain ⟨C,hC,h⟩ := paper_lemma_3_4_real (N := N) hs h₁ h₂ hSum
  refine ⟨C,hC,fun f ψ A hf hA hAs => ?_⟩
  have hw (p) : (1 + kSqN p ^ s) * ‖toWf A p‖ ^ 2 =
      (1 + kSqN p ^ s) * totWeight s₂ p * ‖toWf ψ p‖ ^ 2 := by rw [bracket_sq hA, mul_assoc]
  have hψ := memL2N_toWf ψ
  have hf' := summable_sq_mFourierCoeff f
  obtain ⟨_,hm,hb⟩ := h _ _ hf' hψ hf (hAs.congr hw)
  have hL : MemL2N (mulOne (mFourierCoeff f) (toWf ψ)) := Summable.of_nonneg_of_le
    (fun _ => sq_nonneg _) (fun p => le_mul_of_one_le_left (sq_nonneg _) (by
      have := Real.rpow_nonneg (kSqN_nonneg p) s
      linarith)) hm
  refine ⟨wfToL2 _ hL, ?_, by simpa only [toWf_wfToL2] using hm, ?_⟩
  · have hp := mulOne_ae_eq_product _ hf' _ hψ hL
    have hfe : fnToL2 (mFourierCoeff f) hf' = f := ofCoeff_mFourierCoeff f
    simpa only [hfe, wfToL2_toWf] using hp
  · simpa only [toWf_wfToL2, normHsRSqN, hw] using hb

end DFT.Continuum.Torus.TimeDependent.Density
