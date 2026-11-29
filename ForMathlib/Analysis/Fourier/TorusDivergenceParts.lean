/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusDeriv

/-!
# The torus divergence paired with an H¹ test

## Main results

* `weak_divergence_parts` integrates the weak divergence of an L² field by parts.
-/

namespace ForMathlib

open Complex MeasureTheory UnitAddTorus
open scoped ComplexConjugate

/-- Integration by parts on the natural H(div) domain paired with any H¹ test.
No componentwise H¹ regularity of the vector field is needed. -/
theorem weak_divergence_parts {d : Type*} [Fintype d] [DecidableEq d] (J G : d → TorusL2 d)
    (v F : TorusL2 d) (hG : ∀ a, HasWeakDeriv a F (G a))
    (hv : ∀ m, mFourierCoeff v m =
      ∑ a, (2 * Real.pi * I * (m a : ℂ)) * mFourierCoeff (J a) m) :
    (∫ x, conj (v x) * F x ∂torusMeasure d) =
      -∑ a, ∫ x, conj (J a x) * G a x ∂torusMeasure d := by
  classical
  have h := (hasSum_prod_mFourierCoeff v F)
  have hs := ((hasSum_sum fun a (_ : a ∈ Finset.univ) =>
    hasSum_prod_mFourierCoeff (J a) (G a))).neg
  apply h.unique (hs.congr_fun ?_)
  intro m
  change conj (mFourierCoeff v m) * mFourierCoeff F m = -∑ a,
    conj (mFourierCoeff (J a) m) * mFourierCoeff (G a) m
  rw [hv, map_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [(hasWeakDeriv_iff a F (G a)).1 (hG a) m]
  simp only [map_mul, map_ofNat, conj_ofReal, conj_I, map_intCast]
  ring

end ForMathlib
