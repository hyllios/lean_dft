/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Fourier.TorusSobolevWeakGen
import ForMathlib.Analysis.Fourier.TorusReflect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Kinetic control of translations on the unit torus

## Main results

* `coordinate_translation_bound` bounds a spatial increment by the corresponding
  weak partial derivative, with sharp constant one.
-/

noncomputable section

namespace ForMathlib

open MeasureTheory UnitAddTorus AddCircle
open scoped ComplexConjugate

variable {d : Type*} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
lemma integral_sq_norm_torusL2 (u : TorusL2 d) :
    (∫ y, ‖u y‖ ^ 2 ∂torusMeasure d) = ‖u‖ ^ 2 :=
  (hasSum_sq_mFourierCoeff u).tsum_eq.symm.trans (norm_sq_eq_tsum_mFourierCoeff u).symm

omit [DecidableEq d] in
private lemma translate_coeff (u : TorusL2 d) (a : UnitAddTorus d) (m : d → ℤ) :
    mFourierCoeff (fun x => u (x + a)) m = mFourier m a * mFourierCoeff u m := by
  change (∫ x, mFourier (-m) x * u (x + a) ∂torusMeasure d) =
    mFourier m a * ∫ x, mFourier (-m) x * u x ∂torusMeasure d
  rw [← integral_const_mul]
  rw [← integral_add_right_eq_self (μ := torusMeasure d)
    (fun x => mFourier m a * (mFourier (-m) x * u x)) a]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change mFourier (-m) x * u (x + a) = mFourier m a * (mFourier (-m) (x + a) * u (x + a))
    have he := mFourier_add_apply (-m) (-a) (x + a)
    rw [mFourier_neg_neg, show -a + (x + a) = x by abel] at he
    rw [← mul_assoc, ← he]

private lemma character_step (m : d → ℤ) (j : d) (h : ℝ) :
    ‖mFourier m (Pi.single j (h : UnitAddCircle)) - 1‖ ≤
      |h| * ‖2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ)‖ := by
  have he : mFourier m (Pi.single j (h : UnitAddCircle)) = fourier (m j) (h : UnitAddCircle) := by
    change (∏ i, fourier (m i) ((Pi.single j (h : UnitAddCircle) : UnitAddTorus d) i)) = _
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  rw [he, fourier_coe_apply, Complex.ofReal_one, div_one]
  let r := 2 * Real.pi * (m j : ℝ) * h
  have hr : 2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ) * h = Complex.I * (r : ℂ) := by
    dsimp [r]; push_cast; ring
  rw [hr]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := r)).trans (le_of_eq ?_)
  simp [r, norm_mul, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le,
    mul_comm, mul_left_comm]

/-- Sharp translation estimate for a particle coordinate and its weak derivative. -/
theorem coordinate_translation_bound (j : d) {u v : TorusL2 d} (hd : HasWeakDeriv j u v) (h : ℝ) :
    (∫ y, ‖u (y + Pi.single j (h : UnitAddCircle)) - u y‖ ^ 2 ∂torusMeasure d) ≤
      h ^ 2 * ‖v‖ ^ 2 := by
  let a : UnitAddTorus d := Pi.single j (h : UnitAddCircle)
  let mp := measurePreserving_add_right (torusMeasure d) a
  let w := Lp.compMeasurePreserving (fun x => x + a) mp u
  have hw : ⇑w =ᵐ[torusMeasure d] fun x => u (x + a) := Lp.coeFn_compMeasurePreserving u mp
  have hw' : ⇑(w - u) =ᵐ[torusMeasure d] fun x => u (x + a) - u x :=
    (Lp.coeFn_sub _ _).trans (hw.sub (Filter.EventuallyEq.rfl))
  rw [← show (∫ y, ‖(w - u) y‖ ^ 2 ∂torusMeasure d) = _ from
    integral_congr_ae (hw'.mono fun _ e => congrArg (fun z : ℂ => ‖z‖ ^ 2) e),
    integral_sq_norm_torusL2, norm_sq_eq_tsum_mFourierCoeff, norm_sq_eq_tsum_mFourierCoeff v,
    ← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (summable_sq_mFourierCoeff _)
    ((summable_sq_mFourierCoeff v).mul_left _)
  intro m
  have hc : mFourierCoeff (w - u) m = (mFourier m a - 1) * mFourierCoeff u m := by
    simp only [← torusBasis_repr, map_sub, lp.coeFn_sub, Pi.sub_apply]
    rw [torusBasis_repr, mFourierCoeff_congr_ae hw, translate_coeff, torusBasis_repr]
    ring
  rw [hc, (hasWeakDeriv_iff _ _ _).mp hd, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [mul_pow, sq_abs] using
    pow_le_pow_left₀ (norm_nonneg _) (character_step m j h) 2

end ForMathlib
