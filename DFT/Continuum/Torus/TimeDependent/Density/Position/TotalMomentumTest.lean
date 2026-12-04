/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Position.Momentum

/-!
# Simultaneous weak translations on their maximal domain

## Main results

* `totalMom_component_iff_weak` tests the sum of particle derivatives directly.
  Statement pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open ForMathlib MeasureTheory Complex UnitAddTorus

variable {N D : ℕ}

private theorem sum_boxCoeff (a : Fin D) {φ : ((Fin N × Fin D) → ℝ) → ℂ}
    (hφ : IsTorusTest φ) (n : Fin N × Fin D → ℤ) :
    boxCoeff (fun x => ∑ j : Fin N, pderiv (j, a) φ x) n =
      (I * (kComp (totalMom (Function.curry n)) a : ℂ)) * boxCoeff φ n := by
  change (∫ x in torusBox _, mFourier (-n) (torusProj x) * ∑ j, pderiv (j,a) φ x) = _
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · change ∑ j : Fin N, boxCoeff (pderiv (j,a) φ) n = _
    simp_rw [boxCoeff_pderiv hφ]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp [kComp, totalMom, Function.curry, Finset.sum_apply]
    exact Or.inl (by ring)
  · intro j _
    exact integrableOn_torusBox ((isTorusTest_mFourier (-n)).1.continuous.mul
      (hφ.pderiv (j,a)).1.continuous)

/-- The total momentum component on position L² is precisely the weak simultaneous
spatial derivative multiplied by −i, including states with no separate particle derivatives. -/
theorem totalMom_component_iff_weak (a : Fin D) (f h : TorusL2 (Fin N × Fin D)) :
    HasTotalMomMultiplier (fun q => kComp q a) f h ↔
      ∀ φ : ((Fin N × Fin D) → ℝ) → ℂ, IsTorusTest φ →
        (∫ x in torusBox _, h (torusProj x) * φ x) =
          I * ∫ x in torusBox _, f (torusProj x) * ∑ j : Fin N, pderiv (j,a) φ x := by
  rw [hasTotalMomMultiplier_iff]
  constructor
  · intro he φ hφ
    rw [integral_box_mul_eq_tsum h hφ.1.continuous,
      integral_box_mul_eq_tsum f (continuous_finsetSum _ fun j _ => (hφ.pderiv (j,a)).1.continuous),
      ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hh := congrFun he (Function.curry n)
    simp only [toWf, rgMul, Function.uncurry_curry] at hh
    rw [hh, sum_boxCoeff a hφ]
    simp [kComp, totalMom, Function.curry, Finset.sum_apply]
    ring_nf
    simp [I_sq]
  · intro hw
    funext p
    let n := Function.uncurry p
    have ht := hw _ (isTorusTest_mFourier (-n))
    simp_rw [pderiv_mFourier, ← Finset.sum_mul, mul_left_comm (f (torusProj _)) _ _] at ht
    rw [integral_const_mul, integral_box_mul_mFourier, integral_box_mul_mFourier] at ht
    change mFourierCoeff h n = _ * mFourierCoeff f n
    rw [ht]
    simp [kComp, totalMom, n, Function.uncurry, Finset.sum_apply, ← Finset.mul_sum]
    ring_nf
    simp [I_sq]

end DFT.Continuum.Torus.TimeDependent.Density
