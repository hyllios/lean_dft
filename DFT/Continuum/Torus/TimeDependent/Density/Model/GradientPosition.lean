/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Model.Gradient

/-!
# Physical squared gradient of the one-particle wavefunction

## Main results

* `modelGradSq_position` identifies the coefficients of the L¹ squared gradient
  for every H¹ wavefunction; `modelGradSq_position_ae` identifies its L²
  representative whenever the output is square integrable.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open MeasureTheory UnitAddTorus ForMathlib
variable {D : ℕ}

/-- One particle leaves no spectator integral in the ordinary physical density. -/
private theorem densityFn_one (g : TorusL2 (Fin 1 × Fin D)) (x : UnitAddTorus (Fin D)) :
    densityFn g x = ‖g (fun a => x a.2)‖ ^ 2 := by
  have hg (z : UnitAddTorus (RestIdx 1 D)) : glue x z = fun a => x a.2 := by
    funext a
    simp [glue, Subsingleton.elim a.1 (0 : Fin 1)]
  simp [densityFn, hg]

/-- Physical gradient coefficients of arbitrary one-particle H¹ states. The underlying
many-body coordinate is (unique particle, spatial coordinate). All weak gradient
representatives are allowed. -/
theorem modelGradSq_position {ψ : Wf 1 D} (hψ : MemHsN 1 ψ)
    (g : Fin D → TorusL2 (Fin 1 × Fin D))
    (hg : ∀ j, HasWeakDeriv (0, j) (wfToL2 ψ (memL2N_of_memHsN hψ)) (g j)) :
    let G := fun x : UnitAddTorus (Fin D) => (∑ j, (‖g j (fun a => x a.2)‖ ^ 2 : ℝ) : ℂ)
    Integrable G (torusMeasure (Fin D)) ∧ ∀ q, mFourierCoeff G q = modelGradSq ψ q := by
  let A := fun j (x : UnitAddTorus (Fin D)) => (densityFn (g j) x : ℂ)
  have hi j : Integrable (A j) (torusMeasure (Fin D)) := (integrable_densityFn (g j)).ofReal
  have hcoeff j (q : Mom D) : mFourierCoeff (A j) q = density (derivCoeff ψ j) q := by
    have he : g j = wfToL2 (derivCoeff ψ j) (memL2N_derivCoeff hψ j) := by
      apply eq_of_mFourierCoeff_eq
      intro n
      rw [(hasWeakDeriv_iff _ _ _).1 (hg j) n, mFourierCoeff_wfToL2_apply,
        mFourierCoeff_wfToL2_apply]
      rfl
    dsimp only [A]
    rw [he, mFourierCoeff_densityFn]
  have he x : (∑ j, (‖g j (fun a => x a.2)‖ ^ 2 : ℝ) : ℂ) = ∑ j, A j x := by
    simp [A, densityFn_one]
  dsimp only
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun j _ => hi j, fun q => ?_⟩
  simp only [modelGradSq, Finset.sum_apply, ← hcoeff, mFourierCoeff, Finset.smul_sum]
  exact integral_finsetSum _ fun j _ => integrable_cont_mul (mFourier (-q)) (hi j)

/-- Whenever the output coefficients are in ℓ², their physical L² representative is the
squared gradient almost everywhere. The H³ case follows from `modelGradSq_bound`. -/
theorem modelGradSq_position_ae {ψ : Wf 1 D} (hψ : MemHsN 1 ψ)
    (hG : MemL2 (modelGradSq ψ)) (g : Fin D → TorusL2 (Fin 1 × Fin D))
    (hg : ∀ j, HasWeakDeriv (0, j) (wfToL2 ψ (memL2N_of_memHsN hψ)) (g j)) :
    (fun x : UnitAddTorus (Fin D) => (∑ j, (‖g j (fun a => x a.2)‖ ^ 2 : ℝ) : ℂ))
      =ᵐ[torusMeasure (Fin D)] fnToL2 (modelGradSq ψ) hG := by
  obtain ⟨hi, hc⟩ := modelGradSq_position hψ g hg
  exact ae_eq_of_mFourierCoeff_eq hi (integrable_torusL2 _) fun q =>
    (hc q).trans (mFourierCoeff_fnToL2 _ _ _).symm

end DFT.Continuum.Torus.TimeDependent.Density
