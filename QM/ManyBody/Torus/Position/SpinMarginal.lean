/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.SpinComponents
import QM.ManyBody.Torus.Position.Solution
import QM.ManyBody.Torus.Position.Density

/-!
# The physical spin-summed marginal

## Main results

* `spin_density_iff_ae` identifies the physical density for L² spin orbitals
  against any integrable target. Statement pending approval.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open MeasureTheory UnitAddTorus ForMathlib
variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

/-- The sum of the ordinary N-scaled position marginals of all spin components. -/
noncomputable def spinDensityFn (ψ : (Fin N → σ) → TorusL2 (Fin N × Fin D))
    (z : UnitAddTorus (Fin D)) : ℂ := ∑ i, (densityFn (ψ i) z : ℂ)

/-- The position density of every finite L² spinor is integrable. -/
theorem integrable_spinDensityFn (ψ : (Fin N → σ) → TorusL2 (Fin N × Fin D)) :
    Integrable (spinDensityFn ψ) (torusMeasure (Fin D)) :=
  integrable_finsetSum _ fun i _ => (integrable_densityFn (ψ i)).ofReal

/-- Fourier transformation of the physical spin-summed density needs only L² orbitals. -/
theorem mFourierCoeff_spinDensityFn (ψ : (Fin N → σ) → TorusL2 (Fin N × Fin D)) (m : Mom D) :
    mFourierCoeff (spinDensityFn ψ) m = spinSummedDensity (fun i => toWf (ψ i)) m := by
  classical
  have hi (i : Fin N → σ) := mFourierCoeff_densityFn (toWf (ψ i)) (memL2N_toWf _) m
  simp only [wfToL2_toWf] at hi
  simp only [spinSummedDensity, Finset.sum_apply, ← hi, mFourierCoeff, spinDensityFn, Finset.smul_sum]
  exact integral_finsetSum _ fun i _ => integrable_cont_mul (mFourier (-m)) (integrable_densityFn (ψ i)).ofReal

/-- Equality of all Fourier modes is exactly a.e. equality of the physical L¹ spin density. -/
theorem spin_density_iff_ae (ψ : (Fin N → σ) → TorusL2 (Fin N × Fin D))
    (r : UnitAddTorus (Fin D) → ℂ) (hr : Integrable r (torusMeasure (Fin D))) :
    spinSummedDensity (fun i => toWf (ψ i)) = mFourierCoeff r ↔
      spinDensityFn ψ =ᵐ[torusMeasure (Fin D)] r := by
  constructor
  · intro h
    exact ae_eq_of_mFourierCoeff_eq (integrable_spinDensityFn _) hr fun m =>
      (mFourierCoeff_spinDensityFn ψ m).trans (congrFun h m)
  · intro h
    funext m
    rw [← mFourierCoeff_spinDensityFn, mFourierCoeff_congr_ae h]

end QM.ManyBody.Torus
