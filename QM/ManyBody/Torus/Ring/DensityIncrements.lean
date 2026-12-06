/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Fourier.TorusCoordinateTranslation
import QM.ManyBody.Marginal

/-!
# Kinetic estimates for the total spin-summed marginal on the ring

## Main results

* `integral_totalDensity` integrates all coordinate marginals of a spinor.
* `sqrt_density_increments` bounds increments of their combined square root.
-/

noncomputable section

namespace QM.ManyBody.Torus.Ring

open MeasureTheory UnitAddTorus ForMathlib Filter

variable {n : ℕ} {S : Type*} [Fintype S]

private abbrev insertCoord (j : Fin (n + 1)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => UnitAddCircle) j).symm

lemma insert_preserving (j : Fin (n + 1)) :
    MeasurePreserving (insertCoord j) (AddCircle.haarAddCircle.prod (torusMeasure (Fin n)))
      (torusMeasure (Fin (n + 1))) :=
  Marginal.insert_preserving j

/-- Integral of a scalar configuration observable over the other particle coordinates. -/
def coordMarginal (j : Fin (n + 1)) (F : UnitAddTorus (Fin (n + 1)) → ℝ)
    (x : UnitAddCircle) : ℝ := ∫ z, F (insertCoord j (x, z)) ∂torusMeasure (Fin n)

lemma coordMarginal_congr (j : Fin (n + 1)) {F G : UnitAddTorus (Fin (n + 1)) → ℝ}
    (h : F =ᵐ[torusMeasure _] G) :
    coordMarginal j F =ᵐ[AddCircle.haarAddCircle] coordMarginal j G :=
  Marginal.coordMarginal_congr j h

lemma coord_int (j : Fin (n + 1)) {F : UnitAddTorus (Fin (n + 1)) → ℝ}
    (hF : Integrable F (torusMeasure _)) :
    Integrable (coordMarginal j F) AddCircle.haarAddCircle ∧
    (∫ x, coordMarginal j F x ∂AddCircle.haarAddCircle) = ∫ y, F y ∂torusMeasure _ :=
  Marginal.coord_int j hF

/-- Total density, summed over all particle coordinates and spin configurations. -/
def totalDensity (ψ : S → TorusL2 (Fin (n + 1))) (x : UnitAddCircle) : ℝ :=
  ∑ p : Fin (n + 1) × S, coordMarginal p.1 (fun y => ‖ψ p.2 y‖ ^ 2) x

lemma totalDensity_nonneg (ψ : S → TorusL2 (Fin (n + 1))) (x : UnitAddCircle) :
    0 ≤ totalDensity ψ x :=
  Marginal.totalDensity_nonneg ψ x

lemma integrable_totalDensity (ψ : S → TorusL2 (Fin (n + 1))) :
    Integrable (totalDensity ψ) AddCircle.haarAddCircle :=
  Marginal.integrable_totalDensity ψ

/-- The integrated total density counts each spin component once per particle. -/
theorem integral_totalDensity (ψ : S → TorusL2 (Fin (n + 1))) :
    (∫ x, totalDensity ψ x ∂AddCircle.haarAddCircle) = (n + 1 : ℕ) * ∑ s, ‖ψ s‖ ^ 2 :=
  Marginal.integral_totalDensity ψ

lemma sqrt_totalDensity_mem (ψ : S → TorusL2 (Fin (n + 1))) :
    MemLp (fun x => √(totalDensity ψ x)) 2 AddCircle.haarAddCircle :=
  Marginal.sqrt_totalDensity_mem ψ

/-- The square-root marginal inherits the sum of the coordinate translation bounds. -/
theorem sqrt_density_increments (ψ : S → TorusL2 (Fin (n + 1)))
    (v : Fin (n + 1) → S → TorusL2 (Fin (n + 1)))
    (hv : ∀ j s, HasWeakDeriv j (ψ s) (v j s)) (h : ℝ) :
    (∫ x, (√(totalDensity ψ (x + (h : UnitAddCircle))) - √(totalDensity ψ x)) ^ 2
      ∂AddCircle.haarAddCircle) ≤ h ^ 2 * ∑ j, ∑ s, ‖v j s‖ ^ 2 := by
  have hm := Marginal.sqrt_density_increments (μ := AddCircle.haarAddCircle) ψ (h : UnitAddCircle)
  refine hm.trans ?_
  rw [← Fintype.sum_prod_type (fun p : Fin (n + 1) × S => ‖v p.1 p.2‖ ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => coordinate_translation_bound p.1 (hv p.1 p.2) h

end QM.ManyBody.Torus.Ring
