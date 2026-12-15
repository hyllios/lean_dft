/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Localization.Joining

/-! # Exact cross interactions of independent, internally correlated cells -/

noncomputable section

open MeasureTheory Set Filter
open scoped Real ENNReal

namespace QM.ManyBody.Localization.Interface

variable {n m : ℕ}

/-- Expected counting measure of all the centres. -/
def intensity (P : Measure (Config n)) := Measure.sum fun i ↦ P.map fun a ↦ a i

instance (P : Measure (Config n)) [IsFiniteMeasure P] : IsFiniteMeasure (intensity P) := by
  rw [intensity, Measure.sum_fintype]
  infer_instance

variable (P : Measure (Config n)) (Q : Measure (Config m))
  [IsFiniteMeasure Q]

lemma intensity_mass [IsProbabilityMeasure P] : intensity P univ = n := by
  rw [intensity, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp [Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ]

/-- Product expectation of the sum of all interactions between the two cells. -/
theorem cross_integral {v : X → X → ℝ} (hv : Measurable (Function.uncurry v))
    (hi : Integrable (Function.uncurry v) ((intensity P).prod (intensity Q))) :
    Integrable (fun p ↦ cross v p.1 p.2) (P.prod Q) ∧
    (∫ p, cross v p.1 p.2 ∂P.prod Q) =
      ∫ p, v p.1 p.2 ∂(intensity P).prod (intensity Q) := by
  let L (ij : Fin n × Fin m) :=
    Prod.map (fun a : Config n ↦ a ij.1) (fun b : Config m ↦ b ij.2)
  have hm (ij) : Measurable (L ij) := by unfold L; fun_prop
  have he : (intensity P).prod (intensity Q) =
      ∑ ij, (P.prod Q).map (L ij) := by
    rw [intensity, intensity, Measure.prod_sum, Measure.sum_fintype]
    exact Finset.sum_congr rfl fun ij _ ↦ Measure.map_prod_map _ _
      (measurable_pi_apply _) (measurable_pi_apply _)
  rw [he, integrable_finsetSum_measure] at hi
  have hf (ij) (_ : ij ∈ Finset.univ) :
      Integrable (fun p ↦ Function.uncurry v (L ij p)) (P.prod Q) :=
    (integrable_map_measure hv.aestronglyMeasurable (hm ij).aemeasurable).mp (hi ij (by simp))
  have hs : (fun p : Config n × Config m ↦ cross v p.1 p.2) =
      fun p ↦ ∑ ij, Function.uncurry v (L ij p) := by
    funext p
    rw [Fintype.sum_prod_type]
    rfl
  change Integrable _ _ ∧ _ = ∫ p, Function.uncurry v p ∂_
  rw [hs]
  refine ⟨integrable_finsetSum _ hf, ?_⟩
  rw [he, integral_finsetSum _ hf, integral_finsetSum_measure hi]
  exact Finset.sum_congr rfl fun ij _ ↦
    (integral_map (hm ij).aemeasurable hv.aestronglyMeasurable).symm

end QM.ManyBody.Localization.Interface
end
