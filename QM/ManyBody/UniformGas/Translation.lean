/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Product

/-! # Transport by translations -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

variable {A B : Set X}

/-- A translated region in laboratory coordinates. -/
def translate (v : X) (A : Set X) := (fun x ↦ x - v) ⁻¹' A

lemma intensity_map {n : ℕ} (P : Measure (Config n)) {f : X → X} (hf : Measurable f) :
    intensity (P.map (fun a ↦ f ∘ a)) = (intensity P).map f := by
  have hm : Measurable (fun a : Config n ↦ f ∘ a) :=
    Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i)
  ext s hs
  rw [Measure.map_apply hf hs, intensity, intensity, Measure.sum_apply _ hs,
    Measure.sum_apply _ (hf hs)]
  refine tsum_congr fun i ↦ ?_
  rw [Measure.map_map (measurable_pi_apply i) hm, Measure.map_apply
    ((measurable_pi_apply i).comp hm) hs, Measure.map_apply (measurable_pi_apply i) (hf hs)]
  rfl

lemma cost_shift {n : ℕ} (v : X) (a : Config n) :
    cost ((fun x ↦ x + v) ∘ a) = cost a := by
  simp [cost, cross, coulomb]

variable (L : Law A) (v : X)

lemma shifted : (intensity L.P).map (fun x ↦ x + v) = volume.restrict (translate v A) := by
  have hm : MeasurableSet (translate v A) := L.region.preimage (by fun_prop)
  have he : (fun x ↦ x + v) ⁻¹' translate v A = A := by ext; simp [translate]
  rw [L.uniform]
  simpa only [he] using ((measurePreserving_add_right volume v).restrict_preimage hm).map_eq

private lemma translation_measurable (n : ℕ) :
    Measurable (fun a : Config n ↦ (fun x ↦ x + v) ∘ a) := by
  apply Measurable.of_eval
  intro i
  simp only [Function.comp_apply]
  fun_prop

/-- Translate all particles by the same vector. -/
def Law.shift (L : Law A) (v : X) : Law (translate v A) where
  n := L.n
  P := L.P.map (fun a ↦ (fun x ↦ x + v) ∘ a)
  prob := ⟨by
    rw [Measure.map_apply (translation_measurable v _) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  region := L.region.preimage (by fun_prop)
  uniform := by
    rw [intensity_map _ (measurable_id'.add_const v), shifted]
  distinct := by
    apply (ae_map_iff (translation_measurable v _).aemeasurable (distinct_measurable _)).mpr
    exact L.distinct.mono fun _ ha ↦ (add_left_injective v).comp ha
  finite := by
    apply (integrable_map_measure (cost_measurable _).aestronglyMeasurable
      (translation_measurable v _).aemeasurable).mpr
    convert L.finite using 1
    exact funext (cost_shift v)

theorem Law.energy_shift : (L.shift v).energy = L.energy := by
  have he : intensity (L.shift v).P = (intensity L.P).map (fun x ↦ x + v) :=
    (L.shift v).uniform.trans (shifted L v).symm
  have hd : direct (L.shift v).P (L.shift v).P = direct L.P L.P := by
    have hm : Measurable (fun x : X ↦ x + v) := by fun_prop
    unfold direct
    rw [he, Measure.map_prod_map _ _ hm hm, integral_map
      (hm.prodMap hm).aemeasurable (show Measurable (fun p : X × X ↦ coulomb p.1 p.2)
        from measurable_coulomb).aestronglyMeasurable]
    simp [coulomb]
  unfold Law.energy
  rw [hd]
  simp only [Law.shift]
  erw [integral_map (translation_measurable v L.n).aemeasurable
    (cost_measurable L.n).aestronglyMeasurable]
  simp only [cost_shift]

end QM.ManyBody.UniformGas
end
