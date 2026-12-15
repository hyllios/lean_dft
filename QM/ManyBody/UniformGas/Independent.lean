/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Gas

/-! # Independent products, allowing overlap of the two intensity densities -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

lemma cost_append {n m : ℕ} (a : Config n) (b : Config m) :
    cost (Fin.append a b) = cost a + cost b + 2 * cross coulomb a b := by
  simp only [cost, cross, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Finset.sum_add_distrib]
  have h : (∑ j, ∑ i, coulomb (b j) (a i)) = ∑ i, ∑ j, coulomb (a i) (b j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      congrArg Inv.inv (norm_sub_rev _ _)
  rw [h]
  ring

variable (L K : Gas)

private def paired : Measure (Config (L.n + K.n)) :=
  (L.P.prod K.P).map (fun p ↦ Fin.append p.1 p.2)

lemma intensity_append : intensity (paired L K) =
    intensity L.P + intensity K.P := by
  unfold paired
  simp only [intensity, Measure.sum_fintype, Fin.sum_univ_add,
    Measure.map_map (measurable_pi_apply _) measurable_append, Function.comp_def,
    Fin.append_left, Fin.append_right]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (by rw [Measure.map_map (measurable_pi_apply i) measurable_fst]; rfl :
      (L.P.prod K.P).map (fun p ↦ p.1 i) =
      ((L.P.prod K.P).map Prod.fst).map (fun a ↦ a i)).trans
        (by rw [measurePreserving_fst.map_eq])
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (by rw [Measure.map_map (measurable_pi_apply i) measurable_snd]; rfl :
      (L.P.prod K.P).map (fun p ↦ p.2 i) =
      ((L.P.prod K.P).map Prod.snd).map (fun a ↦ a i)).trans
        (by rw [measurePreserving_snd.map_eq])

private lemma expected :
    Integrable cost (paired L K) ∧
    (∫ a, cost a ∂paired L K) =
      (∫ a, cost a ∂L.P) + (∫ b, cost b ∂K.P) + 2 * direct L.P K.P := by
  unfold paired
  rw [integrable_map_measure (cost_measurable (L.n + K.n)).aestronglyMeasurable
    measurable_append.aemeasurable, integral_map measurable_append.aemeasurable
    (cost_measurable _).aestronglyMeasurable]
  simp only [Function.comp_def, cost_append]
  obtain ⟨hc, he⟩ := cross_integral L.P K.P measurable_coulomb (L.integrable K)
  change _ = direct L.P K.P at he
  have ha : Integrable (fun p ↦ cost p.1) (L.P.prod K.P) :=
    L.finite.comp_fst _
  have hb : Integrable (fun p ↦ cost p.2) (L.P.prod K.P) :=
    K.finite.comp_snd _
  have hab : Integrable (fun p ↦ cost p.1 + cost p.2) (L.P.prod K.P) := ha.add hb
  have hd : Integrable (fun p ↦ 2 * cross coulomb p.1 p.2) (L.P.prod K.P) := hc.const_mul 2
  refine ⟨hab.add hd, ?_⟩
  rw [integral_add hab hd,
    integral_add ha hb, integral_const_mul, he, integral_fun_fst, integral_fun_snd]
  rw [probReal_univ, probReal_univ, one_smul, one_smul]

lemma distinct_measurable (n : ℕ) :
    MeasurableSet {a : Config n | Function.Injective a} := by
  simp only [Function.Injective, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ by
    by_cases h : i = j
    · simp [h]
    · simp only [h, imp_false, ← Set.compl_ofPred]
      exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

private lemma distinct_append :
    ∀ᵐ a ∂paired L K, Function.Injective a := by
  unfold paired
  refine (ae_map_iff measurable_append.aemeasurable (distinct_measurable _)).mpr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae L.distinct,
    Measure.quasiMeasurePreserving_snd.ae K.distinct, L.no_collision K] with p ha hb h
  exact injective_append ha hb h

/-- Concatenation of independently sampled configurations. -/
def Gas.join (L K : Gas) : Gas where
  n := L.n + K.n
  P := paired L K
  prob := ⟨by
    rw [paired, Measure.map_apply measurable_append MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  distinct := distinct_append L K
  finite := (expected L K).1
  bound := by
    obtain ⟨M, hm, hM⟩ := L.bound
    obtain ⟨N, hn, hN⟩ := K.bound
    refine ⟨M + N, add_nonneg hm hn, ?_⟩
    rw [intensity_append, BoundedBy, ENNReal.ofReal_add hm hn, add_smul]
    exact add_le_add hM hN

lemma Gas.density_join : (L.join K).density = L.density + K.density := intensity_append L K

lemma direct_symm : direct K.P L.P = direct L.P K.P := by
  unfold direct
  rw [← integral_prod_swap (μ := intensity L.P) (ν := intensity K.P)]
  exact integral_congr_ae (ae_of_all _ fun p ↦ congrArg Inv.inv (norm_sub_rev p.1 p.2))

lemma direct_join :
    direct (L.join K).P (L.join K).P =
      direct L.P L.P + direct L.P K.P + (direct K.P L.P + direct K.P K.P) := by
  have he : intensity (L.join K).P = intensity L.P + intensity K.P := intensity_append L K
  change (∫ p, Function.uncurry coulomb p ∂(intensity (L.join K).P).prod
    (intensity (L.join K).P)) = _
  rw [he, Measure.add_prod, Measure.prod_add, Measure.prod_add,
    integral_add_measure ((L.integrable L).add_measure (L.integrable K))
      ((K.integrable L).add_measure (K.integrable K)),
    integral_add_measure (L.integrable L) (L.integrable K),
    integral_add_measure (K.integrable L) (K.integrable K)]
  rfl

/-- All cross terms cancel exactly in the indirect energy. -/
theorem Gas.energy_join :
    (L.join K).energy = L.energy + K.energy := by
  have he : (∫ a, cost a ∂(L.join K).P) =
      (∫ a, cost a ∂L.P) + (∫ b, cost b ∂K.P) + 2 * direct L.P K.P := (expected L K).2
  unfold Gas.energy
  rw [he, direct_join, direct_symm L K]
  ring

end QM.ManyBody.UniformGas
end
