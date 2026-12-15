/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Law

/-! # The empty gas and a one-particle trial with strictly negative indirect energy -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

/-- The vacuum, used for zero-width strips. -/
def vacuum : Law ∅ where
  n := 0
  P := Measure.dirac 0
  prob := inferInstance
  region := MeasurableSet.empty
  uniform := by simp [intensity, Measure.sum_fintype]
  distinct := ae_of_all _ fun _ ↦ Function.injective_of_subsingleton _
  finite := integrable_dirac (by finiteness)

lemma vacuum_energy : vacuum.energy = 0 := by
  have hc : (cost (n := 0)) = 0 := by funext a; simp [cost, cross]
  rw [Law.energy, direct, vacuum.uniform]
  simp only [Measure.restrict_empty, Measure.prod_zero, integral_zero_measure,
    zero_div, sub_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false, vacuum, hc]
  exact integral_zero _ _

variable {A : Set X}

/-- A single uniformly distributed point. -/
def single (h : MeasurableSet A) (ha : volume A = 1) : Law A where
  n := 1
  P := (volume.restrict A).map (fun x _ ↦ x)
  prob := ⟨by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, ha]⟩
  region := h
  uniform := by
    rw [intensity, Measure.sum_fintype, Fintype.sum_unique, Measure.map_map
      (measurable_pi_apply _) (by fun_prop)]
    exact Measure.map_id
  distinct := ae_of_all _ fun _ ↦ Function.injective_of_subsingleton _
  finite := by
    have he : (cost (n := 1)) = 0 := by funext a; simp [cost, cross, coulomb]
    rw [he]
    exact integrable_zero _ _ _

lemma Law.direct_pos (L : Law A) (ha : 0 < volume A) : 0 < direct L.P L.P := by
  let μ := (intensity L.P).prod (intensity L.P)
  have he : ∀ᵐ p : X × X ∂μ, p.1 ≠ p.2 := by
    have hh : ∀ᵐ p : X × X ∂volume.prod volume, p.1 ≠ p.2 := by
      rw [Measure.ae_prod_iff_ae_ae (p := fun p : X × X ↦ p.1 ≠ p.2)
        (measurableSet_eq_fun measurable_fst measurable_snd).compl]
      exact .of_forall fun x ↦ by simp [ae_iff, eq_comm (a := x)]
    unfold μ
    rw [L.uniform, Measure.prod_restrict]
    exact ae_restrict_of_ae hh
  apply (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun p ↦ inv_nonneg.mpr (norm_nonneg _)) (L.integrable L)).mpr
  have hs : Function.support (Function.uncurry coulomb) =ᵐ[μ] univ := by
    filter_upwards [he] with p hp
    simp [Function.support, Function.uncurry, coulomb, sub_ne_zero.mpr hp]
  change 0 < μ (Function.support (Function.uncurry coulomb))
  rw [measure_congr hs]
  unfold μ
  rw [← Set.univ_prod_univ, Measure.prod_prod, L.uniform, Measure.restrict_apply_univ]
  exact ENNReal.mul_pos ha.ne' ha.ne'

lemma single_negative (h : MeasurableSet A) (ha : volume A = 1) :
    (single h ha).energy < 0 := by
  have he := (single h ha).direct_pos (by rw [ha]; exact zero_lt_one)
  have hc : (∫ a, cost a ∂(single h ha).P) = 0 := by
    have hz : (cost (n := 1)) = 0 := by funext a; simp [cost, cross, coulomb]
    simp only [single, hz]
    exact integral_zero _ _
  rw [Law.energy, hc]
  linarith

end QM.ManyBody.UniformGas
end
