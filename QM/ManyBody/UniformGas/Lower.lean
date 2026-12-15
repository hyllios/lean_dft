/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Law
import QM.ManyBody.LiebOxford.Indirect

/-! # A volume lower bound for the canonical classical search -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

variable {A B : Set X}

open QM.ManyBody.Localization
open LiebOxford hiding X

private lemma intensity_integral (L : Law A) (f : X → ℝ) (hm : Measurable f)
    (hi : Integrable f (intensity L.P)) :
    (∫ a, ∑ i, f (a i) ∂L.P) = ∫ x, f x ∂intensity L.P := by
  rw [intensity, Measure.sum_fintype, integrable_finsetSum_measure] at hi
  have he (i) (h : i ∈ Finset.univ) : Integrable (fun a ↦ f (a i)) L.P :=
    (integrable_map_measure hm.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp (hi i h)
  rw [integral_finsetSum _ he, intensity, Measure.sum_fintype, integral_finsetSum_measure hi]
  exact Finset.sum_congr rfl fun i _ ↦
    (integral_map (measurable_pi_apply i).aemeasurable hm.aestronglyMeasurable).symm

lemma Law.gaussian (L : Law A) : HasDensity L.P (A.indicator (fun _ ↦ 1)) := by
  intro t _ z
  have hm : Measurable (g t z) := by unfold g; fun_prop
  have hi : Integrable (g t z) (intensity L.P) :=
    (integrable_const 1).mono' hm.aestronglyMeasurable <| ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (g_pos _ _ _).le]
      exact g_le _ _ _
  have he (x : X) : g t z x * A.indicator (fun _ ↦ (1 : ℝ)) x = A.indicator (g t z) x := by
    by_cases h : x ∈ A <;> simp [h]
  unfold count mean
  simp_rw [he]
  rw [intensity_integral L _ hm hi, integral_indicator L.region, L.uniform]

lemma Law.rep (L : Law A) : repulsion L.P = ENNReal.ofReal (∫ a, cost a ∂L.P) := by
  rw [ofReal_integral_eq_lintegral_ofReal L.finite (ae_of_all _ cost_nonneg)]
  apply lintegral_congr
  intro a
  unfold cost cross
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ by unfold Interface.coulomb; positivity)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_erase _ (f := fun j ↦ Interface.coulomb (a i) (a j)) (a := i)
      (by simp [Interface.coulomb]),
    ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by unfold Interface.coulomb; positivity)]
  rfl

lemma Law.self (L : Law A) : LiebOxford.direct (A.indicator (fun _ ↦ 1)) =
    ENNReal.ofReal (Interface.direct L.P L.P) := by
  unfold LiebOxford.direct Interface.direct
  have hi : Integrable (fun p : X × X ↦ Interface.coulomb p.1 p.2)
      ((intensity L.P).prod (intensity L.P)) := L.integrable L
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun p ↦ inv_nonneg.mpr (norm_nonneg _)), L.uniform, Measure.prod_restrict,
    ← lintegral_indicator (L.region.prod L.region)]
  apply lintegral_congr
  intro p
  by_cases h : p.1 ∈ A <;> by_cases k : p.2 ∈ A <;>
    simp [h, k, Interface.coulomb]

/-- The Lieb–Oxford bound becomes extensive at unit density. -/
theorem Law.lower (L : Law A) : -(9 / 2) * volume.real A ≤ L.energy := by
  have hi : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) :=
    (integrable_indicator_iff L.region).mpr (integrableOn_const L.finite_volume)
  have hp : (fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) x ^ (4 / 3 : ℝ)) =
      A.indicator (fun _ ↦ (1 : ℝ)) := by
    funext x
    by_cases h : x ∈ A <;> simp [h, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
  have he := (indirect L.distinct L.gaussian (indicator_nonneg fun _ _ ↦ zero_le_one) hi
    (measurable_const.indicator L.region) (hp.symm ▸ hi)
    (by rw [L.rep]; exact ENNReal.ofReal_ne_top)).2
  rw [hp, integral_indicator_const _ L.region, smul_eq_mul, mul_one, L.rep, L.self,
    ENNReal.toReal_ofReal (integral_nonneg cost_nonneg),
    ENNReal.toReal_ofReal (show 0 ≤ Interface.direct L.P L.P from
      integral_nonneg fun _ ↦ inv_nonneg.mpr (norm_nonneg _))] at he
  exact he

lemma Law.upper (L : Law A) : UniformGas.energy A ≤ L.energy :=
  csInf_le ⟨_, forall_mem_range.mpr fun K ↦ K.lower⟩ (mem_range_self L)

lemma lower_energy (L : Law A) : -(9 / 2) * volume.real A ≤ energy A :=
  le_csInf ⟨_, mem_range_self L⟩ (forall_mem_range.mpr fun K ↦ K.lower)

end QM.ManyBody.UniformGas
end
