/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Localization.Joining

/-! # Measurability and positivity of the interface kinetic cost -/

noncomputable section

open MeasureTheory Set Filter
open scoped Real ENNReal

namespace QM.ManyBody.Localization.Interface

variable {n m : ℕ}

lemma measurable_clearance (i : Fin n) : Measurable (fun a : Config n ↦ clearance a i) := by
  apply measurable_of_Ioi
  intro t
  have he : (fun a : Config n ↦ clearance a i) ⁻¹' Ioi t =
      {a | t < (1 : ℝ)} ∩ ⋂ j : Fin n, ⋂ (_ : j ≠ i), {a | t < dist (a i) (a j)} := by
    ext a
    simp only [mem_preimage, mem_Ioi, mem_inter_iff, mem_ofPred_eq, mem_iInter]
    constructor
    · exact fun h ↦ ⟨h.trans_le (clearance_le_one a i),
        fun j hj ↦ h.trans_le (clearance_le_dist a i j hj.symm)⟩
    rintro ⟨h, hd⟩
    rcases clearance_cases a i with e | ⟨j, hj, e⟩
    · rwa [e]
    rw [← e]
    exact hd j hj
  rw [he]
  refine (measurableSet_lt measurable_const measurable_const).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_)
  exact measurableSet_lt measurable_const ((measurable_pi_apply i).dist (measurable_pi_apply j))

lemma measurable_kinetic : Measurable (kineticSum (E := X) (P := n)) := by
  unfold kineticSum radius
  exact Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_const.div ((measurable_clearance i).div_const _)).pow_const _

lemma measurable_append :
    Measurable (fun p : Config n × Config m ↦ Fin.append p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  induction i using Fin.addCases with
  | left i => simp only [Fin.append_left]; fun_prop
  | right i => simp only [Fin.append_right]; fun_prop

lemma measurable_change :
    Measurable (fun p : Config n × Config m ↦ change p.1 p.2) :=
  (measurable_kinetic.comp measurable_append).sub
    ((measurable_kinetic.comp measurable_fst).add (measurable_kinetic.comp measurable_snd))

lemma injective_append {a : Config n} {b : Config m} (ha : Function.Injective a)
    (hb : Function.Injective b) (hd : ∀ i j, a i ≠ b j) : Function.Injective (Fin.append a b) := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Fin.append_left, Fin.append_right]
  · exact fun h ↦ congrArg _ (ha h)
  · exact fun h ↦ False.elim (hd _ _ h)
  · exact fun h ↦ False.elim (hd _ _ h.symm)
  · exact fun h ↦ congrArg _ (hb h)

end QM.ManyBody.Localization.Interface
end
