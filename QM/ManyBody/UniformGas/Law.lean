/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Localization.Neutral

/-! # The classical constrained search at unit density -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

/-- Ordered repulsion. The diagonal contributes zero by the convention for inversion. -/
def cost {n : ℕ} (a : Config n) := cross coulomb a a

lemma cost_measurable (n : ℕ) : Measurable (cost (n := n)) := by
  unfold cost cross coulomb
  fun_prop

lemma cost_nonneg {n : ℕ} (a : Config n) : 0 ≤ cost a := by
  unfold cost cross coulomb
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)

/-- Fixed particle number, unit intensity, finite energy. The law can be labelled
since only permutation-invariant quantities enter the search. -/
structure Law (A : Set X) where
  n : ℕ
  P : Measure (Config n)
  prob : IsProbabilityMeasure P
  region : MeasurableSet A
  uniform : intensity P = volume.restrict A
  distinct : ∀ᵐ a ∂P, Function.Injective a
  finite : Integrable cost P

attribute [instance] Law.prob

variable {A B : Set X}

/-- Mean Coulomb repulsion minus the direct energy, both counting unordered pairs. -/
def Law.energy (L : Law A) := (∫ a, cost a ∂L.P) / 2 - direct L.P L.P / 2

/-- Canonical classical indirect energy on a region with unit density. -/
def energy (A : Set X) := sInf (Set.range (@Law.energy A))

lemma Law.particles (L : Law A) : volume A = L.n := by
  rw [← Measure.restrict_apply_univ, ← L.uniform, intensity_mass]

lemma Law.finite_volume (L : Law A) : volume A ≠ ∞ := by
  rw [L.particles]
  exact ENNReal.natCast_ne_top _

lemma Law.bounded (L : Law A) : BoundedBy (intensity L.P) 1 := by
  rw [L.uniform, BoundedBy, ENNReal.ofReal_one, one_smul]
  exact Measure.restrict_le_self

lemma Law.cell (L : Law A) : Cell L.P A 1 := by
  refine ⟨L.bounded, L.region, L.distinct.and (ae_all_iff.mpr fun i ↦ ?_)⟩
  have ha : ∀ᵐ x ∂intensity L.P, x ∈ A := L.uniform.symm ▸ ae_restrict_mem L.region
  exact (ae_map_iff (p := fun x ↦ x ∈ A) (f := fun a : Config L.n ↦ a i)
    (measurable_pi_apply i).aemeasurable L.region).mp (Measure.ae_sum_iff.mp ha i)

lemma Law.integrable (L : Law A) (K : Law B) :
    Integrable (Function.uncurry coulomb) ((intensity L.P).prod (intensity K.P)) :=
  K.bounded.coulomb zero_le_one

end QM.ManyBody.UniformGas
end
