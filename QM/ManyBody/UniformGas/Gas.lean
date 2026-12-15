/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Law

/-! # Classical gases with bounded, spatially varying intensities -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

/-- Fixed-number classical point law with bounded intensity density. -/
structure Gas where
  n : ℕ
  P : Measure (Config n)
  prob : IsProbabilityMeasure P
  distinct : ∀ᵐ a ∂P, Function.Injective a
  finite : Integrable cost P
  bound : ∃ M, 0 ≤ M ∧ BoundedBy (intensity P) M

attribute [instance] Gas.prob

def Gas.density (L : Gas) := intensity L.P

instance (L : Gas) : IsFiniteMeasure L.density := by unfold Gas.density; infer_instance

lemma Gas.mass (L : Gas) : L.density univ = L.n := intensity_mass _

lemma Gas.atomless (L : Gas) (x : X) : L.density {x} = 0 := by
  obtain ⟨M, _, hM⟩ := L.bound
  exact nonpos_iff_eq_zero.mp ((hM {x}).trans (by simp))

lemma Gas.integrable (L K : Gas) :
    Integrable (Function.uncurry coulomb) ((intensity L.P).prod (intensity K.P)) := by
  obtain ⟨M, hn, hm⟩ := K.bound
  exact hm.coulomb hn

/-- Indirect energy, with the direct contribution subtracted once per unordered pair. -/
def Gas.energy (L : Gas) := (∫ a, cost a ∂L.P) / 2 - direct L.P L.P / 2

def Law.gas {A : Set X} (L : Law A) : Gas :=
  ⟨L.n, L.P, L.prob, L.distinct, L.finite, 1, zero_le_one, L.bounded⟩

def Gas.law (L : Gas) {A : Set X} (hm : MeasurableSet A)
    (h : L.density = volume.restrict A) : Law A :=
  ⟨L.n, L.P, L.prob, hm, h, L.distinct, L.finite⟩

lemma Gas.avoids (L : Gas) (x : X) (i : Fin L.n) : ∀ᵐ a ∂L.P, a i ≠ x := by
  have he : ∀ᵐ y ∂intensity L.P, y ≠ x := by
    simpa [ae_iff, Gas.density] using L.atomless x
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable (Measure.ae_sum_iff.mp he i)

lemma Gas.no_collision (L K : Gas) :
    ∀ᵐ p ∂L.P.prod K.P, ∀ i j, p.1 i ≠ p.2 j := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  rw [Measure.ae_prod_iff_ae_ae (p := fun p : Config L.n × Config K.n ↦ p.1 i ≠ p.2 j)
    (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd)).compl]
  exact ae_of_all _ fun a ↦ (K.avoids (a i) j).mono fun _ h ↦ h.symm

end QM.ManyBody.UniformGas
end
