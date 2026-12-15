/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Localization.Intensity
import QM.ManyBody.Localization.Boundary
import QM.ManyBody.Localization.Readjustment

/-! # Cancellation of the direct term and the neutral product interface bound -/

noncomputable section

open MeasureTheory Set Filter
open scoped Real ENNReal

namespace QM.ManyBody.Localization.Interface

variable {n m : ℕ}

/-- A cell law with bounded intensity, supported on distinct centres in A. -/
structure Cell (P : Measure (Config n)) (A : Set X) (M : ℝ) : Prop where
  bounded : BoundedBy (intensity P) M
  measurable : MeasurableSet A
  supported : ∀ᵐ a ∂P, Function.Injective a ∧ ∀ i, a i ∈ A

/-- Kinetic readjustment plus Coulomb interaction across the interface. -/
def joinEnergy (p : Config n × Config m) := change p.1 p.2 + cross coulomb p.1 p.2

/-- Direct interaction of the two one-body densities. -/
def direct (P : Measure (Config n)) (Q : Measure (Config m)) :=
  ∫ p, coulomb p.1 p.2 ∂(intensity P).prod (intensity Q)

/-- Mean readjustment and cross energy after the neutral background subtraction. -/
def excess (P : Measure (Config n)) (Q : Measure (Config m)) :=
  (∫ p, joinEnergy p ∂P.prod Q) - direct P Q

variable {P : Measure (Config n)} {Q : Measure (Config m)}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {A B C : Set X} {M : ℝ}

omit [IsProbabilityMeasure P] in
lemma Cell.marginal (hp : Cell P A M) : ∀ᵐ x ∂intensity P, x ∈ A := by
  apply Measure.ae_sum_iff.mpr
  intro i
  apply (ae_map_iff (f := fun a : Config n ↦ a i) (μ := P) (p := fun x ↦ x ∈ A)
    (measurable_pi_apply i).aemeasurable hp.measurable).mpr
  exact hp.supported.mono fun a ha ↦ ha.2 i

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma Cell.join (hp : Cell P A M) (hq : Cell Q C M) (hd : Disjoint A C) :
    ∀ᵐ p ∂P.prod Q, 0 ≤ change p.1 p.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp.supported,
    Measure.quasiMeasurePreserving_snd.ae hq.supported] with p ha hb
  refine change_nonneg (injective_append ha.1 hb.1 fun i j he ↦ ?_)
  exact Set.disjoint_left.mp hd (ha.2 i) (he.symm ▸ hb.2 j)

lemma direct_identity (hM : 0 ≤ M) (hq : Cell Q C M) :
    Integrable (fun p ↦ cross coulomb p.1 p.2) (P.prod Q) ∧
    (∫ p, cross coulomb p.1 p.2 ∂P.prod Q) = direct P Q :=
  cross_integral _ _ measurable_coulomb (hq.bounded.coulomb hM)

theorem neutral (hM : 0 ≤ M) (hp : Cell P A M) (hq : Cell Q C M) (hd : Disjoint A C)
    (hb : MeasurableSet B) (hf : volume B ≠ ∞)
    (h : ∀ x ∈ A, ∀ y ∈ C, ‖x - y‖ ≤ 1 → x ∈ B) :
    Integrable joinEnergy (P.prod Q) ∧
    excess P Q = (∫ p, change p.1 p.2 ∂P.prod Q) ∧
    0 ≤ excess P Q ∧ excess P Q ≤ 32 * π ^ 3 * M ^ 2 * volume.real B := by
  obtain ⟨hw, he⟩ := cross_integral P Q measurable_uncurry_w (hq.bounded.pair hM)
  obtain ⟨hc, hce⟩ := direct_identity (P := P) hM hq
  have hn := hp.join hq hd
  have hi : Integrable (fun p ↦ change p.1 p.2) (P.prod Q) := by
    refine hw.mono' measurable_change.aestronglyMeasurable ?_
    filter_upwards [hn] with p h₀
    rw [Real.norm_of_nonneg h₀]
    exact change_le _ _
  have hx : excess P Q = (∫ p, change p.1 p.2 ∂P.prod Q) := by
    unfold excess joinEnergy
    rw [integral_add hi hc, hce, add_sub_cancel_right]
  refine ⟨hi.add hc, hx, ?_⟩
  rw [hx]
  refine ⟨integral_nonneg_of_ae hn, ?_⟩
  apply (integral_mono hi hw fun p ↦ change_le _ _).trans
  rw [he]
  exact boundary hp.bounded hq.bounded hM hp.marginal hq.marginal hb hf h

end QM.ManyBody.Localization.Interface
end
