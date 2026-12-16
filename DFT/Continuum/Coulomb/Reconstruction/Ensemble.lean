/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.Reconstruction.Mixture
import DFT.Continuum.Coulomb.Reconstruction.Identification

/-!
# Molecular identification from finite ground ensembles

## Main results

* `Mixture.transfer` gives the same positive-weight eigenvectors at every
  maximizing nuclear field.
* `Mixture.recovery` proves recovery from the density of the mixture alone.
-/

noncomputable section

namespace DFT.Continuum.Coulomb.Reconstruction

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato
open MeasureTheory Set Filter Topology

variable {N K J : ℕ} {R : Fin K → Kato.R3} {Z : Fin K → ℝ}
  {S : Fin J → Kato.R3} {W : Fin J → ℝ} {u : MolecularTrial N} {ρ : Kato.R3 → ℝ}

namespace Mixture

variable {L : ℕ} {m : Mixture N L}

private lemma attained (hg : ∀ i, 0 < m.weight i → Ground (m.trial i) R Z) :
    fermionicEnergy R Z N = m.internal + ∫ r, nuclearPotential R Z r * m.density r := by
  let v := molecularNuclearField N R Z
  change _ = _ + ∫ r, v.val r * m.density r
  rw [← m.pairing v, ← one_mul (fermionicEnergy R Z N), ← m.total, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (m.nonneg i).eq_or_lt with he | hp
  · rw [← he, zero_mul, zero_mul]
  have ha := (hg i hp).attains
  rw [Saturates, ((m.trial i).ground_density_eq R Z (hg i hp)).1,
    EReal.coe_eq_coe_iff, sub_eq_iff_eq_add] at ha
  exact congrArg (m.weight i * ·) ha

theorem attains (hg : ∀ i, 0 < m.weight i → Ground (m.trial i) R Z) :
    Saturates N m.density R Z ∧
    molecularLieb (N := N) (fun v ↦ ∫ r, v.val r * m.density r) = (m.internal : EReal) := by
  have he := attained hg
  have ha : fermionicEnergy R Z N - (∫ r, nuclearPotential R Z r * m.density r) =
      m.internal := sub_eq_iff_eq_add.mpr he
  rw [Saturates, ha]
  suffices ht : (m.internal : EReal) ≤ molecularLieb (N := N)
      (fun v ↦ ∫ r, v.val r * m.density r) from
    ⟨ht.antisymm m.dual_le, m.dual_le.antisymm ht⟩
  have hl := le_iSup (fun v : MolecularPotential N ↦
      molecularTrialEnergy v - ((∫ r, v.val r * m.density r : ℝ) : EReal))
      (molecularNuclearField N R Z)
  rw [molecularTrialEnergy_nuclear, ← EReal.coe_sub] at hl
  rw [← ha]
  exact hl

theorem transfer (hg : ∀ i, 0 < m.weight i → Ground (m.trial i) R Z)
    (hs : Saturates N m.density S W) {i : Fin L} (hi : 0 < m.weight i) :
    Ground (m.trial i) S W := by
  rw [Saturates, (attains hg).2, EReal.coe_eq_coe_iff, sub_eq_iff_eq_add] at hs
  have hb (j) : fermionicEnergy S W N ≤ m.value (molecularNuclearField N S W) j := by
    apply EReal.coe_le_coe_iff.mp
    rw [← molecularTrialEnergy_nuclear]
    exact iInf_le _ (m.trial j)
  have he := m.at_minimum _ hb hs hi
  apply (hg i hi).transfer
  rw [Saturates, ((m.trial i).ground_density_eq R Z (hg i hi)).1,
    EReal.coe_eq_coe_iff, sub_eq_iff_eq_add]
  exact he

theorem recovery (hN : 1 ≤ N) (hr : Function.Injective R)
    (hg : ∀ i, 0 < m.weight i → Ground (m.trial i) R Z)
    (he : m.density =ᵐ[volume] ρ) : Recovery ρ N R Z := by
  obtain ⟨i, hi⟩ := m.positive
  refine Recovery.congr (ρ := m.density) ?_ he
  exact recovery_of_transfer hN hr (m.mass hN) (hg i hi) (attains hg).1
    (fun hs ↦ transfer hg hs hi)

end Mixture

end DFT.Continuum.Coulomb.Reconstruction
