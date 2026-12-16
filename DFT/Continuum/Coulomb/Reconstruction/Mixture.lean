/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.Reconstruction.Recovery

/-!
# Density pairings and variational bounds for finite mixtures

## Main results

* `Mixture.mass` and `Mixture.pairing` evaluate the density integrals.
* `Mixture.dual_le` bounds the molecular Lieb supremum by the mean internal energy.
* `Mixture.at_minimum` detects equality component by component.
-/

noncomputable section

namespace DFT.Continuum.Coulomb.Reconstruction

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato
open MeasureTheory Set Filter Topology

variable {N K J : ℕ} {R : Fin K → Kato.R3} {Z : Fin K → ℝ}
  {S : Fin J → Kato.R3} {W : Fin J → ℝ} {u : MolecularTrial N} {ρ : Kato.R3 → ℝ}

/-- A finite family of normalized antisymmetric trials with probability weights. -/
structure Mixture (N L : ℕ) where
  trial : Fin L → MolecularTrial N
  weight : Fin L → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

namespace Mixture

variable {L : ℕ} (m : Mixture N L)

def density (x : Kato.R3) := ∑ i, m.weight i * (m.trial i).density x

def internal := ∑ i, m.weight i * (m.trial i).internalEnergy

def value (v : MolecularPotential N) (i : Fin L) :=
  (m.trial i).internalEnergy + ∫ r, v.val r * (m.trial i).density r

lemma positive : ∃ i, 0 < m.weight i := by
  by_contra! h
  have ht := Finset.sum_nonpos (s := Finset.univ) (fun i _ ↦ h i)
  rw [m.total] at ht
  exact one_pos.not_ge ht

theorem mass (hN : 1 ≤ N) : ∫ x, m.density x = N := by
  have hi (i : Fin L) : Integrable (m.trial i).density := by
    refine Integrable.of_integral_ne_zero ?_
    rw [trial_mass]
    exact_mod_cast Nat.one_le_iff_ne_zero.mp hN
  unfold density
  rw [integral_finsetSum _ (fun i _ ↦ (hi i).const_mul _)]
  simp_rw [integral_const_mul, trial_mass]
  rw [← Finset.sum_mul, m.total, one_mul]

theorem pairing (v : MolecularPotential N) :
    ∑ i, m.weight i * m.value v i = m.internal + ∫ r, v.val r * m.density r := by
  simp only [value, internal, density, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hi (i : Fin L) : Integrable fun r ↦ v.val r * (m.weight i * (m.trial i).density r) := by
    simp_rw [mul_left_comm (v.val _) (m.weight i)]
    exact (v.property _).const_mul _
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun r ↦ mul_left_comm _ _ _)

private lemma some_le (v : MolecularPotential N) :
    ∃ i, m.value v i ≤ m.internal + ∫ r, v.val r * m.density r := by
  rw [← m.pairing v]
  let a := ∑ i, m.weight i * m.value v i
  by_contra! hh
  obtain ⟨j, hj⟩ := m.positive
  have ht : ∑ i, m.weight i * a < ∑ i, m.weight i * m.value v i :=
    Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hh i).le (m.nonneg i))
      ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (hh j) hj⟩
  rw [← Finset.sum_mul, m.total, one_mul] at ht
  exact lt_irrefl a ht

theorem dual_le :
    molecularLieb (N := N) (fun v ↦ ∫ r, v.val r * m.density r) ≤ (m.internal : EReal) := by
  refine iSup_le fun v ↦ General.sub_coe_le.mpr ?_
  obtain ⟨i, hi⟩ := m.some_le v
  exact (iInf_le _ (m.trial i)).trans (EReal.coe_le_coe_iff.mpr hi)

theorem at_minimum (v : MolecularPotential N) {E : ℝ} (hb : ∀ i, E ≤ m.value v i)
    (he : E = m.internal + ∫ r, v.val r * m.density r) {i : Fin L} (hi : 0 < m.weight i) :
    E = m.value v i := by
  have hs : ∑ j, m.weight j * E = ∑ j, m.weight j * m.value v j := by
    rw [← Finset.sum_mul, m.total, one_mul, m.pairing, he]
  exact mul_left_cancel₀ hi.ne' ((Finset.sum_eq_sum_iff_of_le
    (fun j _ ↦ mul_le_mul_of_nonneg_left (hb j) (m.nonneg j))).mp hs i (Finset.mem_univ _))

end Mixture

end DFT.Continuum.Coulomb.Reconstruction
