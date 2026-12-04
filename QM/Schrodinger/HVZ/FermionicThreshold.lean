/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.FermionicLower
import QM.Schrodinger.HVZ.FermionicSpectrum
import QM.Schrodinger.HVZ.Ground

/-!
# Fermionic ground states below ionization

## Main results

* `fermionic_hvz_one` gives the full one-electron essential spectrum.
* `exists_fermionic_ground_state` gives a normalized ground state whenever the fermionic
  binding inequality holds.
-/

open QuantumMechanics QM.Schrodinger.Kato MeasureTheory
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.Essential

namespace QM.Schrodinger.HVZ

variable {N K : ℕ} (R : Fin K → R3) (Z : Fin K → ℝ)

private lemma mem_sector_of_subsingleton [Subsingleton (Fin N)] (v : SpaceDHilbertSpace (N * 3)) :
    v ∈ fermionicSector N := by
  intro p
  have hp : p = 1 := Equiv.ext fun _ ↦ Subsingleton.elim _ _
  subst p
  simp only [map_one, Units.val_one, Int.cast_one, one_smul]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving v
    (electronPerm (1 : Equiv.Perm (Fin N))).measurePreserving] with x hx
  have he : electronPerm (1 : Equiv.Perm (Fin N)) x = x := pos_injective fun j ↦ by simp
  exact hx.trans (congrArg (fun y ↦ v y) he)

/-- With zero or one electron the two variational problems agree. -/
theorem fermionicEnergy_eq_of_subsingleton (N : ℕ) [Subsingleton (Fin N)] :
    fermionicEnergy R Z N = molEnergy N R Z := by
  apply congrArg sInf
  apply (fermionicFormValues_subset R Z N).antisymm
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨⟨⟨u.val, mem_sector_of_subsingleton _⟩, u.property⟩, hu, rfl⟩

/-- The vacuum threshold is zero in the spinless fermionic sector. -/
theorem fermionicEnergy_zero : fermionicEnergy R Z 0 = 0 := by
  rw [fermionicEnergy_eq_of_subsingleton]
  obtain ⟨u, -, hu⟩ := exists_minimizer_zero R Z
  rw [← hu]
  by_contra hn
  obtain ⟨f, -, hf⟩ := exists_schwartz_approx R Z 0 u (abs_pos.mpr hn)
  rw [form_zero_electrons, zero_sub, abs_neg] at hf
  exact lt_irrefl _ hf

/-- With one electron the essential spectrum is exactly the half-line from the vacuum energy. -/
theorem fermionic_hvz_one :
    essSpectrum (isSelfAdjoint_fermionicHamiltonian R Z 1) = Set.Ici (fermionicEnergy R Z 0) := by
  rw [fermionicEnergy_eq_of_subsingleton, ← hvz R Z 0]
  apply (fermionic_essSpectrum_subset R Z 1).antisymm
  rintro lam ⟨u, hn, hw, he⟩
  exact ⟨fun j ↦ ⟨⟨(u j).val, mem_sector_of_subsingleton _⟩, (u j).property⟩, hn,
    fun g ↦ hw g.val, he⟩

/-- A positive total nuclear charge binds one electron in the spinless fermionic sector. -/
theorem fermionic_binding_one (hZ : 0 < ∑ k, Z k) :
    fermionicEnergy R Z 1 < fermionicEnergy R Z 0 := by
  rw [fermionicEnergy_eq_of_subsingleton, fermionicEnergy_eq_of_subsingleton]
  exact molEnergy_one_lt_zero R Z hZ

/-- Strict binding relative to the fermionic ion gives a normalized antisymmetric ground state. -/
theorem exists_fermionic_ground_state (n : ℕ)
    (hb : fermionicEnergy R Z (n + 1) < fermionicEnergy R Z n) :
    ∃ u : (fermionicHamiltonian R Z (n + 1)).domain, ‖(u : FermionicSpace (n + 1))‖ = 1 ∧
      fermionicHamiltonian R Z (n + 1) u = (fermionicEnergy R Z (n + 1) : ℂ) •
        (u : FermionicSpace (n + 1)) := by
  apply exists_eigenvector_of_bottom_notMem_essSpectrum (isSelfAdjoint_fermionicHamiltonian R Z _)
    (fermionicEnergy_mul_le R Z)
  · intro ε hε
    obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := exists_lt_of_csInf_lt (fermionicFormValues_nonempty R Z _)
      (lt_add_of_pos_right (fermionicEnergy R Z (n + 1)) hε)
    exact ⟨u, hu, he⟩
  · exact fun h ↦ hb.not_ge (fermionic_essSpectrum_subset_Ici R Z n h)

/-- One electron in a molecule of positive total nuclear charge has a fermionic ground state. -/
theorem fermionic_ground_state_one (hZ : 0 < ∑ k, Z k) :
    ∃ u : (fermionicHamiltonian R Z 1).domain, ‖(u : FermionicSpace 1)‖ = 1 ∧
      fermionicHamiltonian R Z 1 u = (fermionicEnergy R Z 1 : ℂ) • (u : FermionicSpace 1) :=
  exists_fermionic_ground_state R Z 0 (fermionic_binding_one R Z hZ)

end QM.Schrodinger.HVZ
