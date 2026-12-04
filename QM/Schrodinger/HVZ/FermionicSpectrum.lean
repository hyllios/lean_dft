/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.FermionicHamiltonian

/-!
# Essential-spectrum bounds for the fermionic Hamiltonian

## Main results

* `fermionic_essSpectrum_subset` lifts a singular sequence to the full spatial Hilbert space.
* `fermionic_essSpectrum_subset_Ici_molEnergy` excludes energies below the unrestricted
  one-electron ionization threshold.
-/

open QuantumMechanics QM.Schrodinger.Kato Filter Topology
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.Essential

namespace QM.Schrodinger.HVZ

variable {K : ℕ} (R : Fin K → R3) (Z : Fin K → ℝ)

/-- A singular sequence in the fermionic Hilbert space is also singular in the full space. -/
theorem fermionic_essSpectrum_subset (N : ℕ) :
    essSpectrum (isSelfAdjoint_fermionicHamiltonian R Z N) ⊆
      essSpectrum (isSelfAdjoint_molecule R Z N) := by
  rintro lam ⟨u, hn, hw, he⟩
  let S := (fermionicSector N).toSubmodule
  refine ⟨fun i ↦ ⟨(u i).val.val, (u i).property⟩, hn, ?_, he⟩
  intro g
  exact (hw (S.orthogonalProjectionOnto g)).congr fun i ↦
    S.inner_orthogonalProjectionOnto_eq_of_mem_right (u i).val g

/-- The unrestricted ionization threshold is a lower bound for the fermionic essential spectrum. -/
theorem fermionic_essSpectrum_subset_Ici_molEnergy (n : ℕ) :
    essSpectrum (isSelfAdjoint_fermionicHamiltonian R Z (n + 1)) ⊆ Set.Ici (molEnergy n R Z) :=
  (fermionic_essSpectrum_subset R Z (n + 1)).trans (essSpectrum_subset_Ici R Z n)

end QM.Schrodinger.HVZ
