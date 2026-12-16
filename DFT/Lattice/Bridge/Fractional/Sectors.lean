/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Sectors
import QM.Green.Vacuum

/-!
# Hubbard dimer ground energies at every particle number

The end sectors contain one configuration each. Combine their
diagonal entries with the one-, two- and three-particle minima.

## Main results

* `all_sectors` realizes every entry of the sector table in Fock space.
-/

namespace DFT.Lattice.Bridge.Fractional

noncomputable section
open Real KohnSham HubbardDimer

variable {t U θ ν : ℝ}

open Matrix QM.ManyBody QM.Green QM.Green.Dimer
attribute [local irreducible] dimerH

def table (t U : ℝ) : Fin 5 → ℝ := ![0,-t,E0 t U,U-t,2*U]

lemma ends (t U : ℝ) :
    (dimerH t U ∅ ∅).re = 0 ∧ (dimerH t U Finset.univ Finset.univ).re = 2 * U := by
  have he (s : Finset (Fin 4)) : dimerH t U s s = (dimerH t U *ᵥ cfg s) s := by
    rw [cfg,mulVec_single_one]
    rfl
  rw [he,he Finset.univ,show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide]
  simp only [cfg,dimerH_mulVec_single]
  simp (config := {decide := true}) only [ann_mulVec_single,cre_mulVec_single,ite_true,
    ite_false,Matrix.mulVec_smul,Matrix.mulVec_zero,smul_zero,zero_add,add_zero]
  simp (config := {decide := true}) [Pi.single_apply,jwSign,below,Finset.filter_insert,
    Finset.erase_insert_of_ne]
  ring

theorem all_sectors (ht : 0 < t) (U : ℝ) (k : Fin 5) :
    ∃ Ψ, IsNGround (dimerH t U) k.val Ψ (table t U k) := by
  have hc : IsNumConserving (dimerH t U) := by
    rw [dimerH_eq]
    exact isNumConserving_ham _ _
  have ha := isNGround_vacuum (dimerH_isHermitian t U) hc
  have hb := isNGround_fullState (dimerH_isHermitian t U) hc
  rw [(ends t U).1] at ha
  rw [(ends t U).2] at hb
  obtain ⟨hl,hm,hu⟩ := Ensemble.Dimer.sectors ht U
  fin_cases k
  · exact ⟨_,ha⟩
  · exact ⟨_,hl⟩
  · exact ⟨_,hm⟩
  · exact ⟨_,hu⟩
  · exact ⟨_,hb⟩

end

end DFT.Lattice.Bridge.Fractional
