/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Fractional.Sectors
import DFT.Lattice.KohnSham.FractionalNumber

/-!
# Chords on the Hubbard dimer energy diagram

For nonnegative repulsion every pair of neighbors supports
the sector table. For attraction the two even chords support it.

## Main results

* `repulsive` gives the energy at all intermediate charges.
* `left_pair` and `right_pair` connect sectors differing by two.
-/

namespace DFT.Lattice.Bridge.Fractional

noncomputable section
open Real KohnSham HubbardDimer

variable {t U θ ν : ℝ}

def saving (t U : ℝ) := -t - E0 t U / 2

lemma repulsion (ht : 0 < t) (hu : 0 ≤ U) :
    4 * t ≤ cH t U ∧ cH t U ≤ U + 4 * t := by
  have he := cH_sq (t := t) (U := U)
  have hc := cH_nonneg (t := t) (U := U)
  constructor <;> nlinarith [sq_nonneg U]

lemma attraction (ht : 0 < t) (hu : U < 0) :
    0 < saving t U ∧ 0 < U - E0 t U ∧ U - E0 t U < 2 * t := by
  have he := cH_sq (t := t) (U := U)
  have hc := cH_nonneg (t := t) (U := U)
  have hl : 4 * t ≤ cH t U := by nlinarith [sq_nonneg U]
  unfold saving E0
  exact ⟨by linarith,by nlinarith,by nlinarith⟩

theorem repulsive (ht : 0 < t) (hu : 0 ≤ U) (j : Fin 4) (hθ : θ ∈ Set.Icc 0 1) :
    numberEnsembleEnergy (table t U) (j.val + θ) =
      (1 - θ) * table t U j.castSucc + θ * table t U j.succ := by
  obtain ⟨hl,hr⟩ := repulsion ht hu
  apply numberEnsembleEnergy_adjacent _ j _ hθ
  intro k
  fin_cases j <;> fin_cases k <;> norm_num [table,E0,Fin.succ] <;> linarith

theorem left_pair (ht : 0 < t) (hu : U < 0) (hθ : θ ∈ Set.Icc 0 1) :
    numberEnsembleEnergy (table t U) (2 * θ) = θ * E0 t U := by
  obtain ⟨hl,hr,_⟩ := attraction ht hu
  unfold saving at hl
  have hh := sectorChord (table t U) 0 2 (E0 t U / 2)
    (fun k => by fin_cases k <;> norm_num [table] <;> linarith)
    (by norm_num [table]) hθ
  have ha := hh.csInf_eq
  change numberEnsembleEnergy _ _ = _ at ha
  norm_num [table] at ha
  rw [mul_comm]
  exact ha

theorem right_pair (ht : 0 < t) (hu : U < 0) (hθ : θ ∈ Set.Icc 0 1) :
    numberEnsembleEnergy (table t U) (2 + 2 * θ) =
      (1 - θ) * E0 t U + θ * (2 * U) := by
  obtain ⟨hl,hr,_⟩ := attraction ht hu
  unfold saving at hl
  have hh := sectorChord (table t U) 2 4 (U - E0 t U / 2)
    (fun k => by fin_cases k <;> norm_num [table] <;> linarith)
    (by norm_num [table]; ring) hθ
  have ha := hh.csInf_eq
  change numberEnsembleEnergy _ _ = _ at ha
  norm_num [table] at ha
  unfold table
  convert ha using 2
  ring

end

end DFT.Lattice.Bridge.Fractional
