/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HardCore.Operators

/-!
# Hopping signs on an ordered chain

The creation and annihilation signs are evaluated in the
same intermediate configuration. They cancel between neighbours.
At the cut of the ring all remaining particles contribute.

## Main results

* `number` and `adjacent` compare the full Fock matrices.
* `closing` computes the boundary sign in a fixed sector.
-/

namespace DFT.Lattice.Bridge.HardCore

noncomputable section
open Matrix QM.ManyBody Finset

namespace Chain

variable {L N : ℕ}

def boson (i j : Fin L) := (lower i)ᴴ * lower j

def fermion (i j : Fin L) := cre i * ann j

def parity (N : ℕ) : ℂ := (-1) ^ (N - 1)

theorem number (i : Fin L) : num i = occupation i := by
  apply Matrix.ext_of_mulVec_single
  intro u
  rw [num_mulVec_single, occupation_single]

lemma column (i j : Fin L) (s : Config L) :
    boson i j *ᵥ Pi.single s 1 =
      if j ∈ s ∧ i ∉ s.erase j then Pi.single (insert i (s.erase j)) 1 else 0 := by
  rw [boson, ← mulVec_mulVec, lower_single]
  by_cases h : j ∈ s
  · rw [ite_eq_left h, raise_single]
    simp [h]
  simp [h]

lemma sign (i j : Fin L) (s t : Config L) :
    fermion i j t s = (jwSign j (s.erase j) * jwSign i (s.erase j)) * boson i j t s := by
  have he : fermion i j *ᵥ Pi.single s 1 =
      (jwSign j (s.erase j) * jwSign i (s.erase j)) • (boson i j *ᵥ Pi.single s 1) := by
    rw [fermion, ← mulVec_mulVec, ann_mulVec_single, column]
    by_cases hj : j ∈ s
    · rw [ite_eq_left hj, mulVec_smul, cre_mulVec_single]
      by_cases hi : i ∈ s.erase j <;> simp [hi, hj, smul_smul]
    simp [hj]
  simpa only [mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul] using congrFun he t

theorem adjacent (i : Fin L) :
    fermion i.castSucc i.succ = boson i.castSucc i.succ := by
  ext t s
  by_cases h : i.castSucc ∈ s.erase i.succ
  · have hh := congrFun (column i.castSucc i.succ s) t
    simp only [mulVec_single_one, col_apply, h, not_true_eq_false, and_false, ite_false,
      Pi.zero_apply] at hh
    rw [sign, hh, mul_zero]
  have he : (s.erase i.succ).filter (· < i.succ) =
      (s.erase i.succ).filter (· < i.castSucc) := by
    ext j
    simp only [mem_filter]
    have hn : j ∈ s.erase i.succ → j ≠ i.castSucc := by
      rintro hj rfl
      exact h hj
    by_cases hj : j ∈ s.erase i.succ
    · have hne : j.val ≠ i.val := fun he => hn hj (Fin.ext he)
      simp only [hj, true_and, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
      omega
    simp [hj]
  have hs : jwSign i.succ (s.erase i.succ) = jwSign i.castSucc (s.erase i.succ) := by
    rw [jwSign, jwSign, below, below, he]
  rw [sign, hs, jwSign_mul_self, one_mul]

theorem closing (s : Conf (L + 1) N) (t : Config (L + 1)) :
    fermion 0 (Fin.last L) t s.val = parity N * boson 0 (Fin.last L) t s.val := by
  rw [sign]
  by_cases hj : Fin.last L ∈ s.val
  · have he : (s.val.erase (Fin.last L)).filter (· < Fin.last L) =
        s.val.erase (Fin.last L) := by
      apply filter_true_of_mem
      intro i hi
      exact lt_of_le_of_ne (Fin.le_last i) (mem_erase.mp hi).1
    have hh : jwSign 0 (s.val.erase (Fin.last L)) = 1 := by simp [jwSign, below]
    rw [hh, mul_one, jwSign, below, he, card_erase_of_mem hj, s.prop, parity]
  have hh := congrFun (column 0 (Fin.last L) s.val) t
  simp only [mulVec_single_one, col_apply, hj, false_and, ite_false, Pi.zero_apply] at hh
  rw [hh, mul_zero, mul_zero]

end Chain

end

end DFT.Lattice.Bridge.HardCore
