/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HardCore.Embedding

/-!
# Onsite pairs and hard-core ladder operators

Here the hard-core site operators have no signs. The spin ordering
phase of the embedding cancels the fermionic signs in a pair.

## Main results

* `create` and `destroy` intertwine the two pairs of ladder operators.
* `charge_eq` identifies twice the hard-core density with the electron charge.
-/

namespace DFT.Lattice.Bridge.HardCore

noncomputable section
open Matrix QM.ManyBody Finset

variable {L : ℕ}

def lower (i : Fin L) : FockOp L :=
  Matrix.of fun u v => if i ∈ v ∧ u = v.erase i then 1 else 0

def occupation (i : Fin L) := (lower i)ᴴ * lower i
def pair (i : Fin L) := ann (dnM i) * ann (upM i)
def charge (i : Fin L) := num (upM i) + num (dnM i)

lemma lower_single (i : Fin L) (u : Config L) :
    lower i *ᵥ Pi.single u 1 = if i ∈ u then Pi.single (u.erase i) 1 else 0 := by
  ext v
  by_cases h : i ∈ u <;> simp [lower, h, Pi.single_apply]

lemma raise_single (i : Fin L) (u : Config L) :
    (lower i)ᴴ *ᵥ Pi.single u 1 = if i ∉ u then Pi.single (insert i u) 1 else 0 := by
  ext v
  have he : i ∈ v ∧ u = v.erase i ↔ i ∉ u ∧ v = insert i u := by
    constructor
    · rintro ⟨hv,rfl⟩
      exact ⟨notMem_erase i v, (insert_erase hv).symm⟩
    · rintro ⟨hu,rfl⟩
      exact ⟨mem_insert_self _ _, (erase_insert hu).symm⟩
  by_cases h : i ∈ u <;> simp [lower, he, h, Pi.single_apply]

lemma occupation_single (i : Fin L) (u : Config L) :
    occupation i *ᵥ Pi.single u 1 = (if i ∈ u then 1 else 0 : ℂ) • Pi.single u 1 := by
  rw [occupation, ← mulVec_mulVec, lower_single]
  by_cases h : i ∈ u
  · rw [ite_eq_left h, raise_single, ite_eq_left (notMem_erase i u), insert_erase h]
    simp [h]
  · simp [h]

theorem create (i : Fin L) :
    cre (upM i) * cre (dnM i) * embed L = embed L * (lower i)ᴴ := by
  apply Matrix.ext_of_mulVec_single
  intro u
  rw [← mulVec_mulVec, ← mulVec_mulVec, column, mulVec_smul, cre_mulVec_single,
    ← mulVec_mulVec, raise_single]
  by_cases h : i ∈ u
  · simp [h]
  simp only [dnM_mem_spinConf, h, not_false_eq_true, ite_true, insert_dnM_spinConf,
    jwSign_dnM, mulVec_smul, cre_mulVec_single, upM_mem_spinConf, insert_upM_spinConf,
    jwSign_upM, column, card_insert_of_notMem h, phase_step, smul_smul]
  rw [mul_assoc (phase u.card), mul_assoc ((-1 : ℂ) ^ u.card), jwSign_mul_self, mul_one, mul_comm]

theorem destroy (i : Fin L) : pair i * embed L = embed L * lower i := by
  apply Matrix.ext_of_mulVec_single
  intro u
  rw [pair, ← mulVec_mulVec, ← mulVec_mulVec, column, mulVec_smul, ann_mulVec_single,
    ← mulVec_mulVec, lower_single]
  by_cases h : i ∈ u
  · have hc : u.card = (u.erase i).card + 1 := (card_erase_add_one h).symm
    simp only [upM_mem_spinConf, h, ite_true, spinConf_erase_upM, jwSign_upM,
      mulVec_smul, ann_mulVec_single, dnM_mem_spinConf, spinConf_erase_dnM, jwSign_dnM,
      column, smul_smul]
    rw [hc, phase_step]
    have hs : (-1 : ℂ) ^ (u.erase i).card * (-1) ^ (u.erase i).card = 1 := by
      simp [← mul_pow]
    conv_lhs =>
      lhs
      rw [show ∀ z w p : ℂ, z*p*w * (z*w) = z*z * (w*w) * p by intros; ring,
        hs, jwSign_mul_self, one_mul, one_mul]
  · simp [h]

theorem charge_eq (i : Fin L) : charge i * embed L = embed L * ((2 : ℂ) • occupation i) := by
  apply Matrix.ext_of_mulVec_single
  intro u
  rw [← mulVec_mulVec, column, mulVec_smul, charge, add_mulVec, num_mulVec_single,
    num_mulVec_single, ← mulVec_mulVec, smul_mulVec, occupation_single, mulVec_smul,
    mulVec_smul, column]
  by_cases h : i ∈ u <;> simp [h, two_smul, smul_add]

end

end DFT.Lattice.Bridge.HardCore
