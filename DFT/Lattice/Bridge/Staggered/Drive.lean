/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Pure
import DFT.Lattice.Bridge.Staggered.Blocks

/-!
# The staggered source is conserved

The two endpoint shifts with opposite signs commute. Their
difference gives twice the source. Its eigenvalues on the
ground space determine the cooling probabilities.

## Main results

* `commute_drive` proves conservation on all sixteen configurations.
* `drive_modes` evaluates the four ground vectors.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder

lemma drive_herm : drive.IsHermitian := by
  simp [drive,IsHermitian,add_comm pairA,add_comm pairB]

lemma drive_eq : drive = (1/2 : ℂ) • (shifted (-1) - shifted 1) := by
  simp [shifted,system]
  module

private lemma switches (x : Vec) :
    shifted (-1) *ᵥ shifted 1 *ᵥ x = shifted 1 *ᵥ shifted (-1) *ᵥ x := by
  funext s
  have h0 := paired_rows
  have h1 := single_rows
  have h2 := triple_rows
  have h3 := split_rows
  rcases configs s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [h0,h1,h2,h3,Complex.ofReal_one,Complex.ofReal_neg] <;> ring

lemma commute_drive : Commute drive (shifted 1) := by
  rw [drive_eq]
  apply Commute.smul_left
  apply Commute.sub_left _ (Commute.refl _)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,← mulVec_mulVec]
  exact switches _

def otherOdd : Fock 4 := WithLp.toLp 2
  (Pi.single {1} (1/2) + Pi.single {3} (1/2) +
    Pi.single {0,1,3} (1/2) - Pi.single {1,2,3} (1/2))

lemma other_unit : ‖otherOdd‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq,all_configs]
  norm_num [otherOdd,Pi.single_apply,Finset.ext_iff,Fin.forall_fin_succ,norm_div]

lemma other_zero : shifted 1 *ᵥ otherOdd.ofLp = 0 := by
  apply (positive le_rfl).dotProduct_mulVec_zero_iff.mp
  rw [form]
  norm_num [otherOdd,Pi.single_apply,Finset.ext_iff,Fin.forall_fin_succ,energy,evenForm,oddForm]

set_option maxHeartbeats 900000 in -- heartbeats: check the four vector equations in the occupation basis.
lemma drive_modes :
    drive *ᵥ (state 1).ofLp = (2 : ℂ) • (state 1).ofLp ∧ drive *ᵥ bond.ofLp = 0 ∧
    drive *ᵥ oddVector.ofLp = oddVector.ofLp ∧ drive *ᵥ otherOdd.ofLp = otherOdd.ofLp := by
  rw [drive_eq]
  simp only [smul_mulVec,sub_mulVec,end_zero,bond_zero,odd_zero,other_zero,sub_zero]
  refine ⟨?_,?_,?_,?_⟩ <;> funext s <;>
    rcases configs s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [paired_rows,split_rows,single_rows,triple_rows,state,raw,bond,oddVector,
      otherOdd,Pi.single_apply,Finset.ext_iff,Fin.forall_fin_succ] <;> ring

end

end DFT.Lattice.Bridge.Staggered
