/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Rotation

/-!
# Restricting the Hadamard rotation to collective states

Any two occupations of equal size are related by a site permutation.
The product rotation therefore maps the number basis back into
the same collective sector.

## Main results

* `intertwine` identifies the restricted rotation.
* `small_iso` verifies orthonormality in the reduced space.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix QM.ManyBody Finset HardCore

variable {L : ℕ}

private lemma permute {s t : Config L} (h : s.card = t.card) :
    ∃ p : Equiv.Perm (Fin L), p.finsetCongr s = t := by
  let f : (↥s) ≃ (↥t) := Fintype.equivOfCardEq (by simpa using h)
  let g : {i // i ∉ s} ≃ {i // i ∉ t} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl]
    simp [h])
  let p := (Equiv.sumCompl (· ∈ s)).symm.trans
    ((Equiv.sumCongr f g).trans (Equiv.sumCompl (· ∈ t)))
  have hp (x : ↥s) : p x = f x := by
    change p (Equiv.sumCompl (· ∈ s) (Sum.inl x)) = _
    simp [p]
  refine ⟨p,?_⟩
  apply eq_of_subset_of_card_le
  · intro j hj
    rw [Equiv.finsetCongr_apply,mem_map] at hj
    obtain ⟨i,hi,rfl⟩ := hj
    change p i ∈ t
    rw [show p i = _ from hp ⟨i,hi⟩]
    exact (f ⟨i,hi⟩).property
  simp [Equiv.finsetCongr_apply,h]

lemma radial (k : Level L) : Radial ((rotate L * dicke L).col k) := by
  intro u v h
  obtain ⟨p,rfl⟩ := permute h
  change (rotate L * dicke L) u k = (rotate L * dicke L) (p.finsetCongr u) k
  rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp p.finsetCongr
    (fun s => rotate L (p.finsetCongr u) s * dicke L s k)]
  apply sum_congr rfl
  intro s _
  rw [rotate_perm]
  simp [dicke,Equiv.finsetCongr_apply]

def small (L : ℕ) : Small L := (dicke L)ᴴ * (rotate L * dicke L)

theorem intertwine (L : ℕ) : dicke L * small L = rotate L * dicke L := by
  ext s k
  exact congrFun (radial_project (radial k)) s

lemma small_herm (L : ℕ) : (small L)ᴴ = small L := by
  rw [small,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,rotate_herm,
    Matrix.mul_assoc]

theorem small_iso (L : ℕ) : (small L)ᴴ * small L = 1 := by
  have he : rotate L * rotate L = 1 := by
    simpa [rotate_herm] using rotate_iso L
  rw [small_herm,show small L * small L = (dicke L)ᴴ * (rotate L * dicke L) * small L from rfl,
    Matrix.mul_assoc,Matrix.mul_assoc,intertwine,← Matrix.mul_assoc (rotate L),he,
    Matrix.one_mul,dicke_iso]

end

end DFT.Lattice.Bridge.Collective
