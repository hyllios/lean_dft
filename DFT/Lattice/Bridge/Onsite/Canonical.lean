/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Subblocks

/-!
# Canonical changes of doubled coordinates

The particle-hole operation on a matrix transposes and exchanges
the two halves. It reverses multiplication. A canonical matrix sends
this operation to the adjoint, preserving compatible projections.

## Main results

* `Canonical.transform` transports a Nambu projector.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Matrix QM.ManyBody

def reverse (G : Doubled) : Doubled := Matrix.of fun i j => G j.swap i.swap

lemma reverse_mul (A B : Doubled) : reverse (A*B) = reverse B * reverse A := by
  ext i j
  simp only [reverse, Matrix.of_apply, Matrix.mul_apply]
  rw [← (Equiv.sumComm (Fin 4) (Fin 4)).sum_comp
    (fun k => A j.swap k * B k i.swap)]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma reverse_star (A : Doubled) : reverse Aᴴ = (reverse A)ᴴ := by
  ext i j
  rfl

lemma compatible_iff (G : Doubled) : Nambu.Compatible G ↔ G + reverse G = 1 := by
  constructor
  · intro h
    ext i j
    rw [Matrix.one_apply]
    exact h i j
  · intro h i j
    rw [← Matrix.one_apply (α := ℂ), ← h]
    rfl

structure Canonical (W : Doubled) : Prop where
  unit : W * Wᴴ = 1
  particleHole : reverse W = Wᴴ

theorem Canonical.transform {W : Doubled} (hw : Canonical W)
    {γ α : Mat} (h : Projector γ α) :
    ∃ γ' α', Projector γ' α' ∧
      nambuMatrix γ' α' = W * nambuMatrix γ α * Wᴴ := by
  let G := nambuMatrix γ α
  have hh : (W * G * Wᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      show Gᴴ = G from h.selfadjoint.eq, Matrix.mul_assoc]
  have hi : Wᴴ * W = 1 := mul_eq_one_comm.mp hw.unit
  have hp : W * G * Wᴴ * (W * G * Wᴴ) = W * G * Wᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ, hi, Matrix.one_mul, ← Matrix.mul_assoc G,
      show G * G = G from h.idem]
  have hc : Nambu.Compatible (W * G * Wᴴ) := by
    rw [compatible_iff, reverse_mul, reverse_mul, reverse_star, hw.particleHole,
      conjTranspose_conjTranspose, ← Matrix.mul_assoc W (reverse G),
      ← Matrix.add_mul, ← Matrix.mul_add, (compatible_iff G).mp h.compatible,
      Matrix.mul_one, hw.unit]
  obtain ⟨_,_,Ψ,_,hu,_,_,_,hr⟩ := Nambu.projector_iff.mpr ⟨hh,hp,hc⟩
  rw [generalizedRDM_blocks hu] at hr
  refine ⟨_,_,⟨rdm1_isHermitian _,pairingMatrix_transpose _,?_⟩,hr⟩
  rw [hr,hp]

end

end DFT.Lattice.Bridge.Onsite
