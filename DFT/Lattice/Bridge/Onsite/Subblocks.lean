/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Fluctuation

/-!
# Compressing an eight-mode projector to each physical site

The two local fluctuation matrices are the two Gram matrices of the
same intersite block. This holds for arbitrary complex intersite pairing,
spin mixing and spin polarization.

## Main results

* `local_form` identifies the spin and charge coordinates of each compression.
* `gram` expresses both fluctuation matrices by a common intersite block.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Matrix QM.ManyBody ComplexConjugate

abbrev Modes := Fin 4 ⊕ Fin 4

def slot (i j : Fin 4) : Fin 4 → Modes := ![.inl i,.inl j,.inr i,.inr j]

def moment (γ α : Mat) (i j : Fin 4) : Moment where
  p := ((γ i i).re + (γ j j).re)/2
  a := α j i
  s := ((γ i i).re - (γ j j).re)/2
  z := γ i j

variable {γ α : Mat}

theorem local_form (h : Projector γ α) {i j : Fin 4} (hn : i ≠ j) :
    (nambuMatrix γ α).submatrix (slot i j) (slot i j) = (moment γ α i j).block := by
  have hd (k) : ((γ k k).re : ℂ) = γ k k :=
    Complex.conj_eq_iff_re.mp (h.herm.apply k k)
  have he : γ j i = conj (γ i j) := (h.herm.apply j i).symm
  have ha : α i j = -α j i := h.antisymm j i
  ext u v
  fin_cases u <;> fin_cases v <;>
    norm_num [Moment.block, Moment.charge, Moment.spin, moment, nambuMatrix, slot,
      Matrix.one_apply,hn,Ne.symm hn,hd,he,ha,h.zero] <;> ring

def left := slot 0 1
def right := slot 2 3

lemma split_product (A B : Doubled) (f g : Fin 4 → Modes) :
    (A*B).submatrix f g =
      A.submatrix f left * B.submatrix left g + A.submatrix f right * B.submatrix right g := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, submatrix_apply, Fintype.sum_sum_type,
    Fin.sum_univ_four]
  unfold left right slot
  dsimp
  ring

theorem gram (h : Projector γ α) :
    ∃ B : Mat, (moment γ α 0 1).noise = B * Bᴴ ∧ (moment γ α 2 3).noise = Bᴴ * B := by
  let G := nambuMatrix γ α
  have hl : G.submatrix left left = (moment γ α 0 1).block := local_form h (by decide)
  have hr : G.submatrix right right = (moment γ α 2 3).block := local_form h (by decide)
  have hc : G.submatrix right left = (G.submatrix left right)ᴴ := by
    rw [conjTranspose_submatrix, show Gᴴ = G from h.selfadjoint.eq]
  have ha := split_product G G left left
  have hb := split_product G G right right
  rw [show G*G = G from h.idem,hl,hc] at ha
  rw [show G*G = G from h.idem,hr,hc] at hb
  exact ⟨G.submatrix left right, sub_eq_iff_eq_add'.mpr ha, sub_eq_iff_eq_add.mpr hb⟩

end

end DFT.Lattice.Bridge.Onsite
