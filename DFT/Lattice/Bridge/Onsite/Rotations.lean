/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Canonical
import DFT.Lattice.Bridge.Onsite.Polarized

/-!
# Independent onsite Bogoliubov rotations

A rotation mixes the empty and doubly occupied directions while
leaving the spin polarization free. The local Nambu blocks transform
independently even in the presence of arbitrary intersite terms.

## Main results

* `rotation_canonical` proves that this is a canonical change of modes.
* `rotate_local` computes the transformation of both principal blocks.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Matrix QM.ManyBody

def rotation (c s d t : ℝ) : Doubled :=
  fromBlocks (normal c d 0) (anomalous s t 0) (anomalous s t 0) (normal c d 0)

def turn (c s : ℝ) : Mat :=
  !![c,0,0,-s; 0,c,s,0; 0,-s,c,0; s,0,0,c]

variable {c s d t : ℝ}

theorem rotation_canonical (hc : c ^ 2 + s ^ 2 = 1) (hd : d ^ 2 + t ^ 2 = 1) :
    Canonical (rotation c s d t) := by
  have hc' : (c : ℂ)^2 + (s : ℂ)^2 = 1 := by exact_mod_cast hc
  have hd' : (d : ℂ)^2 + (t : ℂ)^2 = 1 := by exact_mod_cast hd
  let C := normal c d 0
  let S := anomalous s t 0
  have hC : Cᴴ = C := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C,normal]
  have hS : Sᴴ = -S := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S,anomalous]
  have he : C*C - S*S = (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [C,S,normal,anomalous,Matrix.one_apply] <;>
      first | linear_combination hc' | linear_combination hd'
  have hf : C*S = S*C := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [C,S,normal,anomalous] <;> ring
  constructor
  · change fromBlocks C S S C * (fromBlocks C S S C)ᴴ = 1
    rw [fromBlocks_conjTranspose,hC,hS,fromBlocks_multiply,Matrix.mul_neg,Matrix.mul_neg,
      ← sub_eq_add_neg,he,hf]
    rw [add_comm (-(S*S)), ← sub_eq_add_neg (C*C) (S*S), he]
    simp
  · have hn (i j) : star (normal c d 0 i j) = normal c d 0 i j := by
      fin_cases i <;> fin_cases j <;> simp [normal]
    have hs (i j) : star (anomalous s t 0 i j) = anomalous s t 0 i j := by
      fin_cases i <;> fin_cases j <;> simp [anomalous]
    ext i j
    cases i <;> cases j <;> simp only [reverse, Matrix.of_apply, Sum.swap_inl, Sum.swap_inr,
      rotation, conjTranspose_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, hn,hs]

lemma rotation_blocks (c s d t : ℝ) :
    (rotation c s d t).submatrix left left = turn c s ∧
    (rotation c s d t).submatrix right right = turn d t ∧
    (rotation c s d t).submatrix left right = 0 ∧
    (rotation c s d t).submatrix right left = 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rotation, left, right, slot, normal, anomalous, turn]

theorem rotate_local (c s d t : ℝ) (G : Doubled) :
    let W := rotation c s d t
    (W * G * Wᴴ).submatrix left left = turn c s * G.submatrix left left * (turn c s)ᴴ ∧
    (W * G * Wᴴ).submatrix right right = turn d t * G.submatrix right right * (turn d t)ᴴ := by
  obtain ⟨hl,hr,ha,hb⟩ := rotation_blocks c s d t
  dsimp only
  constructor
  · rw [split_product, ← conjTranspose_submatrix, ← conjTranspose_submatrix,
      hl,ha,split_product,hl,ha]
    simp
  · rw [split_product, ← conjTranspose_submatrix, ← conjTranspose_submatrix,
      hr,hb,split_product _ _ right right,hr,hb]
    simp

end

end DFT.Lattice.Bridge.Onsite
