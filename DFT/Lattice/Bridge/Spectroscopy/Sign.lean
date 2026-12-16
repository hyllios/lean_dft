/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Spectroscopy.Square
import QM.Finite.Spectroscopy.Intertwiner

/-!
# Sign ambiguity of all linear density responses on the square

## Main results

* `intertwines` exchanges opposite fields by a signed permutation.
* `diagonal_response` proves equality of the retarded kernel for every
  pair of diagonal observables and all times.
-/

namespace DFT.Lattice.Bridge.Square.Spectroscopy

open DFT.Lattice.HK DFT.Lattice.TDDFT QM.Finite QM.Finite.Spectroscopy Matrix

noncomputable section

/-- Swap the two configurations absent from the ground state, reversing both signs. -/
def flip : Op :=
  !![0, 0, 0, 0, 0, -1; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; -1, 0, 0, 0, 0, 0]

lemma action (x : Vec) : flip *ᵥ x = ![-x 5, x 1, x 2, x 3, x 4, -x 0] := by
  funext i
  fin_cases i <;> simp [flip, mulVec, dotProduct, Fin.sum_univ_succ]

lemma flip_symm : flipᵀ = flip := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flip]

theorem unitary : flipᴴ * flip = 1 ∧ flip * flipᴴ = 1 := by
  have he : flipᴴ = flip := by
    ext i j
    rw [conjTranspose_apply, show flip j i = flip i j from congrArg (fun M => M i j) flip_symm]
    fin_cases i <;> fin_cases j <;> simp [flip]
  have hi : flip * flip = 1 := by
    rw [ext_iff_mulVec]
    intro x
    rw [← mulVec_mulVec, action, action, one_mulVec]
    funext i
    fin_cases i <;> simp
  rw [he]
  exact ⟨hi, hi⟩

theorem intertwines (a : ℝ) : flip * shifted a = shifted (-a) * flip := by
  rw [ext_iff_mulVec]
  intro x
  rw [← mulVec_mulVec, ← mulVec_mulVec, action, rows, rows, action]
  funext i
  fin_cases i <;> simp <;> ring

lemma fixes_diagonal (v : Vec) : flip *ᵥ (diagonal v *ᵥ ket) = diagonal v *ᵥ ket := by
  rw [action]
  funext i
  fin_cases i <;> simp [mulVec_diagonal, ket, ψsq]

lemma fixes_right (v : Vec) : flip * (diagonal v * state) = diagonal v * state := by
  rw [state, mul_vecMulVec, mul_vecMulVec, fixes_diagonal]

lemma fixes_left (v : Vec) : state * diagonal v * flip = state * diagonal v := by
  rw [state, vecMulVec_mul, vecMulVec_mul, ← mulVec_transpose, ← mulVec_transpose,
    flip_symm, diagonal_transpose, fixes_diagonal]

theorem diagonal_response (a : ℝ) (u v : Vec) (t : ℝ) :
    retardedSusceptibility (shifted a) state (diagonal u) (diagonal v) t =
    retardedSusceptibility (shifted (-a)) state (diagonal u) (diagonal v) t :=
  same_response (stationary a).1 (stationary a).2 (stationary (-a)).1
    (stationary (-a)).2 (intertwines a) (fixes_left u) (fixes_right u)
    (fixes_left v) (fixes_right v) t

theorem density_response (a : ℝ) (i j : Fin 4) (t : ℝ) :
    retardedSusceptibility (shifted a) state (site i) (site j) t =
    retardedSusceptibility (shifted (-a)) state (site i) (site j) t :=
  diagonal_response a _ _ t

end

end DFT.Lattice.Bridge.Square.Spectroscopy
