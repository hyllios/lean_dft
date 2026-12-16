/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Embedding.Core
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Occupied orbitals of the embedded determinant

For a fractional fragment mode, pair its fragment component
and its bath component with square-root weights. A filled
fragment mode has no bath tail and an empty one is discarded.

## Main results

* `Cut.orbital_gram` checks the occupied columns, including both endpoints.
* `Cut.orbital_blocks` reconstructs the embedded density matrix.
-/

namespace QM.Finite.Embedding

noncomputable section
open Matrix Real

variable {F E : Type*} [Fintype F] [Fintype E] [DecidableEq F]

namespace Cut

variable (P : Cut F E)

def leftWeight (i : F) := √(P.occ i)
def rightWeight (i : F) := √(P.vacancy i)

def left := P.modes * diag P.leftWeight
def right := P.bath * diag P.rightWeight
def filled := fromRows P.left P.right
def embedded := fromBlocks P.frag P.linkᴴ P.link P.part
def present (i : F) := if P.occ i = 0 then (0 : ℝ) else 1

lemma vacancy_nonneg (i : F) : 0 ≤ P.vacancy i := sub_nonneg.mpr (P.bounds i).2

lemma left_sq : diag P.leftWeight * diag P.leftWeight = diag P.occ := by
  rw [diag_mul]
  congr 1
  funext i
  exact Real.mul_self_sqrt (P.bounds i).1

lemma right_sq : diag P.rightWeight * diag P.rightWeight = diag P.vacancy := by
  rw [diag_mul]
  congr 1
  funext i
  exact Real.mul_self_sqrt (P.vacancy_nonneg i)

lemma mixed : diag P.rightWeight * diag P.leftWeight = diag P.amplitude := by
  rw [diag_mul]
  congr 1
  funext i
  rw [rightWeight,leftWeight,mul_comm,← Real.sqrt_mul (P.bounds i).1]
  rfl

theorem orbital_blocks : P.filled * P.filledᴴ = P.embedded := by
  have hc : P.right * P.leftᴴ = P.link := by
    rw [right,left,conjTranspose_mul,diag_star,← Matrix.mul_assoc,
      Matrix.mul_assoc P.bath,P.mixed,← P.factorization]
  have hh := congrArg Matrix.conjTranspose hc
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at hh
  rw [filled,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols,
    hc,hh,embedded,fromBlocks_inj]
  refine ⟨?_,rfl,rfl,?_⟩
  · rw [left,conjTranspose_mul,diag_star,← Matrix.mul_assoc,Matrix.mul_assoc P.modes,
      P.left_sq,← P.spectral]
  · rw [right,conjTranspose_mul,diag_star,← Matrix.mul_assoc,Matrix.mul_assoc P.bath,
      P.right_sq,part]

lemma endpoint (i : F) : P.occ i + P.mask i * P.vacancy i = P.present i := by
  obtain ⟨hl,hu⟩ := P.bounds i
  rcases hl.eq_or_lt with h|h
  · simp [present,mask,variance,← h]
  rcases hu.eq_or_lt with k|k
  · simp [present,vacancy,k]
  rw [P.mask_one (show P.active i from ⟨h,k⟩),present,ite_eq_right h.ne',vacancy]
  ring

theorem orbital_gram : P.filledᴴ * P.filled = diag P.present := by
  have hl : P.leftᴴ * P.left = diag P.occ := by
    rw [left,conjTranspose_mul,diag_star,Matrix.mul_assoc,← Matrix.mul_assoc P.modesᴴ,
      P.orth,Matrix.one_mul,P.left_sq]
  have hr : P.rightᴴ * P.right = diag P.mask * diag P.vacancy := by
    rw [right,conjTranspose_mul,diag_star,Matrix.mul_assoc,← Matrix.mul_assoc P.bathᴴ,
      P.bath_gram,← Matrix.mul_assoc,diag_comm,Matrix.mul_assoc,P.right_sq]
  rw [filled,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,
    hl,hr,diag_mul]
  ext i j
  by_cases h : i = j
  · subst j
    rw [diag,diag,diag,Matrix.add_apply,diagonal_apply_eq,diagonal_apply_eq,
      diagonal_apply_eq,← Complex.ofReal_add,P.endpoint]
  · simp [diag,h]

end Cut

end

end QM.Finite.Embedding
