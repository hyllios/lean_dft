/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Embedding.Cut

/-!
# The number of bath orbitals

The squared singular values of the coupling are the occupation
variances. Rank therefore counts exactly the fractional modes
and gives a lower bound for any proposed bath factorization.

## Main results

* `Cut.bounds` confines all fragment eigenvalues to the unit interval.
* `Cut.count` counts the required bath orbitals.
* `Cut.minimum` proves minimality among exact factorizations.
-/

namespace QM.Finite.Embedding

noncomputable section
open Matrix Real

variable {F E : Type*} [Fintype F] [Fintype E] [DecidableEq F]
open scoped ComplexOrder

namespace Cut

variable (P : Cut F E)

def active (i : F) : Prop := 0 < P.occ i ∧ P.occ i < 1

def variance (i : F) := P.occ i*(1-P.occ i)

def amplitude (i : F) := √(P.variance i)

lemma variance_nonneg (i : F) : 0 ≤ P.variance i := by
  have he := (posSemidef_conjTranspose_mul_self P.partners).diag_nonneg (i := i)
  rw [P.gram,diag,diagonal_apply_eq] at he
  exact_mod_cast he

theorem bounds (i : F) : 0 ≤ P.occ i ∧ P.occ i ≤ 1 := by
  have h := P.variance_nonneg i
  unfold variance at h
  constructor <;> nlinarith [sq_nonneg (P.occ i),sq_nonneg (1-P.occ i)]

lemma variance_ne (i : F) : P.variance i ≠ 0 ↔ P.active i := by
  obtain ⟨hl,hu⟩ := P.bounds i
  rw [variance,active,mul_ne_zero_iff,sub_ne_zero]
  exact and_congr ⟨fun h => hl.lt_of_ne h.symm,fun h => h.ne'⟩
    ⟨fun h => hu.lt_of_ne h.symm,fun h => h.ne'⟩

lemma amplitude_sq (i : F) : P.amplitude i ^ 2 = P.variance i :=
  Real.sq_sqrt (P.variance_nonneg i)

lemma amplitude_ne (i : F) : P.amplitude i ≠ 0 ↔ P.active i := by
  rw [← P.variance_ne,← P.amplitude_sq]
  simp

lemma partner_rank : P.partners.rank = P.link.rank := by
  apply le_antisymm (rank_mul_le_left _ _)
  have he : P.partners*P.modesᴴ = P.link := by
    rw [partners,Matrix.mul_assoc,P.complete,Matrix.mul_one]
  exact (congrArg Matrix.rank he.symm).trans_le (rank_mul_le_left _ _)

open Classical in
theorem count : P.link.rank = Fintype.card {i // P.active i} := by
  rw [← P.partner_rank,← rank_conjTranspose_mul_self,P.gram,diag,rank_diagonal]
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight fun i => by
    rw [← P.variance_ne,variance,Complex.ofReal_ne_zero]

open Classical in
theorem minimum {B : Type*} [Fintype B] (X : Matrix E B ℂ) (Y : Matrix B F ℂ)
    (h : P.link = X * Y) : Fintype.card {i // P.active i} ≤ Fintype.card B := by
  rw [← P.count,h]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

end Cut

end

end QM.Finite.Embedding
