/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Union bounds for finite sums

## Main results

* Nonnegative weights on a finite union are bounded by the sum of the individual weights.
-/

public section

namespace Finset

variable {α ι M : Type*} [DecidableEq α] [AddCommMonoid M] [PartialOrder M]
  [IsOrderedAddMonoid M] {w : α → M}

/-- A union bound for two possibly overlapping sets. -/
lemma sum_union_le_of_nonneg (hw : ∀ a, 0 ≤ w a) (s t : Finset α) :
    ∑ a ∈ s ∪ t, w a ≤ (∑ a ∈ s, w a) + ∑ a ∈ t, w a := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun a _ => hw a)

/-- A union bound for a finite family, allowing repeated sets. -/
lemma sum_biUnion_le_of_nonneg (hw : ∀ a, 0 ≤ w a) (s : Finset ι) (t : ι → Finset α) :
    ∑ a ∈ s.biUnion t, w a ≤ ∑ i ∈ s, ∑ a ∈ t i, w a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (sum_union_le_of_nonneg hw _ _).trans (add_le_add_right ih _)

end Finset
