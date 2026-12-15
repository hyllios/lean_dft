/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Ring

/-!
# Power sums of finite multisets

## Main results

* `Multiset.eq_of_power_sums` recovers the multiplicities, including that of zero.
-/

namespace Multiset
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

omit [IsDomain R] [CharZero R] in
private lemma weighted {s t : Multiset R} (h : ∀ n : ℕ,
    (s.map (fun x => x ^ n)).sum = (t.map (fun x => x ^ n)).sum) (u : Finset R) (n : ℕ) :
    (s.map (fun x => x ^ n * ∏ y ∈ u, (x - y))).sum =
    (t.map (fun x => x ^ n * ∏ y ∈ u, (x - y))).sum := by
  classical
  induction u using Finset.induction_on generalizing n with
  | empty => simpa using h n
  | @insert a u ha ih =>
    have he (x : R) : x ^ n * ∏ y ∈ insert a u, (x - y) =
        x ^ (n + 1) * (∏ y ∈ u, (x - y)) - a * (x ^ n * ∏ y ∈ u, (x - y)) := by
      rw [Finset.prod_insert ha]
      ring
    simp_rw [he, sum_map_sub, sum_map_mul_left, ih]

omit [IsDomain R] [CharZero R] in
private lemma isolate [DecidableEq R] (s : Multiset R) (a : R) (u : Finset R)
    (hu : ∀ x ∈ s, x ≠ a → x ∈ u) :
    (s.map (fun x => ∏ y ∈ u, (x - y))).sum =
      (s.count a : R) * ∏ y ∈ u, (a - y) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    have hh := ih (fun z hz => hu z (mem_cons_of_mem hz))
    rw [map_cons, sum_cons, hh]
    by_cases h : x = a
    · subst x
      simp [add_mul, add_comm]
    have hz : (∏ y ∈ u, (x - y)) = 0 :=
      Finset.prod_eq_zero (hu x (mem_cons_self _ _) h) (sub_self _)
    simp [hz, Ne.symm h]

/-- Every multiplicity is determined by the power sums starting at degree zero. -/
theorem eq_of_power_sums {s t : Multiset R} (h : ∀ n : ℕ,
    (s.map (fun x => x ^ n)).sum = (t.map (fun x => x ^ n)).sum) : s = t := by
  classical
  apply Multiset.ext.mpr
  intro a
  let u := (s.toFinset ∪ t.toFinset).erase a
  have he := weighted h u 0
  simp only [pow_zero, one_mul] at he
  rw [isolate s a u (fun x hx hn => by simp [u, hx, hn]),
      isolate t a u (fun x hx hn => by simp [u, hx, hn])] at he
  have hn : (∏ y ∈ u, (a - y)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hy => sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm
  exact Nat.cast_injective (R := R) (mul_right_cancel₀ hn he)

end Multiset
