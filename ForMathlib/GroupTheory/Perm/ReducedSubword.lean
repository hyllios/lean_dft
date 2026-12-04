/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.GroupTheory.Perm.ReducedWord
import Mathlib.Order.Interval.Finset.Fin

/-!
# Rank comparison for subwords of reduced words

## Main results

* `subword_prefix_count` compares the ranks on every rectangle for any subsequence
  of a shortest adjacent-swap expression.
-/

namespace Equiv.Perm

/-- The permutation represented by a word of adjacent swaps, in multiplication order. -/
def wordPermutation {d : ℕ} (word : List (AdjacentPair d)) : Perm (Fin d) :=
  (word.map fun t => Equiv.swap t.val.1 t.val.2).prod

private lemma inv_step {d : ℕ} (u : Perm (Fin d)) (t : AdjacentPair d)
    (h : u.symm t.val.1 < u.symm t.val.2) :
    inversionCount (Equiv.swap t.val.1 t.val.2 * u) = inversionCount u + 1 := by
  let s := Equiv.swap t.val.1 t.val.2
  have H := inversionCount_swap_of_lt (s * u) t (by
    change u.symm (s t.val.2) < u.symm (s t.val.1)
    simpa [s] using h)
  simpa [s, ← mul_assoc] using H.symm

private lemma inv_le_length {d : ℕ} (l : List (AdjacentPair d)) :
    inversionCount (wordPermutation l) ≤ l.length := by
  induction l with
  | nil =>
    simpa [wordPermutation, inversionCount] using
      (show ∀ a b : Fin d, a < b → a ≤ b from fun _ _ h => h.le)
  | cons t l ih =>
    let u := wordPermutation l
    have hne : u.symm t.val.1 ≠ u.symm t.val.2 := u.symm.injective.ne
      (by intro h; have H := t.property; rw [h] at H; omega)
    change inversionCount (Equiv.swap t.val.1 t.val.2 * u) ≤ l.length + 1
    change inversionCount u ≤ l.length at ih
    rcases lt_or_gt_of_ne hne with h | h
    · rw [inv_step u t h]; omega
    · have := inversionCount_swap_of_lt u t h; omega

/-- Removing the first letter preserves reducedness and exposes an ascent of the inverse. -/
theorem reduced_cons_ascent {d : ℕ} {l : List (AdjacentPair d)} {t : AdjacentPair d}
    {v : Perm (Fin d)} (h : IsReducedWord (t :: l) v) :
    IsReducedWord l (wordPermutation l) ∧
      (wordPermutation l).symm t.val.1 < (wordPermutation l).symm t.val.2 := by
  let u := wordPermutation l
  have H : l.length + 1 = inversionCount (Equiv.swap t.val.1 t.val.2 * u) :=
    h.2.trans (congrArg inversionCount h.1.symm)
  have Hle := inv_le_length l
  change inversionCount u ≤ _ at Hle
  have ha : u.symm t.val.1 < u.symm t.val.2 := by
    by_contra! hle
    have hne : u.symm t.val.1 ≠ u.symm t.val.2 := u.symm.injective.ne
      (by intro e; have ht := t.property; rw [e] at ht; omega)
    have := inversionCount_swap_of_lt u t (lt_of_le_of_ne hle hne.symm)
    omega
  rw [inv_step u t ha] at H
  exact ⟨⟨rfl, Nat.succ.inj H⟩, ha⟩

private def count {d : ℕ} (u : Perm (Fin d)) (J : Fin d) (m : ℕ) :=
  ((Finset.Iic J).filter (fun k => (u k).val < m)).card

private lemma count_succ {d : ℕ} (u : Perm (Fin d)) (J i : Fin d) :
    count u J (i.val + 1) = count u J i.val + if u.symm i ≤ J then 1 else 0 := by
  unfold count
  by_cases h : u.symm i ≤ J
  · have H : (Finset.Iic J).filter (fun k => (u k).val < i.val + 1) =
        insert (u.symm i) ((Finset.Iic J).filter (fun k => (u k).val < i.val)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_insert]
      have he : k = u.symm i ↔ (u k).val = i.val := u.eq_symm_apply.trans Fin.ext_iff
      by_cases hk : k = u.symm i
      · subst k; simp [h]
      · have := he.not.mp hk; simp only [hk, false_or]; omega
    rw [H, Finset.card_insert_of_notMem (by simp), ite_eq_left h]
  · have H : (Finset.Iic J).filter (fun k => (u k).val < i.val + 1) =
        (Finset.Iic J).filter (fun k => (u k).val < i.val) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Iic]
      have he : (u k).val = i.val → ¬ k ≤ J := by
        intro he hk
        exact h ((u.eq_symm_apply.mpr (Fin.ext he)) ▸ hk)
      omega
    rw [H, ite_eq_right h, Nat.add_zero]

private lemma count_swap {d : ℕ} (u : Perm (Fin d)) (t : AdjacentPair d)
    (J : Fin d) (m : ℕ) (hm : m ≠ t.val.2.val) :
    count (Equiv.swap t.val.1 t.val.2 * u) J m = count u J m := by
  have ht := t.property
  unfold count
  congr 2
  funext k
  simp only [mul_apply, Equiv.swap_apply_def]
  split_ifs <;> grind

private lemma lift_count {d : ℕ} (u z : Perm (Fin d)) (t : AdjacentPair d) (J : Fin d)
    (ha : u.symm t.val.1 < u.symm t.val.2)
    (H₁ : count u J t.val.1.val ≤ count z J t.val.1.val)
    (H₂ : count u J (t.val.2.val + 1) ≤ count z J (t.val.2.val + 1)) :
    count (Equiv.swap t.val.1 t.val.2 * u) J t.val.2.val ≤ count z J t.val.2.val := by
  let s := Equiv.swap t.val.1 t.val.2
  have ht := t.property
  have h₁ := count_succ (s * u) J t.val.1
  have h₂ := count_succ (s * u) J t.val.2
  have h₃ := count_succ z J t.val.1
  have h₄ := count_succ z J t.val.2
  rw [ht, count_swap u t J t.val.1.val (by omega)] at h₁
  rw [count_swap u t J (t.val.2.val + 1) (by omega)] at h₂
  rw [ht] at h₃
  have e₁ : (s * u).symm t.val.1 = u.symm t.val.2 := congrArg u.symm (Equiv.swap_apply_left ..)
  have e₂ : (s * u).symm t.val.2 = u.symm t.val.1 := congrArg u.symm (Equiv.swap_apply_right ..)
  rw [e₁] at h₁
  rw [e₂] at h₂
  change count (s * u) J _ ≤ _
  by_cases hj : u.symm t.val.2 ≤ J
  · rw [ite_eq_left (ha.le.trans hj)] at h₂
    split_ifs at h₄ <;> omega
  · rw [ite_eq_right hj] at h₁
    split_ifs at h₃ <;> omega

/-- Deleting letters from a reduced expression increases the number of entries
in each northwest rectangle of the permutation matrix. -/
theorem subword_prefix_count {d : ℕ} {l q : List (AdjacentPair d)} {v : Perm (Fin d)}
    (hr : IsReducedWord l v) (hq : q.Sublist l) (J : Fin d) (m : ℕ) :
    ((Finset.Iic J).filter (fun k => (v k).val < m)).card ≤
      ((Finset.Iic J).filter (fun k => (wordPermutation q k).val < m)).card := by
  change count v J m ≤ count (wordPermutation q) J m
  induction hq generalizing v m with
  | slnil => rw [← hr.1]; rfl
  | @cons l q t hsub ih =>
    obtain ⟨hred, ha⟩ := reduced_cons_ascent hr
    rw [← hr.1]
    change count (Equiv.swap _ _ * wordPermutation q) J m ≤ _
    by_cases hm : m = t.val.2.val
    · subst m; exact lift_count _ _ t J ha (ih hred _) (ih hred _)
    · rw [count_swap _ _ _ _ hm]; exact ih hred m
  | @cons_cons l q t hsub ih =>
    obtain ⟨hred, ha⟩ := reduced_cons_ascent hr
    rw [← hr.1]
    change count (Equiv.swap _ _ * wordPermutation q) J m ≤
      count (Equiv.swap _ _ * wordPermutation l) J m
    by_cases hm : m = t.val.2.val
    · subst m
      have ht := t.property
      apply lift_count _ _ t J ha
      · rw [count_swap _ _ _ _ (by omega)]; exact ih hred _
      · rw [count_swap _ _ _ _ (by omega)]; exact ih hred _
    · rw [count_swap _ _ _ _ hm, count_swap _ _ _ _ hm]; exact ih hred m

end Equiv.Perm
