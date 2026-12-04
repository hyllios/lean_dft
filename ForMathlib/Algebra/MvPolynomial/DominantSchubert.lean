/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Algebra.MvPolynomial.DividedDifferenceExpr
import Mathlib.GroupTheory.Perm.Fin

/-!
# Monomial Schubert polynomials for dominant permutations

## Main results

* `exists_reducedWord_dominant` computes a Schubert polynomial when the inversion
  counts in successive rows are weakly decreasing.
-/

namespace Equiv.Perm

private def rowSet {d : ℕ} (w : Perm (Fin d)) (k : Fin d) : Finset (Fin d) :=
  Finset.univ.filter fun y => k < w.symm y ∧ y < w k

/-- The Lehmer code counts the smaller values to the right of each position. -/
def inversionDigit {d : ℕ} (w : Perm (Fin d)) (k : Fin d) : ℕ := (rowSet w k).card

private lemma mem_rowSet {d : ℕ} (w : Perm (Fin d)) (k y : Fin d) :
    y ∈ rowSet w k ↔ k < w.symm y ∧ y < w k := by simp [rowSet]

private lemma digits_of_ascent {d : ℕ} (w : Perm (Fin d)) (t : AdjacentPair d)
    (h : w t.val.1 < w t.val.2) : inversionDigit w t.val.1 ≤ inversionDigit w t.val.2 := by
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hl, hv⟩ := (mem_rowSet ..).mp hy
  have hn : w.symm y ≠ t.val.2 := by rintro he; have := w.symm_apply_eq.mp he; grind
  have := t.property
  exact (mem_rowSet ..).mpr ⟨by omega, hv.trans h⟩

private lemma digits_of_descent {d : ℕ} (w : Perm (Fin d)) (t : AdjacentPair d)
    (h : w t.val.2 < w t.val.1) : inversionDigit w t.val.2 < inversionDigit w t.val.1 := by
  have H := t.property
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro y hy
    obtain ⟨hl, hv⟩ := (mem_rowSet ..).mp hy
    exact (mem_rowSet ..).mpr ⟨by omega, hv.trans h⟩
  · intro he
    have hm : w t.val.2 ∈ rowSet w t.val.1 := (mem_rowSet ..).mpr ⟨by simpa using
      (show t.val.1 < t.val.2 by omega), h⟩
    rw [← he, mem_rowSet] at hm
    exact lt_irrefl _ hm.2

private lemma digits_swap {d : ℕ} (w : Perm (Fin d)) (t : AdjacentPair d)
    (h : w t.val.1 < w t.val.2) (he : inversionDigit w t.val.1 = inversionDigit w t.val.2) :
    inversionDigit (w * Equiv.swap t.val.1 t.val.2) =
      Function.update (inversionDigit w) t.val.1 (inversionDigit w t.val.1 + 1) := by
  let i := t.val.1
  let j := t.val.2
  let s := Equiv.swap i j
  have hadj : i.val + 1 = j.val := t.property
  have hij : i ≠ j := by omega
  have H (k y : Fin d) : y ∈ rowSet (w * s) k ↔ k < s (w.symm y) ∧ y < w (s k) := by
    rw [mem_rowSet]
    rfl
  funext k
  by_cases hi : k = i
  · subst k
    have hset : rowSet (w * s) i = insert (w i) (rowSet w j) := by
      ext y
      rw [H, Finset.mem_insert, mem_rowSet]
      simp only [s, Equiv.swap_apply_left]
      by_cases hyi : w.symm y = i
      · have hy := w.symm_apply_eq.mp hyi
        subst y
        simpa [show i < j by omega] using h
      · by_cases hyj : w.symm y = j
        · have hy := w.symm_apply_eq.mp hyj
          subst y; simp [hij.symm]
        · rw [Equiv.swap_apply_of_ne_of_ne hyi hyj]
          have hy : y ≠ w i := fun h' => hyi (w.symm_apply_eq.mpr h')
          simp only [hy, false_or]
          constructor <;> rintro ⟨hl, hv⟩ <;> exact ⟨by omega, hv⟩
    have hn : w i ∉ rowSet w j := by simp [mem_rowSet, show ¬j < i by omega]
    change (rowSet (w * s) i).card =
        Function.update (inversionDigit w) i (inversionDigit w i + 1) i
    rw [hset, Finset.card_insert_of_notMem hn, Function.update_self, he]
    rfl
  · by_cases hj : k = j
    · subst k
      have hset : rowSet (w * s) j = rowSet w i := by
        ext y
        rw [H, mem_rowSet]
        simp only [s, Equiv.swap_apply_right]
        by_cases hyi : w.symm y = i
        · rw [hyi, Equiv.swap_apply_left]; simp
        · by_cases hyj : w.symm y = j
          · have hy := w.symm_apply_eq.mp hyj
            subst y; simp [show ¬w j < w i from h.not_gt]
          · rw [Equiv.swap_apply_of_ne_of_ne hyi hyj]
            constructor <;> rintro ⟨hl, hv⟩ <;> exact ⟨by omega, hv⟩
      change (rowSet (w * s) j).card =
        Function.update (inversionDigit w) i (inversionDigit w i + 1) j
      rw [Function.update_of_ne hi, hset]
      exact he
    · have hset : rowSet (w * s) k = rowSet w k := by
        ext y
        rw [H, mem_rowSet]
        simp only [s, Equiv.swap_apply_of_ne_of_ne hi hj]
        by_cases hyi : w.symm y = i
        · rw [hyi, Equiv.swap_apply_left]; constructor <;> rintro ⟨hl, hv⟩ <;> exact ⟨by omega, hv⟩
        · by_cases hyj : w.symm y = j
          · rw [hyj, Equiv.swap_apply_right]
            constructor <;> rintro ⟨hl, hv⟩ <;> exact ⟨by omega, hv⟩
          · rw [Equiv.swap_apply_of_ne_of_ne hyi hyj]
      change (rowSet (w * s) k).card =
        Function.update (inversionDigit w) i (inversionDigit w i + 1) k
      rw [Function.update_of_ne hi, hset]
      rfl

theorem inversionDigit_eq_card {d : ℕ} (w : Perm (Fin d)) (k : Fin d) :
    inversionDigit w k = (Finset.univ.filter (fun l => k < l ∧ w l < w k)).card := by
  have he : rowSet w k = (Finset.univ.filter (fun l => k < l ∧ w l < w k)).map w.toEmbedding := by
    ext y
    rw [mem_rowSet, Finset.mem_map]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨hl, hv⟩; exact ⟨w.symm y, ⟨hl, by simpa using hv⟩, w.apply_symm_apply _⟩
    · rintro ⟨l, ⟨hl, hv⟩, rfl⟩; simpa using And.intro hl hv
  simp [inversionDigit, he]

theorem inversionCount_eq_sum_digit {d : ℕ} (w : Perm (Fin d)) :
    inversionCount w = ∑ k, inversionDigit w k := by
  simp only [inversionCount, inversionDigit_eq_card, Finset.card_filter, Fintype.sum_prod_type]

private lemma cycle_val {d : ℕ} (m k : Fin d) :
    (m.cycleRange k).val = if k < m then k.val + 1 else if k = m then 0 else k.val := by
  by_cases hk : k < m
  · simp [hk, Fin.coe_cycleRange_of_lt hk]
  · by_cases he : k = m
    · subst k; simpa using Fin.coe_cycleRange_of_le (le_refl m)
    · simp [hk, he, Fin.cycleRange_of_gt (show m < k by omega)]

theorem inversionDigit_cycleRange {d : ℕ} (m k : Fin d) :
    inversionDigit m.cycleRange k = if k < m then 1 else 0 := by
  have H (l : Fin d) : (k < l ∧ m.cycleRange l < m.cycleRange k) ↔ k < m ∧ l = m := by
    simp only [Fin.lt_def, cycle_val, Fin.ext_iff]
    split_ifs <;> omega
  rw [inversionDigit_eq_card]
  by_cases hk : k < m
  · have hs : Finset.univ.filter (fun x => x = m) = {m} := by ext; simp
    simp [H, hk, hs]
  · simp [H, hk]

open MvPolynomial

/-- A dominant permutation has a reduced expression of its complementary permutation
whose divided differences send the top polynomial to the monomial of its Lehmer code. -/
theorem exists_reducedWord_dominant {d : ℕ} (w : Perm (Fin d)) (hw : Antitone (inversionDigit w)) :
    ∃ word, IsReducedWord word (w⁻¹ * Fin.revPerm) ∧
      word.foldr adjacentDividedDifference (∏ k : Fin d, (X k : MvPolynomial (Fin d) ℤ) ^
        (d - 1 - k.val)) = ∏ k, X k ^ inversionDigit w k := by
  classical
  by_cases h : w = Fin.revPerm
  · subst w
    have hd (k : Fin d) : inversionDigit (Fin.revPerm : Perm (Fin d)) k = d - 1 - k.val := by
      have he : rowSet (Fin.revPerm : Perm (Fin d)) k = Finset.Iio k.rev := by
        ext y
        simp [mem_rowSet, Fin.revPerm, Fin.lt_rev_iff]
      rw [inversionDigit, he, Fin.card_Iio, Fin.val_rev]
      omega
    refine ⟨[], ?_, by simp [hd]⟩
    simp [IsReducedWord, inversionCount, fun (p : Fin d × Fin d) =>
      show ¬ (p.1 < p.2 ∧ p.2 < p.1) from fun h => h.1.not_gt h.2]
  · have H : ∃ t : AdjacentPair d, w t.val.1 < w t.val.2 := by
      by_contra! hno
      have ha : StrictAnti w := by
        cases d with
        | zero => intro i; exact i.elim0
        | succ d =>
          apply Fin.strictAnti_iff_succ_lt.mpr
          intro k
          exact lt_of_le_of_ne (hno ⟨(k.castSucc, k.succ), rfl⟩)
            (w.injective.ne (Fin.castSucc_lt_succ (i := k)).ne.symm)
      have hm := Fin.rev_strictAnti.comp ha
      exact h (Equiv.ext fun k => by simpa using congrArg Fin.rev (hm.apply_eq (x := k)))
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image Finset.univ
      (fun t : {t : AdjacentPair d // w t.val.1 < w t.val.2} => t.val.val.1)
      (by obtain ⟨t, ht⟩ := H; exact ⟨⟨t, ht⟩, Finset.mem_univ _⟩)
    let t := i.val
    let s := Equiv.swap t.val.1 t.val.2
    have hlt : w t.val.1 < w t.val.2 := i.property
    have ht := t.property
    have he := le_antisymm (digits_of_ascent w t hlt) (hw (show t.val.1 ≤ t.val.2 by omega))
    have hup := digits_swap w t hlt he
    change inversionDigit (w * s) = _ at hup
    have Hprev (k : Fin d) (hk : k < t.val.1) : inversionDigit w t.val.1 < inversionDigit w k := by
      let l : Fin d := ⟨t.val.1.val - 1, by omega⟩
      let prev : AdjacentPair d := ⟨(l,t.val.1), by dsimp [l]; omega⟩
      have hnot : ¬ w l < w t.val.1 := by
        intro hl
        have := hmin ⟨prev, hl⟩ (Finset.mem_univ _)
        change t.val.1 ≤ l at this
        change t.val.1.val ≤ t.val.1.val - 1 at this
        omega
      have hne : t.val.1 ≠ l := by
        intro h
        have he := congrArg Fin.val h
        change t.val.1.val = t.val.1.val - 1 at he
        omega
      exact (digits_of_descent w prev (lt_of_le_of_ne (le_of_not_gt hnot)
        (w.injective.ne hne))).trans_le
          (hw (show k ≤ l by change k.val ≤ t.val.1.val - 1; omega))
    have hanti : Antitone (inversionDigit (w * s)) := by
      rw [hup]
      intro k l hkl
      by_cases hk : k = t.val.1
      · subst k
        by_cases hl : l = t.val.1
        · subst l; exact le_rfl
        · rw [Function.update_of_ne hl, Function.update_self]
          exact (hw hkl).trans (Nat.le_succ _)
      · rw [Function.update_of_ne hk]
        by_cases hl : l = t.val.1
        · subst l; rw [Function.update_self]; exact Hprev k (lt_of_le_of_ne hkl hk)
        · rw [Function.update_of_ne hl]; exact hw hkl
    let u := w⁻¹ * Fin.revPerm
    have hu : u.symm t.val.2 < u.symm t.val.1 := by
      change (w t.val.2).rev < (w t.val.1).rev
      simpa using hlt
    have hdec := inversionCount_swap_of_lt u t hu
    have hid : (w * s)⁻¹ * Fin.revPerm = s * u := by simp [s, u, mul_assoc]
    obtain ⟨word, hr, hp⟩ := exists_reducedWord_dominant (w * s) hanti
    refine ⟨t :: word, ⟨?_, ?_⟩, ?_⟩
    · simp [hr.1, s, ← mul_assoc]
    · change word.length + 1 = inversionCount u
      rw [hr.2, hid]; exact hdec
    · rw [List.foldr_cons, hp, diff_monomial_step]
      · apply Finset.prod_congr rfl
        intro k _
        by_cases hk : k = t.val.1 <;> simp [hup, hk, he, show t.val.2 ≠ t.val.1 by omega]
      · simp [hup, he, show t.val.2 ≠ t.val.1 by omega]
termination_by inversionCount (w⁻¹ * Fin.revPerm)
decreasing_by rw [hid]; exact Nat.lt_of_succ_le hdec.le

/-- The Schubert polynomial of the cycle 0,1,...,m is the product of the first m variables. -/
theorem exists_reducedWord_column {d : ℕ} (m : Fin d) :
    ∃ word, IsReducedWord word (m.cycleRange⁻¹ * Fin.revPerm) ∧
      word.foldr adjacentDividedDifference (∏ k : Fin d, (X k : MvPolynomial (Fin d) ℤ) ^
        (d - 1 - k.val)) = ∏ k ∈ Finset.Iio m, X k := by
  obtain ⟨word, hr, hp⟩ := exists_reducedWord_dominant m.cycleRange (by
    intro k l hkl; simp only [inversionDigit_cycleRange]; split_ifs <;> omega)
  refine ⟨word, hr, hp.trans ?_⟩
  have hI : Finset.Iio m = Finset.univ.filter (fun k => k < m) := by ext; simp
  simp [inversionDigit_cycleRange, pow_ite, hI, Finset.prod_filter]

end Equiv.Perm
