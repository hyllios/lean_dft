/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Algebra.MvPolynomial.DominantSchubert
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination

/-!
# Divided differences for the staircase shuffle

## Main results

* `foldr_pairShuffleWord` evaluates the divided differences of the product of pair sums to one.
* `isReducedWord_pairShuffle` identifies the reduced word for the orbital permutation.
-/

namespace MvPolynomial

open Equiv.Perm

private abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℤ

private def step {d : ℕ} (r : ℕ) (h : r + 1 < d) : AdjacentPair d :=
  ⟨(⟨r, by omega⟩, ⟨r + 1, h⟩), rfl⟩

private def slide {d : ℕ} (r k : ℕ) (h : r + k < d) : List (AdjacentPair d) :=
  match k with
  | 0 => []
  | k + 1 => slide (r + 1) k (by omega) ++ [step r (by omega)]

private theorem diff_eval {d : ℕ} (t : AdjacentPair d) (P : Polynomial (Poly d))
    (hf : P.map (rename (Equiv.swap t.val.1 t.val.2)).toRingHom = P) :
    adjacentDividedDifference t (P.eval (X t.val.1)) =
      (P /ₘ (Polynomial.X - Polynomial.C (X t.val.1))).eval (X t.val.2) := by
  let s := Equiv.swap t.val.1 t.val.2
  let x : Poly d := X t.val.1
  let y : Poly d := X t.val.2
  have hxy : x ≠ y := X_injective.ne (by
    intro he; have ht := t.property; rw [he] at ht; omega)
  have he := Polynomial.eval_map_apply (p := P) (rename s).toRingHom x
  change _ = rename s (P.eval x) at he
  rw [hf] at he
  have hswap : rename s x = y := by simp [s, x, y]
  change P.eval (rename s x) = _ at he
  rw [hswap] at he
  apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
  rw [adjacentDividedDifference_mul_sub]
  change P.eval x - rename s (P.eval x) = _ * (x - y)
  rw [← he]
  have H := congrArg (Polynomial.eval y)
    (Polynomial.modByMonic_add_div P (Polynomial.X - Polynomial.C x))
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at H
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X] at H
  linear_combination H

private theorem slide_eval {d : ℕ} (r k : ℕ) (h : r + k < d) (P : Polynomial (Poly d))
    (hdeg : P.natDegree ≤ k)
    (hf : ∀ t : AdjacentPair d, r ≤ t.val.1.val →
      P.map (rename (Equiv.swap t.val.1 t.val.2)).toRingHom = P) :
    (slide r k h).foldr adjacentDividedDifference (P.eval (X ⟨r, by omega⟩)) = P.coeff k := by
  induction k generalizing r P with
  | zero =>
    have he := Polynomial.eq_C_of_natDegree_le_zero hdeg
    change P.eval _ = P.coeff 0
    exact (congrArg (Polynomial.eval _) he).trans Polynomial.eval_C
  | succ k ih =>
    let t := step (d := d) r (by omega : r + 1 < d)
    let x : Poly d := X t.val.1
    let Q := P /ₘ (Polynomial.X - Polynomial.C x)
    have hq : Q.natDegree ≤ k := by
      rw [show Q.natDegree = _ from Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C x),
        Polynomial.natDegree_X_sub_C]; omega
    change ((_ ++ [t]).foldr adjacentDividedDifference (P.eval (X t.val.1))) = _
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil, diff_eval t P (hf t le_rfl)]
    change (slide (r + 1) k _).foldr adjacentDividedDifference
      (Q.eval (X (⟨r + 1, by omega⟩ : Fin d))) = _
    rw [ih (r + 1) (by omega) Q hq]
    · have he := Polynomial.coeff_divByMonic_X_sub_C_rec P x k
      change Q.coeff k = P.coeff (k + 1) + x * Q.coeff (k + 1) at he
      simpa [Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < k + 1 by omega)] using he
    · intro u hu
      have ha := u.property
      have h₁ : t.val.1 ≠ u.val.1 := by intro hh; change (⟨r, _⟩ : Fin d) = _ at hh; grind
      have h₂ : t.val.1 ≠ u.val.2 := by intro hh; change (⟨r, _⟩ : Fin d) = _ at hh; grind
      rw [show Q.map _ = _ from Polynomial.map_divByMonic _ (Polynomial.monic_X_sub_C x),
        hf u (by omega)]
      simp [Q, x, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- The first p orbitals in dimension d. -/
def orbitalPrefix (d p : ℕ) := Finset.univ.filter (fun i : Fin d => i.val < p)

/-- The product of the linear forms indexed by all pairs from the first p orbitals. -/
noncomputable def pairProduct (d p : ℕ) : Poly d :=
  ∏ s ∈ (orbitalPrefix d p).powersetCard 2, ∑ i ∈ s, X i

private lemma pairProduct_succ {d p : ℕ} (hp : p < d) :
    pairProduct d (p + 1) = pairProduct d p *
      ∏ i ∈ orbitalPrefix d p, (X (⟨p, hp⟩ : Fin d) + X i) := by
  let k : Fin d := ⟨p, hp⟩
  let A := orbitalPrefix d p
  have hk : k ∉ A := by simp [k, A, orbitalPrefix]
  have hs : orbitalPrefix d (p + 1) = insert k A := by
    ext i; simp [orbitalPrefix, A, k, Fin.ext_iff]; omega
  have hj : ∀ i ∈ A, k ≠ i := fun i hi e => hk (e ▸ hi)
  have he : (A.powersetCard 1).image (insert k) = A.image (fun i => ({k, i} : Finset _)) := by
    ext u
    simp [Finset.powersetCard_one]
  have hd : Disjoint (A.powersetCard 2) (A.image (fun i => ({k, i} : Finset _))) := by
    refine Finset.disjoint_left.mpr ?_
    rintro u hu hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact hk ((Finset.mem_powersetCard.mp hu).1 (by simp))
  have hinj : Set.InjOn (fun i => ({k, i} : Finset (Fin d))) (A : Set (Fin d)) := by
    intro i hi j hj' h
    change ({k, i} : Finset (Fin d)) = {k, j} at h
    have H : i ∈ ({k, j} : Finset _) := h ▸ (by simp : i ∈ ({k, i} : Finset _))
    simpa [(hj i hi).symm] using H
  unfold pairProduct
  rw [hs, Finset.powersetCard_succ_insert hk 1, he, Finset.prod_union hd, Finset.prod_image hinj]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp [hj i hi, k]

theorem card_orbitalPrefix {d p : ℕ} (h : p ≤ d) : (orbitalPrefix d p).card = p := by
  calc
    _ = (Finset.range p).card := Finset.card_bij (fun i _ => i.val)
      (by simp [orbitalPrefix]) (fun _ _ _ _ e => Fin.ext e) (by
        intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨⟨j, by omega⟩, by simpa [orbitalPrefix] using hj', rfl⟩)
    _ = p := Finset.card_range _

private lemma slide_pairProduct {d p : ℕ} (h : p + p < d) :
    (slide p p h).foldr adjacentDividedDifference (pairProduct d (p + 1)) = pairProduct d p := by
  let A := orbitalPrefix d p
  let F : Polynomial (Poly d) := ∏ i ∈ A, (Polynomial.X + Polynomial.C (X i))
  have hm : F.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C _)
  have hdeg : F.natDegree = p := by
    rw [show F.natDegree = _ from Polynomial.natDegree_prod_of_monic _ _
      (fun i (_ : i ∈ A) => Polynomial.monic_X_add_C (X i : Poly d))]
    simp [A, card_orbitalPrefix (show p ≤ d by omega)]
  let P := Polynomial.C (pairProduct d p) * F
  have he : pairProduct d (p + 1) = P.eval (X (⟨p, by omega⟩ : Fin d)) := by
    rw [pairProduct_succ (by omega : p < d)]
    simp [P, F, A, Polynomial.eval_prod]
  rw [he, slide_eval]
  · simp [P, Polynomial.coeff_C_mul, ← hdeg, hm.coeff_natDegree]
  · exact (Polynomial.natDegree_C_mul_le _ _).trans hdeg.le
  · intro t ht
    let s := Equiv.swap t.val.1 t.val.2
    have H (i : Fin d) (hi : i ∈ A) : s i = i := by
      have hi' : i.val < p := (Finset.mem_filter.mp hi).2
      have := t.property
      exact Equiv.swap_apply_of_ne_of_ne (by intro e; subst i; omega) (by intro e; subst i; omega)
    have hfixed : rename s (pairProduct d p) = pairProduct d p := by
      simp only [pairProduct, map_prod, map_sum, rename_X]
      refine Finset.prod_congr rfl fun c hc => Finset.sum_congr rfl fun i hi => ?_
      rw [H i ((Finset.mem_powersetCard.mp hc).1 hi)]
    change P.map (rename s).toRingHom = P
    simp only [P, Polynomial.map_mul, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, hfixed]
    congr 1
    unfold F
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [H i hi]

/-- Word moving the first p positions to the even zero-based indices, in increasing order. -/
def pairShuffleWord (d p : ℕ) (h : 2 * p ≤ d + 1) : List (AdjacentPair d) :=
  match p with
  | 0 => []
  | p + 1 => pairShuffleWord d p (by omega) ++ slide p p (by omega)

theorem foldr_pairShuffleWord {d p : ℕ} (h : 2 * p ≤ d + 1) :
    (pairShuffleWord d p h).foldr adjacentDividedDifference (pairProduct d p) = 1 := by
  induction p with
  | zero =>
    have he : (∅ : Finset (Fin d)).powersetCard 2 = ∅ := Finset.powersetCard_eq_empty.mpr (by simp)
    simp [pairShuffleWord, pairProduct, orbitalPrefix, he]
  | succ p ih =>
    rw [pairShuffleWord, List.foldr_append, slide_pairProduct, ih]

private def wordPerm {d : ℕ} (w : List (AdjacentPair d)) :=
  (w.map fun t => Equiv.swap t.val.1 t.val.2).prod

private lemma slide_val {d r k : ℕ} (h : r + k < d) (i : Fin d) :
    ((wordPerm (slide r k h)) i).val = if i.val = r then r + k
      else if r < i.val ∧ i.val ≤ r + k then i.val - 1 else i.val := by
  induction k generalizing r i with
  | zero => simp [slide, wordPerm]; split_ifs <;> omega
  | succ k ih =>
    let t := step (d := d) r (by omega : r + 1 < d)
    let s := Equiv.swap t.val.1 t.val.2
    have H : (s i).val = if i.val = r then r + 1 else if i.val = r + 1 then r else i.val := by
      simp only [s, t, step, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> rfl
    change ((wordPerm (slide (r + 1) k _ ++ [t])) i).val = _
    simp only [wordPerm, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Equiv.Perm.mul_apply]
    change ((wordPerm (slide (r + 1) k _)) (s i)).val = _
    rw [ih, H]
    split_ifs <;> omega

/-- The orbital permutation used by the odd-position test. -/
def pairShuffle (d p : ℕ) (h : 2 * p ≤ d + 1) : Equiv.Perm (Fin d) :=
  wordPerm (pairShuffleWord d p h)

theorem pairShuffle_val {d p : ℕ} (h : 2 * p ≤ d + 1) (i : Fin d) :
    (pairShuffle d p h i).val = if i.val < p then 2 * i.val else
      if i.val < 2 * p then 2*(i.val - p)+1 else i.val := by
  induction p generalizing i with
  | zero => simp [pairShuffle, pairShuffleWord, wordPerm]
  | succ p ih =>
    change (wordPerm (pairShuffleWord d p _ ++ slide p p _) i).val = _
    simp only [wordPerm, List.map_append, List.prod_append, Equiv.Perm.mul_apply]
    change (pairShuffle d p _ ((wordPerm (slide p p _)) i)).val = _
    rw [ih, slide_val]
    split_ifs <;> omega

theorem inversionCount_pairShuffle {d p : ℕ} (h : 2 * p ≤ d + 1) :
    inversionCount (pairShuffle d p h) = p.choose 2 := by
  have hdigit (k : Fin d) : inversionDigit (pairShuffle d p h) k =
      if k.val < p then k.val else 0 := by
    rw [inversionDigit_eq_card]
    have H (l : Fin d) : (k < l ∧ pairShuffle d p h l < pairShuffle d p h k) ↔
        k.val < p ∧ p ≤ l.val ∧ l.val < p + k.val := by
      simp only [Fin.lt_def, pairShuffle_val]
      split_ifs <;> omega
    by_cases hk : k.val < p
    · simp only [H, hk, true_and, ite_true]
      calc
        _ = (Finset.range k.val).card := Finset.card_bij (fun l _ => l.val - p)
          (by intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
              apply Finset.mem_range.mpr; omega)
          (by intro i hi j hj he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
              apply Fin.ext; omega)
          (by intro j hj; have := Finset.mem_range.mp hj
              exact ⟨⟨p + j, by omega⟩, by simp; omega, by simp⟩)
        _ = k.val := Finset.card_range _
    · simp [H, hk]
  rw [inversionCount_eq_sum_digit]
  simp only [hdigit]
  rw [← Finset.sum_filter]
  have he : ∑ i ∈ orbitalPrefix d p, i.val = ∑ i ∈ Finset.range p, i :=
    Finset.sum_bij (fun i _ => i.val) (by simp [orbitalPrefix]) (fun _ _ _ _ e => Fin.ext e)
      (by intro i hi; have := Finset.mem_range.mp hi
          exact ⟨⟨i, by omega⟩, by simpa [orbitalPrefix] using this, rfl⟩) (by simp)
  exact he.trans (by rw [Finset.sum_range_id, Nat.choose_two_right])

theorem isReducedWord_pairShuffle {d p : ℕ} (h : 2 * p ≤ d + 1) :
    IsReducedWord (pairShuffleWord d p h) (pairShuffle d p h) := by
  refine ⟨rfl, ?_⟩
  rw [inversionCount_pairShuffle]
  have hlen (r k : ℕ) (hr : r + k < d) : (slide r k hr).length = k := by
    induction k generalizing r with
    | zero => rfl
    | succ k ih => simp [slide, ih]
  induction p with
  | zero => rfl
  | succ p ih => simp [pairShuffleWord, ih, hlen, Nat.choose_succ_succ', Nat.add_comm]

end MvPolynomial
