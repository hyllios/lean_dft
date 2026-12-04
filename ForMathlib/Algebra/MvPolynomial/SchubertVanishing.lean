/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Algebra.MvPolynomial.DividedDifference
import ForMathlib.GroupTheory.Perm.ReducedSubword
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Vanishing of Schubert polynomials and their divided differences

## Main results

* `X_dvd_foldr_of_lt_last_image` tracks the first column through every reduced word.
* `exists_sublist_eval_ne_zero` detects a nonzero divided difference at a permutation
  given by a subword when the evaluation points are distinct.
-/

namespace MvPolynomial
open Equiv.Perm

private lemma not_dvd_difference {d : ℕ} (i j k : Fin d) (hne : i ≠ j) :
    ¬ (X k : MvPolynomial (Fin d) ℤ) ∣ X i - X j := by
  rintro ⟨p, hp⟩
  by_cases hk : k = i
  · subst k
    have H := congrArg (eval (fun x => if x = j then (1 : ℤ) else 0)) hp
    simp [hne] at H
  · have H := congrArg (eval (fun x => if x = i then (1 : ℤ) else 0)) hp
    simp [hk, hne.symm] at H

/-- A reduced word acting on a polynomial divisible by every variable before the
last position preserves divisibility up to the image of that position. -/
theorem X_dvd_foldr_of_lt_last_image {d : ℕ} (p : MvPolynomial (Fin d) ℤ) (last : Fin d)
    (hlast : ∀ i, i ≤ last) (hp : ∀ i < last, X i ∣ p) {l : List (AdjacentPair d)}
    {v : Equiv.Perm (Fin d)} (hr : IsReducedWord l v) (k : Fin d) (hk : k < v last) :
    X k ∣ l.foldr adjacentDividedDifference p := by
  induction l generalizing v k with
  | nil => rw [← hr.1] at hk; exact hp k hk
  | cons t l ih =>
    obtain ⟨hu, ha⟩ := reduced_cons_ascent hr
    let u := wordPermutation l
    let s := Equiv.swap t.val.1 t.val.2
    have hi : u last ≠ t.val.1 := by
      intro he
      have H : u.symm t.val.1 = last := by rw [← he, Equiv.symm_apply_apply]
      change u.symm t.val.1 < u.symm t.val.2 at ha
      rw [H] at ha
      exact (hlast _).not_gt ha
    rw [← hr.1] at hk
    change k < s (u last) at hk
    have ht := t.property
    have H : k < u last ∧ s k < u last := by
      simp only [s, Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff] at hk hi ⊢
      split_ifs at * <;> omega
    let q := l.foldr adjacentDividedDifference p
    have h₁ : X k ∣ q := ih hu k H.1
    have h₂ : X k ∣ rename s q := by
      obtain ⟨f, hf⟩ := ih hu (s k) H.2
      change X k ∣ rename s (l.foldr adjacentDividedDifference p)
      rw [hf, map_mul, rename_X]
      simp [s]
    have hprod := dvd_sub h₁ h₂
    rw [← adjacentDividedDifference_mul_sub t q] at hprod
    exact (X_dvd_mul_iff.mp hprod).resolve_right (not_dvd_difference _ _ _
      (by intro he; rw [he] at ht; omega))

/-- If a divided difference does not vanish at an injective assignment, the original
polynomial does not vanish at that assignment permuted by some subword. -/
theorem exists_sublist_eval_ne_zero {d : ℕ} {S : Type*} [CommRing S] [IsDomain S]
    (f : ℤ →+* S) (p : MvPolynomial (Fin d) ℤ) (l : List (AdjacentPair d))
    (x : Fin d → S) (hx : Function.Injective x)
    (h : eval₂Hom f x (l.foldr adjacentDividedDifference p) ≠ 0) :
    ∃ q, q.Sublist l ∧ eval₂Hom f (x ∘ wordPermutation q) p ≠ 0 := by
  induction l generalizing x with
  | nil => exact ⟨[], .refl _, h⟩
  | cons t l ih =>
    let s := Equiv.swap t.val.1 t.val.2
    let P := l.foldr adjacentDividedDifference p
    by_cases H : eval₂Hom f x P = 0
    · have hne : eval₂Hom f (x ∘ s) P ≠ 0 := by
        intro hz
        have E := congrArg (eval₂Hom f x) (adjacentDividedDifference_mul_sub t P)
        simp only [map_mul, map_sub, eval₂Hom_X', eval₂Hom_rename, H] at E
        change _ * _ = 0 - eval₂Hom f (x ∘ s) P at E
        rw [hz, sub_zero] at E
        exact (mul_ne_zero h (sub_ne_zero.mpr (hx.ne
          (by intro he; have ht := t.property; rw [he] at ht; omega)))) E
      obtain ⟨q, hq, hp⟩ := ih (x ∘ s) (hx.comp s.injective) hne
      exact ⟨t :: q, hq.cons_cons t, hp⟩
    · obtain ⟨q, hq, hp⟩ := ih x hx H
      exact ⟨q, hq.cons t, hp⟩

/-- A nonzero constant coefficient stays nonzero under specialization to lines
through the origin, viewed as a univariate polynomial. -/
theorem eval_line_ne_zero {d : ℕ} (x : Fin d → ℤ) (p : MvPolynomial (Fin d) ℤ)
    (h : constantCoeff p ≠ 0) :
    eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) * Polynomial.X) p ≠ 0 := by
  intro he
  let g (i : Fin d) := Polynomial.C (x i) * Polynomial.X
  have E := congrArg (Polynomial.evalRingHom (0 : ℤ)) he
  change ((Polynomial.evalRingHom 0).comp (eval₂Hom Polynomial.C g)) p = 0 at E
  have hs : (Polynomial.evalRingHom (0 : ℤ)).comp (eval₂Hom Polynomial.C g) = constantCoeff := by
    apply ringHom_ext <;> intros <;> simp [g]
  exact h (hs ▸ E)

end MvPolynomial
