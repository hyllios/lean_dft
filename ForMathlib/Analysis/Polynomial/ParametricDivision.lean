/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Polynomial.Piecewise
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Polynomial division with parameters

## Main results

* `Family.natDegree` and `Family.leading` allow degree drops on parameter loci.
* `Family.remainder` gives uniform finite branching for polynomial division.
-/

noncomputable section

namespace Semialgebraic

open Polynomial

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- A uniformly bounded degree and piecewise rational dependence of each coefficient. -/
structure Family (p : E → ℝ[X]) : Prop where
  bounded : ∃ n : ℕ, ∀ x, (p x).natDegree ≤ n
  coeff : ∀ i, RationalFn (fun x => (p x).coeff i)

namespace Family

variable {p q : E → ℝ[X]}

lemma congr (hp : Family p) (e : ∀ x, p x = q x) : Family q :=
  (funext e : p = q) ▸ hp

lemma const (r : ℝ[X]) : Family (fun _ : E => r) :=
  ⟨⟨r.natDegree, fun _ => le_rfl⟩, fun _ => .const _⟩

lemma scalar {a : E → ℝ} (ha : RationalFn a) : Family (fun x => C (a x)) := by
  refine ⟨⟨0, by simp⟩, fun i => ?_⟩
  by_cases h : i = 0
  · simpa [h] using ha
  · simp only [coeff_C, h, ↓reduceIte]
    exact .const _

lemma add (hp : Family p) (hq : Family q) : Family (fun x => p x + q x) := by
  obtain ⟨m, hm⟩ := hp.bounded
  obtain ⟨n, hn⟩ := hq.bounded
  refine ⟨⟨max m n, fun x => (natDegree_add_le _ _).trans (max_le_max (hm x) (hn x))⟩, ?_⟩
  intro i
  simp only [coeff_add]
  exact (hp.coeff i).add (hq.coeff i)

lemma sub (hp : Family p) (hq : Family q) : Family (fun x => p x - q x) := by
  obtain ⟨m, hm⟩ := hp.bounded
  obtain ⟨n, hn⟩ := hq.bounded
  refine ⟨⟨max m n, fun x => (natDegree_sub_le _ _).trans (max_le_max (hm x) (hn x))⟩, ?_⟩
  intro i
  simp only [coeff_sub]
  exact (hp.coeff i).sub (hq.coeff i)

lemma mul (hp : Family p) (hq : Family q) : Family (fun x => p x * q x) := by
  obtain ⟨m, hm⟩ := hp.bounded
  obtain ⟨n, hn⟩ := hq.bounded
  refine ⟨⟨m + n, fun x => natDegree_mul_le.trans (Nat.add_le_add (hm x) (hn x))⟩, ?_⟩
  intro i
  simp only [coeff_mul]
  exact RationalFn.sum _ fun j => (hp.coeff j.1).mul (hq.coeff j.2)

lemma deriv (hp : Family p) : Family (fun x => derivative (p x)) := by
  obtain ⟨m, hm⟩ := hp.bounded
  refine ⟨⟨m, fun x => (natDegree_derivative_le _).trans (by have := hm x; omega)⟩, ?_⟩
  intro i
  simp only [coeff_derivative]
  exact (hp.coeff _).mul (.const _)

lemma ite {P : E → Prop} [DecidablePred P] (hP : Formula E P)
    (hp : Family p) (hq : Family q) :
    Family (fun x => if P x then p x else q x) := by
  obtain ⟨m, hm⟩ := hp.bounded
  obtain ⟨n, hn⟩ := hq.bounded
  refine ⟨⟨max m n, fun x => ?_⟩, fun i => ?_⟩
  · split
    · exact (hm x).trans (le_max_left _ _)
    · exact (hn x).trans (le_max_right _ _)
  · exact (RationalFn.ite hP (hp.coeff i) (hq.coeff i)).congr fun x => by
      split <;> rfl

lemma natDegree (hp : Family p) : Simple (fun x => (p x).natDegree) := by
  have aux (n : ℕ) : ∃ f : E → ℕ, Simple f ∧ ∀ x, (p x).natDegree ≤ n →
      f x = (p x).natDegree := by
    induction n with
    | zero => exact ⟨_, .const 0, fun x hx => (Nat.eq_zero_of_le_zero hx).symm⟩
    | succ n ih =>
      obtain ⟨f, hf, he⟩ := ih
      refine ⟨_, Simple.ite (hp.coeff (n + 1)).eq_zero hf (.const (n + 1)), fun x hx => ?_⟩
      split
      · rename_i h
        apply he
        by_contra! hlt
        have hdeg : (p x).natDegree = n + 1 := by omega
        rw [← hdeg, coeff_natDegree, leadingCoeff_eq_zero] at h
        simp [h] at hlt
      · rename_i h
        exact le_antisymm (le_of_not_gt fun ht => h (coeff_eq_zero_of_natDegree_lt ht)) hx
  obtain ⟨n, hn⟩ := hp.bounded
  obtain ⟨f, hf, he⟩ := aux n
  exact hf.congr fun x => he _ (hn x)

lemma leading (hp : Family p) : RationalFn (fun x => (p x).leadingCoeff) :=
  hp.natDegree.rational (fun x n => (p x).coeff n) hp.coeff

lemma zero_test (hp : Family p) : Formula E (fun x => p x = 0) :=
  hp.leading.eq_zero.congr fun _ => leadingCoeff_eq_zero

lemma choose {α : Type} {f : E → α} (hf : Simple f) (k : E → α → ℝ[X])
    (hk : ∀ a, Family (fun x => k x a)) : Family (fun x => k x (f x)) := by
  unfold Simple at hf
  induction hf with
  | leaf h =>
    obtain ⟨c, rfl⟩ := h
    exact hk c
  | ite hp _ _ ih jh =>
    exact (ite hp ih jh).congr fun x => by dsimp only; split <;> rfl

private def cancelTop (a b : ℝ[X]) :=
  a - b * (C (a.leadingCoeff * b.leadingCoeff⁻¹) * X ^ (a.natDegree - b.natDegree))

private lemma cancel_family (hp : Family p) (hq : Family q) :
    Family (fun x => cancelTop (p x) (q x)) := by
  have he := hp.natDegree.map₂ hq.natDegree (· - ·)
  exact hp.sub (hq.mul ((scalar (hp.leading.mul hq.leading.inv)).mul
    (choose he (fun _ n => X ^ n) fun _ => const _)))

private lemma cancel_mod (a b : ℝ[X]) : cancelTop a b % b = a % b := by
  symm
  apply mod_eq_of_dvd_sub
  rw [cancelTop, sub_sub_cancel]
  exact dvd_mul_right _ _

private lemma cancel_lt {a b : ℝ[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : b.natDegree ≤ a.natDegree) : (cancelTop a b).degree < a.degree := by
  have hc := mul_ne_zero (leadingCoeff_ne_zero.mpr ha)
    (inv_ne_zero (leadingCoeff_ne_zero.mpr hb))
  have hr := mul_ne_zero (C_ne_zero.mpr hc)
    (pow_ne_zero (a.natDegree - b.natDegree) (X_ne_zero (R := ℝ)))
  apply degree_sub_lt_left _ ha
  · rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
    have := leadingCoeff_ne_zero.mpr hb
    field_simp
  · rw [degree_eq_natDegree ha, degree_eq_natDegree (mul_ne_zero hb hr),
      natDegree_mul hb hr, natDegree_C_mul hc, natDegree_X_pow, Nat.add_sub_of_le hd]

private lemma partial_remainder (n : ℕ) (hp : Family p) (hq : Family q) :
    ∃ r : E → ℝ[X], Family r ∧ ∀ x, (p x).degree < n → r x = p x % q x := by
  induction n generalizing p with
  | zero =>
    refine ⟨_, const 0, fun x hx => ?_⟩
    by_cases h : p x = 0
    · simp [h]
    have := (natDegree_lt_iff_degree_lt h).2 hx
    omega
  | succ n ih =>
    obtain ⟨r, hr, he⟩ := ih (cancel_family hp hq)
    have hlt : Formula E (fun x => (p x).natDegree < (q x).natDegree) :=
      (hp.natDegree.map₂ hq.natDegree Prod.mk).test (fun ab => ab.1 < ab.2)
    refine ⟨_, ite ((hp.zero_test.or hq.zero_test).or hlt) hp hr, fun x hx => ?_⟩
    split
    · rename_i h
      rcases h with (h | h) | h
      · simp [h]
      · simp [h]
      · exact ((mod_eq_self_iff (by intro hq; simp [hq] at h)).mpr (degree_lt_degree h)).symm
    · rename_i h
      push Not at h
      rw [he, cancel_mod]
      have h₁ := cancel_lt h.1.1 h.1.2 h.2
      have h₂ : (p x).natDegree ≤ n :=
        Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h.1.1).2 hx)
      exact h₁.trans_le (natDegree_le_iff_degree_le.mp h₂)

/-- Long division uses finitely many branches uniformly in the parameters, including
the total remainder convention when the divisor vanishes. -/
theorem remainder (hp : Family p) (hq : Family q) : Family (fun x => p x % q x) := by
  obtain ⟨n, hn⟩ := hp.bounded
  obtain ⟨r, hr, he⟩ := partial_remainder (n + 1) hp hq
  exact hr.congr fun x => he _ ((natDegree_le_iff_degree_le.mp (hn x)).trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)))

end Family

end Semialgebraic
