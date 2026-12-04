/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Algebra.MvPolynomial.DividedDifference

/-!
# Computing divided differences on polynomial expressions

## Main results

* `DividedDifferenceExpr.denote_diff` verifies an executable divided difference using
  the twisted product rule. It works before and after a polynomial substitution.
* `foldr_diff_of_lowerStaircase` checks words that reduce a monomial one exponent at a time.
-/

namespace MvPolynomial

/-- Arithmetic expressions used to compute integral polynomial divided differences. -/
inductive DividedDifferenceExpr (ι : Type*) where
  | const (z : ℤ)
  | var (i : ι)
  | add (p q : DividedDifferenceExpr ι)
  | mul (p q : DividedDifferenceExpr ι)

namespace DividedDifferenceExpr

variable {ι κ : Type*}

/-- The multivariate polynomial represented by an expression. -/
noncomputable def denote : DividedDifferenceExpr ι → MvPolynomial ι ℤ
  | .const z => C z
  | .var i => X i
  | .add p q => denote p + denote q
  | .mul p q => denote p * denote q

/-- Simultaneous substitution of variable expressions. -/
def subst (f : ι → DividedDifferenceExpr κ) : DividedDifferenceExpr ι → DividedDifferenceExpr κ
  | .const z => .const z
  | .var i => f i
  | .add p q => .add (p.subst f) (q.subst f)
  | .mul p q => .mul (p.subst f) (q.subst f)

theorem denote_subst (f : ι → DividedDifferenceExpr κ) (p : DividedDifferenceExpr ι) :
    (p.subst f).denote = bind₁ (fun i => (f i).denote) p.denote := by
  induction p <;> simp [subst, denote, *]

/-- Evaluate at the origin to extract the constant term. -/
def atZero : DividedDifferenceExpr ι → ℤ
  | .const z => z
  | .var _ => 0
  | .add p q => p.atZero + q.atZero
  | .mul p q => p.atZero * q.atZero

theorem atZero_eq (p : DividedDifferenceExpr ι) : p.atZero = constantCoeff p.denote := by
  induction p <;> simp [atZero, denote, *]

/-- Divided difference using the variable differences and the twisted product rule. -/
def diff {d : ℕ} (t : Equiv.Perm.AdjacentPair d) :
    DividedDifferenceExpr (Fin d) → DividedDifferenceExpr (Fin d)
  | .const _ => .const 0
  | .var i => .const (if i = t.val.1 then 1 else if i = t.val.2 then -1 else 0)
  | .add p q => .add (diff t p) (diff t q)
  | .mul p q => .add (.mul (diff t p) q)
      (.mul (p.subst (fun k => .var (Equiv.swap t.val.1 t.val.2 k))) (diff t q))

theorem denote_diff {d : ℕ} (t : Equiv.Perm.AdjacentPair d) (p : DividedDifferenceExpr (Fin d)) :
    (diff t p).denote = adjacentDividedDifference t p.denote := by
  let s := Equiv.swap t.val.1 t.val.2
  let δ : MvPolynomial (Fin d) ℤ := X t.val.1 - X t.val.2
  have hij : t.val.1 ≠ t.val.2 := by
    have := t.property
    intro he
    rw [he] at this
    omega
  have hδ : δ ≠ 0 := sub_ne_zero.mpr (X_injective.ne hij)
  have he (r : DividedDifferenceExpr (Fin d)) :
      (r.subst (fun k => var (s k))).denote = rename s r.denote := by
    induction r <;> simp [subst, denote, *]
  apply mul_right_cancel₀ hδ
  rw [adjacentDividedDifference_mul_sub]
  change (diff t p).denote * δ = p.denote - rename s p.denote
  induction p with
  | const z => simp [diff, denote]
  | var i =>
    by_cases h : i = t.val.1
    · subst i; simp [diff, denote, s, δ]
    · by_cases h' : i = t.val.2
      · subst i; simp [diff, denote, h, s, δ]
      · simp [diff, denote, h, h', s, Equiv.swap_apply_of_ne_of_ne]
  | add p q hp hq =>
    simp only [diff, denote, add_mul, hp, hq, map_add]
    ring
  | mul p q hp hq =>
    change ((diff t p).denote * q.denote +
      (p.subst (fun k => var (s k))).denote * (diff t q).denote) * δ = _
    rw [he, add_mul, mul_right_comm _ _ δ, hp, mul_assoc, hq]
    simp only [denote, map_mul]
    ring

theorem denote_foldr_diff {d : ℕ} (word : List (Equiv.Perm.AdjacentPair d))
    (p : DividedDifferenceExpr (Fin d)) :
    (word.foldr diff p).denote = word.foldr adjacentDividedDifference p.denote := by
  induction word <;> simp [denote_diff, *]

end DividedDifferenceExpr
/-- Follow a word on a monomial when each adjacent exponent exceeds its neighbor by one.
Each such divided difference lowers the left exponent and leaves a single monomial. -/
def lowerStaircase {d : ℕ} (word : List (Equiv.Perm.AdjacentPair d)) (e : Fin d → ℕ) :
    Option (Fin d → ℕ) :=
  word.foldr (fun t next => next.bind fun a =>
    if a t.val.1 = a t.val.2 + 1 then some (Function.update a t.val.1 (a t.val.2)) else none)
    (some e)

/-- Dividing a monomial at a unit drop in its exponents lowers the left exponent. -/
theorem diff_monomial_step {d : ℕ} (t : Equiv.Perm.AdjacentPair d) (a : Fin d → ℕ)
    (ha : a t.val.1 = a t.val.2 + 1) :
    adjacentDividedDifference t (∏ k, (X k : MvPolynomial (Fin d) ℤ) ^ a k) =
      ∏ k, X k ^ (Function.update a t.val.1 (a t.val.2) k) := by
  let i := t.val.1
  let j := t.val.2
  let s := Equiv.swap i j
  let b := Function.update a i (a j)
  let m := ∏ k, (X k : MvPolynomial (Fin d) ℤ) ^ b k
  have hij : i ≠ j := by intro h; change a i = a j + 1 at ha; rw [h] at ha; omega
  have hfixed (k : Fin d) : b (s k) = b k := by
    by_cases hi : k = i
    · subst k; simp [s, b, hij.symm]
    · by_cases hj : k = j
      · subst k; simp [s, b, hij.symm]
      · simp [s, Equiv.swap_apply_of_ne_of_ne hi hj]
  have hm : rename s m = m := by
    simp only [m, map_prod, map_pow, rename_X]
    convert! Equiv.prod_comp s (fun k => (X k : MvPolynomial (Fin d) ℤ) ^ b k) using 1
    simp only [hfixed]
  have hfactor : (∏ k, (X k : MvPolynomial (Fin d) ℤ) ^ a k) = X i * m := by
    have H (k) : (X k : MvPolynomial (Fin d) ℤ) ^ a k =
        (if k = i then X k else 1) * X k ^ b k := by
      by_cases hk : k = i
      · subst k; simp [b, show a i = a j + 1 from ha, pow_succ, mul_comm]
      · simp [b, hk]
    simp only [H, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true, m]
  apply mul_right_cancel₀ (sub_ne_zero.mpr (X_injective.ne hij))
  rw [adjacentDividedDifference_mul_sub, hfactor]
  change X i * m - rename s (X i * m) = m * (X i - X j)
  rw [map_mul, rename_X, hm, show s i = j from Equiv.swap_apply_left ..]
  ring

/-- A successful exponent calculation certifies the iterated polynomial divided difference. -/
theorem foldr_diff_of_lowerStaircase {d : ℕ} (word : List (Equiv.Perm.AdjacentPair d))
    (e g : Fin d → ℕ) (h : lowerStaircase word e = some g) :
    word.foldr adjacentDividedDifference (∏ k, (X k : MvPolynomial (Fin d) ℤ) ^ e k) =
      ∏ k, X k ^ g k := by
  induction word generalizing g with
  | nil =>
    have he : e = g := Option.some.inj h
    simp [he]
  | cons t word ih =>
    change (lowerStaircase word e).bind _ = some g at h
    cases hw : lowerStaircase word e with
    | none => simp [hw] at h
    | some a =>
      simp only [hw, Option.bind_some] at h
      split at h
      next ha =>
        cases h
        rw [List.foldr_cons, ih _ hw, diff_monomial_step t a ha]
      next => contradiction

end MvPolynomial
