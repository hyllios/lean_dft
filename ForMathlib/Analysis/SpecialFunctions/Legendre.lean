/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Associated Legendre functions (Rodrigues formula, Condon–Shortley phase)

The associated Legendre functions `P_l^m(u)` for `l : ℕ`, `m : ℤ`, `u : ℝ`, defined via Rodrigues'
formula with the Condon–Shortley phase `(-1)^m` (NIST DLMF §14.7 Eq. (14.7.14)):
for `0 ≤ k ≤ l`,
`P_l^k(u) = ((-1)^k / (2^l l!)) * (√(1 - u²))^k * d^{l+k}/du^{l+k} (u² - 1)^l`,
`P_l^{-k}(u) = (-1)^k ((l - k)! / (l + k)!) P_l^k(u)`, and `P_l^m(u) = 0` for `|m| > l`.

We also prove the classical polynomial Rodrigues identity
`((l + j)! / (l - j)!) * D^{l-j}((X² - 1)^l) = (X² - 1)^j * D^{l+j}((X² - 1)^l)`
for `0 ≤ j ≤ l`, used to match the `su(2)` lowering ladder with Rodrigues' formula.

## Main definitions

* `ForMathlib.assocLegendre`: the associated Legendre function `P_l^m(u)`.

## Main results

* `ForMathlib.assocLegendre_eq_polyDeriv`: algebraic polynomial-derivative form for `0 ≤ k ≤ l`.
* `ForMathlib.assocLegendre_rodrigues`: analytic `iteratedDeriv` form for `0 ≤ k ≤ l`.
* `ForMathlib.assocLegendre_neg`: negative-order relation
  `P_l^{-k}(u) = (-1)^k ((l - k)! / (l + k)!) P_l^k(u)`.
* `ForMathlib.assocLegendre_of_lt`: `P_l^m(u) = 0` for `|m| > l`.
* `ForMathlib.rodrigues_poly_identity`: the polynomial derivative identity relating order `l - j`
  and order `l + j` derivatives of `(X² - 1)^l`.
-/

namespace ForMathlib

open Polynomial
open scoped Nat

/-- The associated Legendre function `P_l^m(u)` with the Condon–Shortley phase `(-1)^m`
(NIST DLMF §14.7 Eq. (14.7.14)). -/
noncomputable def assocLegendre (l : ℕ) (m : ℤ) (u : ℝ) : ℝ :=
  if m.natAbs ≤ l then
    let k := m.natAbs
    let posVal :=
      ((-1 : ℝ) ^ k / ((2 : ℝ) ^ l * (Nat.factorial l : ℝ))) *
        (Real.sqrt (1 - u ^ 2)) ^ k *
        (Polynomial.derivative^[l + k] ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ l)).eval u
    if 0 ≤ m then posVal
    else (-1 : ℝ) ^ k * ((Nat.factorial (l - k) : ℝ) / (Nat.factorial (l + k) : ℝ)) * posVal
  else 0

/-- The order-zero associated Legendre function is normalized to one at the north pole. -/
theorem assocLegendre_zero_one (l : ℕ) : assocLegendre l 0 1 = 1 := by
  have fac : ((X ^ 2 - 1 : Polynomial ℝ) ^ l).map (algebraMap ℝ ℝ) =
      (X - C 1) ^ l * (X + 1) ^ l := by
    simp only [Algebra.algebraMap_self, map_id, map_one, ← mul_pow]
    ring
  have h := aeval_iterate_derivative_self _ l (1 : ℝ) fac
  norm_num [aeval_def] at h
  simp [assocLegendre, h]
  field_simp

/-- Algebraic polynomial-derivative Rodrigues form for `0 ≤ k ≤ l`. -/
theorem assocLegendre_eq_polyDeriv (l k : ℕ) (hk : k ≤ l) (u : ℝ) :
    assocLegendre l (k : ℤ) u =
      ((-1 : ℝ) ^ k / ((2 : ℝ) ^ l * (Nat.factorial l : ℝ))) *
        (Real.sqrt (1 - u ^ 2)) ^ k *
        (Polynomial.derivative^[l + k] ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ l)).eval u := by
  unfold assocLegendre
  simp [hk]

/-- The `n`-th analytic derivative of a real polynomial equals evaluation of its `n`-th formal
derivative. -/
lemma iteratedDeriv_polynomial_eval (n : ℕ) (p : Polynomial ℝ) (u : ℝ) :
    iteratedDeriv n (fun t : ℝ => p.eval t) u = (Polynomial.derivative^[n] p).eval u := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hderiv : deriv (fun t : ℝ => p.eval t) = fun t : ℝ => p.derivative.eval t := by
      funext t
      exact p.deriv
    rw [hderiv]
    exact ih p.derivative

/-- Analytic `iteratedDeriv` Rodrigues form for `0 ≤ k ≤ l` (NIST DLMF §14.7 Eq. (14.7.14)). -/
theorem assocLegendre_rodrigues (l k : ℕ) (hk : k ≤ l) (u : ℝ) :
    assocLegendre l (k : ℤ) u =
      ((-1 : ℝ) ^ k / ((2 : ℝ) ^ l * (Nat.factorial l : ℝ))) *
        (Real.sqrt (1 - u ^ 2)) ^ k *
        iteratedDeriv (l + k) (fun t : ℝ => (t ^ 2 - 1) ^ l) u := by
  rw [assocLegendre_eq_polyDeriv l k hk u]
  congr 1
  have heval : (fun t : ℝ => ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ l).eval t) =
      fun t : ℝ => (t ^ 2 - 1) ^ l := by
    funext t
    simp
  rw [← heval, iteratedDeriv_polynomial_eval]

/-- Negative-order relation `P_l^{-k}(u) = (-1)^k ((l - k)! / (l + k)!) P_l^k(u)` for
`0 ≤ k ≤ l`. -/
theorem assocLegendre_neg (l k : ℕ) (hk : k ≤ l) (u : ℝ) :
    assocLegendre l (-(k : ℤ)) u =
      (-1 : ℝ) ^ k * ((Nat.factorial (l - k) : ℝ) / (Nat.factorial (l + k) : ℝ)) *
        assocLegendre l (k : ℤ) u := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [Nat.factorial_ne_zero]
  · rw [assocLegendre_eq_polyDeriv l k hk u]
    unfold assocLegendre
    simp [hk, hkpos.ne']

/-- Vanishing outside `|m| ≤ l`. -/
theorem assocLegendre_of_lt (l : ℕ) (m : ℤ) (hm : l < m.natAbs) (u : ℝ) :
    assocLegendre l m u = 0 := by
  unfold assocLegendre
  simp [Nat.not_le.mpr hm]

/-- `a`-th formal derivative of `(X + C c)^l`. -/
private lemma iterate_derivative_X_add_C_pow (c : ℝ) (l a : ℕ) :
    Polynomial.derivative^[a] ((Polynomial.X + Polynomial.C c : Polynomial ℝ) ^ l) =
      if a ≤ l then
        Polynomial.C ((l ! : ℝ) / ((l - a)! : ℝ)) *
          (Polynomial.X + Polynomial.C c : Polynomial ℝ) ^ (l - a)
      else 0 := by
  induction a with
  | zero =>
    simp [Nat.factorial_ne_zero]
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases ha : a + 1 ≤ l
    · have ha' : a ≤ l := by omega
      simp only [ha, ha', ↓reduceIte, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_pow, derivative_add, derivative_X, derivative_C, add_zero, mul_one]
      have hsub : l - a - 1 = l - (a + 1) := by omega
      rw [hsub, ← mul_assoc, ← C_mul]
      congr 2
      have hfac : ((l - a)! : ℝ) = ((l - a : ℕ) : ℝ) * ((l - (a + 1))! : ℝ) := by
        have h1 : l - a = (l - (a + 1)) + 1 := by omega
        rw [h1, Nat.factorial_succ]
        push_cast
        ring
      have hne1 : ((l - a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne2 : ((l - (a + 1))! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfac]
      field_simp
    · by_cases ha' : a ≤ l
      · have heq : l - a = 0 := by omega
        simp [ha, ha', heq]
      · simp [ha, ha']

/-- **Rodrigues polynomial derivative identity**: for `0 ≤ j ≤ l`,
`((l + j)! / (l - j)!) * D^{l-j}((X² - 1)^l) = (X² - 1)^j * D^{l+j}((X² - 1)^l)`. -/
theorem rodrigues_poly_identity (l j : ℕ) (hj : j ≤ l) :
    Polynomial.C ((Nat.factorial (l + j) : ℝ) / (Nat.factorial (l - j) : ℝ)) *
        Polynomial.derivative^[l - j] ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ l) =
      (Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ j *
        Polynomial.derivative^[l + j] ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ l) := by
  let xm : Polynomial ℝ := Polynomial.X + Polynomial.C (-1)
  let xp : Polynomial ℝ := Polynomial.X + Polynomial.C 1
  have hfac : (Polynomial.X ^ 2 - 1 : Polynomial ℝ) = xm * xp := by
    simp only [xm, xp, map_neg, map_one]; ring
  rw [hfac, mul_pow, mul_pow, iterate_derivative_mul, iterate_derivative_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  -- On the RHS, terms with `b < j` or `b > l` vanish; reindex by `b = a + j` for `0 ≤ a ≤ l - j`.
  let e1 : ℕ ↪ ℕ := ⟨(· + j), add_left_injective j⟩
  let e2 : ℕ ↪ ℕ := ⟨(· + (l + 1)), add_left_injective (l + 1)⟩
  have hrhs :
      ∑ b ∈ Finset.range (l + j + 1),
          xm ^ j * xp ^ j *
            ((l + j).choose b •
              (derivative^[l + j - b] (xm ^ l) * derivative^[b] (xp ^ l))) =
      ∑ a ∈ Finset.range (l - j + 1),
          xm ^ j * xp ^ j *
            ((l + j).choose (a + j) •
              (derivative^[l - a] (xm ^ l) * derivative^[a + j] (xp ^ l))) := by
    have hsplit : Finset.range (l + j + 1) =
        Finset.range j ∪ (Finset.range (l - j + 1)).map e1 ∪
        (Finset.range j).map e2 := by
      ext x
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_map, e1, e2,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hx
        by_cases h1 : x < j
        · left; left; exact h1
        · by_cases h2 : x ≤ l
          · left; right; exact ⟨x - j, by omega, by omega⟩
          · right; exact ⟨x - (l + 1), by omega, by omega⟩
      · rintro ((h | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) <;> omega
    have hd1 : Disjoint (Finset.range j) ((Finset.range (l - j + 1)).map e1) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_map, e1, Function.Embedding.coeFn_mk] at hx1 hx2
      rcases hx2 with ⟨a, _, rfl⟩
      omega
    have hd2 : Disjoint (Finset.range j ∪ (Finset.range (l - j + 1)).map e1)
        ((Finset.range j).map e2) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_map, e1, e2,
        Function.Embedding.coeFn_mk] at hx1 hx2
      rcases hx2 with ⟨a, _, rfl⟩
      rcases hx1 with h | ⟨b, hb, h⟩ <;> omega
    rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1]
    have hz1 : ∑ b ∈ Finset.range j,
        xm ^ j * xp ^ j *
          ((l + j).choose b •
            (derivative^[l + j - b] (xm ^ l) * derivative^[b] (xp ^ l))) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_range] at hb
      rw [iterate_derivative_X_add_C_pow (-1) l (l + j - b), ite_eq_right (by omega)]
      simp
    have hz2 : ∑ b ∈ (Finset.range j).map e2,
        xm ^ j * xp ^ j *
          ((l + j).choose b •
            (derivative^[l + j - b] (xm ^ l) * derivative^[b] (xp ^ l))) = 0 := by
      rw [Finset.sum_map]
      refine Finset.sum_eq_zero fun a _ => ?_
      simp only [e2, Function.Embedding.coeFn_mk]
      rw [iterate_derivative_X_add_C_pow 1 l (a + (l + 1)), ite_eq_right (by omega)]
      simp
    rw [hz1, zero_add, hz2, add_zero, Finset.sum_map]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    simp only [e1, Function.Embedding.coeFn_mk, show l + j - (a + j) = l - a by omega]
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, hrhs]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  have ha1 : l - j - a ≤ l := by omega
  have ha2 : a ≤ l := by omega
  have ha3 : l - a ≤ l := by omega
  have ha4 : a + j ≤ l := by omega
  change Polynomial.C (((l + j)! : ℝ) / ((l - j)! : ℝ)) *
      ((l - j).choose a •
        (derivative^[l - j - a] (xm ^ l) * derivative^[a] (xp ^ l))) =
    xm ^ j * xp ^ j *
      ((l + j).choose (a + j) •
        (derivative^[l - a] (xm ^ l) * derivative^[a + j] (xp ^ l)))
  rw [iterate_derivative_X_add_C_pow (-1) l (l - j - a), ite_eq_left ha1,
      iterate_derivative_X_add_C_pow 1 l a, ite_eq_left ha2,
      iterate_derivative_X_add_C_pow (-1) l (l - a), ite_eq_left ha3,
      iterate_derivative_X_add_C_pow 1 l (a + j), ite_eq_left ha4]
  have he1 : l - (l - j - a) = j + a := by omega
  have he2 : l - (l - a) = a := by omega
  have he3 : j + a = a + j := by omega
  have he4 : j + (l - (a + j)) = l - a := by omega
  rw [he1, he2]
  simp only [nsmul_eq_mul, ← C_eq_natCast]
  have hpowL : xm ^ (j + a) * xp ^ (l - a) =
      xm ^ j * xp ^ j * (xm ^ a * xp ^ (l - (a + j))) := by
    rw [pow_add, ← he4, pow_add]
    ring
  have hcoeff :
      ((l + j)! : ℝ) / ((l - j)! : ℝ) * (((l - j).choose a : ℝ) *
        (((l ! : ℝ) / ((j + a)! : ℝ)) * ((l ! : ℝ) / ((l - a)! : ℝ)))) =
      ((l + j).choose (a + j) : ℝ) *
        (((l ! : ℝ) / ((a ! : ℝ))) * ((l ! : ℝ) / ((l - (a + j))! : ℝ))) := by
    have hc1 : ((l - j).choose a : ℝ) * (a ! : ℝ) * ((l - j - a)! : ℝ) = ((l - j)! : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial (show a ≤ l - j by omega)
      exact_mod_cast this
    have hc2 : ((l + j).choose (a + j) : ℝ) * ((a + j)! : ℝ) * ((l - a)! : ℝ) = ((l + j)! : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show a + j ≤ l + j by omega)
      rw [show l + j - (a + j) = l - a by omega] at h
      exact_mod_cast h
    have hsub : l - (a + j) = l - j - a := by omega
    rw [hsub, he3]
    have hne1 : ((l - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((a + j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : ((l - a)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne4 : (a ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne5 : ((l - j - a)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch1 : ((l - j).choose a : ℝ) = ((l - j)! : ℝ) / ((a ! : ℝ) * ((l - j - a)! : ℝ)) := by
      field_simp; linarith
    have hch2 : ((l + j).choose (a + j) : ℝ) =
        ((l + j)! : ℝ) / (((a + j)! : ℝ) * ((l - a)! : ℝ)) := by
      field_simp; linarith
    rw [hch1, hch2]
    field_simp
  have hL : Polynomial.C (((l + j)! : ℝ) / ((l - j)! : ℝ)) *
      (Polynomial.C (((l - j).choose a : ℕ) : ℝ) *
        (Polynomial.C ((l ! : ℝ) / ((j + a)! : ℝ)) * xm ^ (j + a) *
          (Polynomial.C ((l ! : ℝ) / ((l - a)! : ℝ)) * xp ^ (l - a)))) =
      Polynomial.C (((l + j)! : ℝ) / ((l - j)! : ℝ) * (((l - j).choose a : ℝ) *
        (((l ! : ℝ) / ((j + a)! : ℝ)) * ((l ! : ℝ) / ((l - a)! : ℝ))))) *
        (xm ^ (j + a) * xp ^ (l - a)) := by
    simp only [map_mul]; ring
  have hR : xm ^ j * xp ^ j *
      (Polynomial.C (((l + j).choose (a + j) : ℕ) : ℝ) *
        (Polynomial.C ((l ! : ℝ) / (a ! : ℝ)) * xm ^ a *
          (Polynomial.C ((l ! : ℝ) / ((l - (a + j))! : ℝ)) *
            xp ^ (l - (a + j))))) =
      Polynomial.C (((l + j).choose (a + j) : ℝ) *
        (((l ! : ℝ) / (a ! : ℝ)) * ((l ! : ℝ) / ((l - (a + j))! : ℝ)))) *
        (xm ^ j * xp ^ j * (xm ^ a * xp ^ (l - (a + j)))) := by
    simp only [map_mul]; ring
  change Polynomial.C (((l + j)! : ℝ) / ((l - j)! : ℝ)) *
      (Polynomial.C (((l - j).choose a : ℕ) : ℝ) *
        (Polynomial.C ((l ! : ℝ) / ((j + a)! : ℝ)) * xm ^ (j + a) *
          (Polynomial.C ((l ! : ℝ) / ((l - a)! : ℝ)) * xp ^ (l - a)))) =
    xm ^ j * xp ^ j *
      (Polynomial.C (((l + j).choose (a + j) : ℕ) : ℝ) *
        (Polynomial.C ((l ! : ℝ) / (a ! : ℝ)) * xm ^ a *
          (Polynomial.C ((l ! : ℝ) / ((l - (a + j))! : ℝ)) *
            xp ^ (l - (a + j)))))
  rw [hL, hR, hcoeff, hpowL]

end ForMathlib
