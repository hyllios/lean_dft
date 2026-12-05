/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Klyachko.SevenOrbitalGeneric

/-!
# Klyachko's inequalities for three fermions in seven orbitals

For each of the four inequalities the flag is the span of four orbitals on which the state
has no three-particle amplitude. Its echelon basis is written as polynomials in the
amplitudes. The four Schubert conditions become linear equations, or a skew form on an
odd-dimensional space, so the witnesses are cross products and Pfaffians. The generic
machinery extends them through degenerate states.

## Main results

* `klyachko_seven_inequalities` proves the four inequalities for every pure state with
  ordered natural occupations.
-/

namespace QM.ManyBody.Klyachko.SevenOrbital

open MvPolynomial

/-- A permutation given by its list of values. -/
noncomputable def listPerm (f : Fin 7 → Fin 7) (h : Function.Bijective f) : Equiv.Perm (Fin 7) :=
  Equiv.ofBijective f h

section Rows

variable {R : Type*} [CommRing R]

/-- A standard basis vector of the orbital space. -/
def unit (i : Fin 7) : Fin 7 → R := Pi.single i 1

lemma comp_unit {S : Type*} [CommRing S] (f : R →+* S) (i : Fin 7) :
    f ∘ (unit i : Fin 7 → R) = unit i := comp_single f i

/-- The kernel vector of three linear forms in four variables. -/
def cross4 (a b c : Fin 4 → R) : Fin 4 → R := ![
  a 1 * (b 2 * c 3 - b 3 * c 2) - a 2 * (b 1 * c 3 - b 3 * c 1) + a 3 * (b 1 * c 2 - b 2 * c 1),
  -(a 0 * (b 2 * c 3 - b 3 * c 2) - a 2 * (b 0 * c 3 - b 3 * c 0) + a 3 * (b 0 * c 2 - b 2 * c 0)),
  a 0 * (b 1 * c 3 - b 3 * c 1) - a 1 * (b 0 * c 3 - b 3 * c 0) + a 3 * (b 0 * c 1 - b 1 * c 0),
  -(a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0))]

lemma cross4_dot_left (a b c : Fin 4 → R) : ∑ m, cross4 a b c m * a m = 0 := by
  simp [cross4, Fin.sum_univ_succ]; ring

lemma cross4_dot_mid (a b c : Fin 4 → R) : ∑ m, cross4 a b c m * b m = 0 := by
  simp [cross4, Fin.sum_univ_succ]; ring

lemma cross4_dot_right (a b c : Fin 4 → R) : ∑ m, cross4 a b c m * c m = 0 := by
  simp [cross4, Fin.sum_univ_succ]; ring

lemma map_cross4 {S : Type*} [CommRing S] (f : R →+* S) (a b c : Fin 4 → R) :
    f ∘ cross4 a b c = cross4 (f ∘ a) (f ∘ b) (f ∘ c) := by
  funext m
  fin_cases m <;> simp [cross4]

end Rows

/-! ### The first inequality `n₀ + n₁ + n₃ + n₆ ≤ 2` -/

section First

variable {R : Type*} [CommRing R] (x : Fin 35 → R)

/-- The orbital in the span of orbitals 2 and 3 completing the first two to an
annihilated plane. -/
def firstU : Fin 7 → R :=
  evaluate x (unit 0) (unit 1) (unit 3) • unit 2 - evaluate x (unit 0) (unit 1) (unit 2) • unit 3

/-- Columns of the last echelon row. -/
def firstCols : Fin 4 → Fin 7 := ![3, 4, 5, 6]

/-- The three linear equations for the last row. -/
def firstEq (t : Fin 3) (m : Fin 4) : R :=
  evaluate x (![unit 0, unit 0, unit 1] t) (![unit 1, firstU x, firstU x] t) (unit (firstCols m))

/-- The last row, solving the three equations. -/
def firstW : Fin 7 → R :=
  ∑ m, cross4 (firstEq x 0) (firstEq x 1) (firstEq x 2) m • unit (firstCols m)

/-- Echelon rows for the first inequality. -/
def firstRows : Fin 4 → Fin 7 → R := ![unit 0, unit 1, firstU x, firstW x]

lemma firstRows_map {S : Type*} [CommRing S] (f : R →+* S) (k : Fin 4) :
    f ∘ firstRows x k = firstRows (f ∘ x) k := by
  have hu : f ∘ firstU x = firstU (f ∘ x) := by
    simp only [firstU, comp_sub, comp_smul, map_evaluate, comp_unit]
  have he (t : Fin 3) : f ∘ firstEq x t = firstEq (f ∘ x) t := by
    funext m
    fin_cases t <;> simp [firstEq, map_evaluate, comp_unit, hu]
  fin_cases k
  · exact comp_unit f 0
  · exact comp_unit f 1
  · exact hu
  · change f ∘ firstW x = firstW (f ∘ x)
    simp only [firstW, comp_sum, comp_smul, comp_unit]
    congr 1; funext m
    rw [← Function.comp_apply (f := f), map_cross4, he, he, he]

lemma first_vanish : evaluate x (unit 0) (unit 1) (firstU x) = 0 ∧
    evaluate x (unit 0) (unit 1) (firstW x) = 0 ∧
    evaluate x (unit 0) (firstU x) (firstW x) = 0 ∧
    evaluate x (unit 1) (firstU x) (firstW x) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [firstU, evaluate_sub_right, evaluate_smul_right]; ring
  · simp only [firstW, evaluate_sum_right, evaluate_smul_right]
    exact cross4_dot_left _ _ _
  · simp only [firstW, evaluate_sum_right, evaluate_smul_right]
    exact cross4_dot_mid _ _ _
  · simp only [firstW, evaluate_sum_right, evaluate_smul_right]
    exact cross4_dot_right _ _ _

end First

/-- The Grassmannian permutation of the first test. -/
noncomputable def firstPerm : Equiv.Perm (Fin 7) := listPerm ![0, 1, 3, 6, 2, 4, 5] (by decide)

/-- An integer amplitude vector at which all pivots of the first construction are nonzero. -/
def firstSample : Fin 35 → ℤ :=
  ![2, 2, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    -1, 0, 0, 0, 0, 0]

set_option maxRecDepth 10000 in
private lemma first_pivots (k : Fin 4) :
    firstRows firstSample k (firstPerm (Fin.castLE (by norm_num) k)) ≠ 0 := by
  have h : ∀ k : Fin 4, firstRows firstSample k (![0, 1, 3, 6] k) ≠ 0 := by decide
  fin_cases k <;> simp only [firstPerm, listPerm] <;> exact h _

theorem hasSchubertFlag_first (ψ : Fock 7) : HasSchubertFlag ψ tripleOrder firstPerm 4 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := first_vanish (X : Fin 35 → MvPolynomial (Fin 35) ℂ)
  let f := Int.castRingHom ℂ
  refine hasSchubertFlag_of_polynomial_rows firstPerm (firstRows X) ?_ h₀ h₁ h₂ h₃
    ⟨f ∘ firstSample, ?_⟩ ψ
  · intro k j hj
    fin_cases k <;> fin_cases j <;> simp [firstPerm, listPerm] at hj <;>
      simp [firstRows, firstU, unit]
  · intro k
    have hX : (eval (f ∘ firstSample) : MvPolynomial (Fin 35) ℂ →+* ℂ) ∘ X = f ∘ firstSample := by
      funext j; simp
    have e (j : Fin 7) :
        eval (f ∘ firstSample) (firstRows X k j) = f (firstRows firstSample k j) := by
      have h := congrFun (firstRows_map X (eval (f ∘ firstSample)) k) j
      have h' := congrFun (firstRows_map firstSample f k) j
      rw [hX] at h
      simp only [Function.comp_apply] at h h'
      rw [h, h']
    rw [e]
    exact (Int.cast_ne_zero).mpr (first_pivots k)

/-- The first Klyachko inequality at filling $(3,7)$. -/
theorem first_le_two {ψ : Fock 7} (hψ : IsNState 3 ψ) {n : Fin 7 → ℝ}
    (hd : rdm1 ψ = Matrix.diagonal fun i => (n i : ℂ)) (hn : Antitone n) :
    n 0 + n 1 + n 3 + n 6 ≤ 2 := by
  simpa [firstPerm, listPerm] using sum_le_two_of_flag (hasSchubertFlag_first ψ) hψ hd hn

/-! ### The second inequality `n₀ + n₁ + n₄ + n₅ ≤ 2` -/

section Second

variable {R : Type*} [CommRing R] (x : Fin 35 → R)

/-- The linear form `z ↦ ψ(e₀, e₁, z)` on a basis vector. -/
def secondAlpha (j : Fin 7) : R := evaluate x (unit 0) (unit 1) (unit j)

/-- A basis of the kernel of `secondAlpha` in the span of orbitals 2 to 5. -/
def secondK (m : Fin 3) : Fin 7 → R :=
  secondAlpha x (![3, 4, 5] m) • unit 2 - secondAlpha x 2 • unit (![3, 4, 5] m)

/-- A kernel vector of the skew form `ψ(e₀, ·, ·)` on that kernel. -/
def secondC : Fin 7 → R :=
  evaluate x (unit 0) (secondK x 1) (secondK x 2) • secondK x 0 +
    evaluate x (unit 0) (secondK x 2) (secondK x 0) • secondK x 1 +
    evaluate x (unit 0) (secondK x 0) (secondK x 1) • secondK x 2

/-- The vector of the plane `⟨k₀, k₁⟩` orthogonal to `secondC` for `ψ(e₁, ·, ·)`. -/
def secondD : Fin 7 → R :=
  evaluate x (unit 1) (secondC x) (secondK x 1) • secondK x 0 -
    evaluate x (unit 1) (secondC x) (secondK x 0) • secondK x 1

/-- Echelon rows for the second inequality. -/
def secondRows : Fin 4 → Fin 7 → R := ![unit 0, unit 1, secondD x, secondC x]

lemma secondRows_map {S : Type*} [CommRing S] (f : R →+* S) (k : Fin 4) :
    f ∘ secondRows x k = secondRows (f ∘ x) k := by
  have hk (m : Fin 3) : f ∘ secondK x m = secondK (f ∘ x) m := by
    simp only [secondK, secondAlpha, comp_sub, comp_smul, map_evaluate, comp_unit]
  have hc : f ∘ secondC x = secondC (f ∘ x) := by
    simp only [secondC, comp_add, comp_smul, map_evaluate, comp_unit, hk]
  fin_cases k
  · exact comp_unit f 0
  · exact comp_unit f 1
  · change f ∘ secondD x = secondD (f ∘ x)
    simp only [secondD, comp_sub, comp_smul, map_evaluate, comp_unit, hk, hc]
  · exact hc

lemma second_vanish : evaluate x (unit 0) (unit 1) (secondD x) = 0 ∧
    evaluate x (unit 0) (unit 1) (secondC x) = 0 ∧
    evaluate x (unit 0) (secondD x) (secondC x) = 0 ∧
    evaluate x (unit 1) (secondD x) (secondC x) = 0 := by
  have hk (m : Fin 3) : evaluate x (unit 0) (unit 1) (secondK x m) = 0 := by
    simp only [secondK, secondAlpha, evaluate_sub_right, evaluate_smul_right]; ring
  have hc : evaluate x (unit 0) (unit 1) (secondC x) = 0 := by
    simp only [secondC, evaluate_add_right, evaluate_smul_right, hk]; ring
  refine ⟨?_, hc, ?_, ?_⟩
  · simp only [secondD, evaluate_sub_right, evaluate_smul_right, hk]; ring
  · set k₀ := secondK x 0
    set k₁ := secondK x 1
    set k₂ := secondK x 2
    have s₁ := evaluate_swap_right x (unit 0) k₁ k₀
    have s₂ := evaluate_swap_right x (unit 0) k₂ k₀
    have s₃ := evaluate_swap_right x (unit 0) k₂ k₁
    have z₀ := evaluate_self_right x (unit 0) k₀
    have z₁ := evaluate_self_right x (unit 0) k₁
    simp only [secondD, secondC, evaluate_sub_mid, evaluate_smul_mid, evaluate_add_right,
      evaluate_smul_right]
    rw [z₀, z₁, s₁, s₂, s₃]
    ring
  · have s₀ := evaluate_swap_right x (unit 1) (secondC x) (secondK x 0)
    have s₁ := evaluate_swap_right x (unit 1) (secondC x) (secondK x 1)
    simp only [secondD, evaluate_sub_mid, evaluate_smul_mid]
    rw [s₀, s₁]
    ring

end Second

/-- The Grassmannian permutation of the second test. -/
noncomputable def secondPerm : Equiv.Perm (Fin 7) := listPerm ![0, 1, 4, 5, 2, 3, 6] (by decide)

/-- An integer amplitude vector at which all pivots of the second construction are nonzero. -/
def secondSample : Fin 35 → ℤ := fun j =>
  if j = 0 ∨ j = 3 ∨ j = 10 ∨ j = 16 then 2 else if j = 5 then 1 else 0

set_option maxRecDepth 10000 in
private lemma second_pivots (k : Fin 4) :
    secondRows secondSample k (secondPerm (Fin.castLE (by norm_num) k)) ≠ 0 := by
  have h : ∀ k : Fin 4, secondRows secondSample k (![0, 1, 4, 5] k) ≠ 0 := by decide
  fin_cases k <;> simp only [secondPerm, listPerm] <;> exact h _

theorem hasSchubertFlag_second (ψ : Fock 7) : HasSchubertFlag ψ tripleOrder secondPerm 4 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := second_vanish (X : Fin 35 → MvPolynomial (Fin 35) ℂ)
  let f := Int.castRingHom ℂ
  refine hasSchubertFlag_of_polynomial_rows secondPerm (secondRows X) ?_ h₀ h₁ h₂ h₃
    ⟨f ∘ secondSample, ?_⟩ ψ
  · intro k j hj
    fin_cases k <;> fin_cases j <;> simp [secondPerm, listPerm] at hj <;>
      simp [secondRows, secondD, secondC, secondK, unit]
  · intro k
    have hX : (eval (f ∘ secondSample) : MvPolynomial (Fin 35) ℂ →+* ℂ) ∘ X =
        f ∘ secondSample := by
      funext j; simp
    have e (j : Fin 7) :
        eval (f ∘ secondSample) (secondRows X k j) = f (secondRows secondSample k j) := by
      have h := congrFun (secondRows_map X (eval (f ∘ secondSample)) k) j
      have h' := congrFun (secondRows_map secondSample f k) j
      rw [hX] at h
      simp only [Function.comp_apply] at h h'
      rw [h, h']
    rw [e]
    exact (Int.cast_ne_zero).mpr (second_pivots k)

/-- The second Klyachko inequality at filling $(3,7)$. -/
theorem second_le_two {ψ : Fock 7} (hψ : IsNState 3 ψ) {n : Fin 7 → ℝ}
    (hd : rdm1 ψ = Matrix.diagonal fun i => (n i : ℂ)) (hn : Antitone n) :
    n 0 + n 1 + n 4 + n 5 ≤ 2 := by
  simpa [secondPerm, listPerm] using sum_le_two_of_flag (hasSchubertFlag_second ψ) hψ hd hn

/-! ### The third inequality `n₁ + n₂ + n₃ + n₄ ≤ 2` -/

section Third

variable {R : Type*} [CommRing R] (x : Fin 35 → R)

/-- A hyperplane of the first five orbitals on which the state vanishes, as a kernel vector
of the dual skew matrix. Its entries are Pfaffians. -/
def thirdF : Fin 5 → R := ![
  x 0 * x 10 - x 1 * x 7 + x 2 * x 4,
  x 0 * x 16 - x 1 * x 13 + x 3 * x 4,
  x 0 * x 19 - x 2 * x 13 + x 3 * x 7,
  x 1 * x 19 - x 2 * x 16 + x 3 * x 10,
  x 4 * x 19 - x 7 * x 16 + x 10 * x 13]

/-- Echelon rows for the third inequality. -/
def thirdRows (k : Fin 4) : Fin 7 → R :=
  thirdF x k.succ • unit 0 - thirdF x 0 • unit (Fin.castLE (by norm_num) k.succ)

lemma thirdRows_map {S : Type*} [CommRing S] (f : R →+* S) (k : Fin 4) :
    f ∘ thirdRows x k = thirdRows (f ∘ x) k := by
  have hf (i : Fin 5) : f (thirdF x i) = thirdF (f ∘ x) i := by
    fin_cases i <;> simp [thirdF]
  simp only [thirdRows, comp_sub, comp_smul, comp_unit, hf]

lemma third_vanish : evaluate x (thirdRows x 0) (thirdRows x 1) (thirdRows x 2) = 0 ∧
    evaluate x (thirdRows x 0) (thirdRows x 1) (thirdRows x 3) = 0 ∧
    evaluate x (thirdRows x 0) (thirdRows x 2) (thirdRows x 3) = 0 ∧
    evaluate x (thirdRows x 1) (thirdRows x 2) (thirdRows x 3) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [thirdRows, thirdF, evaluate, Fin.sum_univ_succ, modes, unit, Pi.single_apply] <;> ring

end Third

/-- The Grassmannian permutation of the third test. -/
noncomputable def thirdPerm : Equiv.Perm (Fin 7) := listPerm ![1, 2, 3, 4, 0, 5, 6] (by decide)

/-- An integer amplitude vector at which all pivots of the third construction are nonzero. -/
def thirdSample : Fin 35 → ℤ := fun j => if j = 2 then 1 else if j = 4 then -1 else 0

set_option maxRecDepth 10000 in
private lemma third_pivots (k : Fin 4) :
    thirdRows thirdSample k (thirdPerm (Fin.castLE (by norm_num) k)) ≠ 0 := by
  have h : ∀ k : Fin 4, thirdRows thirdSample k (![1, 2, 3, 4] k) ≠ 0 := by decide
  fin_cases k <;> simp only [thirdPerm, listPerm] <;> exact h _

theorem hasSchubertFlag_third (ψ : Fock 7) : HasSchubertFlag ψ tripleOrder thirdPerm 4 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := third_vanish (X : Fin 35 → MvPolynomial (Fin 35) ℂ)
  let f := Int.castRingHom ℂ
  refine hasSchubertFlag_of_polynomial_rows thirdPerm (thirdRows X) ?_ h₀ h₁ h₂ h₃
    ⟨f ∘ thirdSample, ?_⟩ ψ
  · intro k j hj
    fin_cases k <;> fin_cases j <;> simp [thirdPerm, listPerm] at hj <;>
      simp [thirdRows, unit]
  · intro k
    have hX : (eval (f ∘ thirdSample) : MvPolynomial (Fin 35) ℂ →+* ℂ) ∘ X =
        f ∘ thirdSample := by
      funext j; simp
    have e (j : Fin 7) :
        eval (f ∘ thirdSample) (thirdRows X k j) = f (thirdRows thirdSample k j) := by
      have h := congrFun (thirdRows_map X (eval (f ∘ thirdSample)) k) j
      have h' := congrFun (thirdRows_map thirdSample f k) j
      rw [hX] at h
      simp only [Function.comp_apply] at h h'
      rw [h, h']
    rw [e]
    exact (Int.cast_ne_zero).mpr (third_pivots k)

/-- The third Klyachko inequality at filling $(3,7)$. -/
theorem third_le_two {ψ : Fock 7} (hψ : IsNState 3 ψ) {n : Fin 7 → ℝ}
    (hd : rdm1 ψ = Matrix.diagonal fun i => (n i : ℂ)) (hn : Antitone n) :
    n 1 + n 2 + n 3 + n 4 ≤ 2 := by
  simpa [thirdPerm, listPerm] using sum_le_two_of_flag (hasSchubertFlag_third ψ) hψ hd hn


/-! ### The fourth inequality `n₀ + n₂ + n₃ + n₅ ≤ 2` -/

section Fourth

variable {R : Type*} [CommRing R] (x : Fin 35 → R)

/-- The kernel vector of the skew form `ψ(e₀, ·, ·)` on orbitals 1 to 3. -/
def fourthC : Fin 7 → R :=
  evaluate x (unit 0) (unit 2) (unit 3) • unit 1 - evaluate x (unit 0) (unit 1) (unit 3) • unit 2 +
    evaluate x (unit 0) (unit 1) (unit 2) • unit 3

/-- Columns used for the last echelon row. -/
def fourthCols : Fin 3 → Fin 7 := ![2, 4, 5]

/-- The form `ψ(e₀, c, ·)` on the three columns. -/
def fourthR (j : Fin 3) : R := evaluate x (unit 0) (fourthC x) (unit (fourthCols j))

/-- The forms `ψ(e₀, e₁, ·)`, `ψ(e₀, e₂, ·)`, `ψ(e₁, c, ·)` and `ψ(e₂, c, ·)`. -/
def fourthU (t : Fin 4) (j : Fin 3) : R :=
  evaluate x (![unit 0, unit 0, unit 1, unit 2] t) (![unit 1, unit 2, fourthC x, fourthC x] t)
    (unit (fourthCols j))

/-- The determinant of the three forms along `p e₁ + q e₂` is `p (A p + B q)`. -/
def fourthA : R :=
  -fourthR x 1 * (fourthU x 0 0 * fourthU x 2 2 - fourthU x 0 2 * fourthU x 2 0) +
    fourthR x 2 * (fourthU x 0 0 * fourthU x 2 1 - fourthU x 0 1 * fourthU x 2 0)

/-- See `fourthA`. -/
def fourthB : R :=
  -fourthR x 1 * (fourthU x 0 0 * fourthU x 3 2 - fourthU x 1 2 * fourthU x 2 0) +
    fourthR x 2 * (fourthU x 0 0 * fourthU x 3 1 - fourthU x 1 1 * fourthU x 2 0)

/-- The orbital in the span of orbitals 1 and 2 at the root `(B, -A)`. -/
def fourthX : Fin 7 → R := fourthB x • unit 1 - fourthA x • unit 2

/-- The form `ψ(e₀, x, ·)` on the three columns. -/
def fourthS (j : Fin 3) : R := evaluate x (unit 0) (fourthX x) (unit (fourthCols j))

/-- The last echelon row, the cross product of the two forms through `e₀`. -/
def fourthT : Fin 7 → R :=
  (fourthR x 1 * fourthS x 2 - fourthR x 2 * fourthS x 1) • unit 2 +
    (fourthR x 2 * fourthS x 0 - fourthR x 0 * fourthS x 2) • unit 4 +
    (fourthR x 0 * fourthS x 1 - fourthR x 1 * fourthS x 0) • unit 5

/-- Echelon rows for the fourth inequality. -/
def fourthRows : Fin 4 → Fin 7 → R := ![unit 0, fourthX x, fourthC x, fourthT x]

lemma fourthRows_map {S : Type*} [CommRing S] (f : R →+* S) (k : Fin 4) :
    f ∘ fourthRows x k = fourthRows (f ∘ x) k := by
  have hc : f ∘ fourthC x = fourthC (f ∘ x) := by
    simp only [fourthC, comp_add, comp_sub, comp_smul, map_evaluate, comp_unit]
  have hr (j) : f (fourthR x j) = fourthR (f ∘ x) j := by
    simp only [fourthR, map_evaluate, comp_unit, hc]
  have hu (t j) : f (fourthU x t j) = fourthU (f ∘ x) t j := by
    fin_cases t <;> simp [fourthU, map_evaluate, comp_unit, hc]
  have hx : f ∘ fourthX x = fourthX (f ∘ x) := by
    simp only [fourthX, fourthA, fourthB, comp_sub, comp_smul, comp_unit, map_add, map_sub,
      map_mul, map_neg, hr, hu]
  have hs (j) : f (fourthS x j) = fourthS (f ∘ x) j := by
    simp only [fourthS, map_evaluate, comp_unit, hx]
  fin_cases k
  · exact comp_unit f 0
  · exact hx
  · exact hc
  · change f ∘ fourthT x = fourthT (f ∘ x)
    simp only [fourthT, comp_add, comp_smul, comp_unit, map_sub, map_mul, hr, hs]

lemma fourth_vanish : evaluate x (unit 0) (fourthX x) (fourthC x) = 0 ∧
    evaluate x (unit 0) (fourthX x) (fourthT x) = 0 ∧
    evaluate x (unit 0) (fourthC x) (fourthT x) = 0 ∧
    evaluate x (fourthX x) (fourthC x) (fourthT x) = 0 := by
  have c₁ : evaluate x (unit 0) (unit 1) (fourthC x) = 0 := by
    simp only [fourthC, evaluate_add_right, evaluate_sub_right, evaluate_smul_right,
      evaluate_self_right]
    ring
  have c₂ : evaluate x (unit 0) (unit 2) (fourthC x) = 0 := by
    have s := evaluate_swap_right x (unit 0) (unit 2) (unit 1)
    simp only [fourthC, evaluate_add_right, evaluate_sub_right, evaluate_smul_right,
      evaluate_self_right]
    rw [s]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [fourthX, evaluate_sub_mid, evaluate_smul_mid, c₁, c₂]; ring
  · simp only [fourthT, evaluate_add_right, evaluate_smul_right]
    change _ * fourthS x 0 + _ * fourthS x 1 + _ * fourthS x 2 = 0
    ring
  · simp only [fourthT, evaluate_add_right, evaluate_smul_right]
    change _ * fourthR x 0 + _ * fourthR x 1 + _ * fourthR x 2 = 0
    ring
  · -- Linear expansions of the three forms along `x = B e₁ - A e₂`.
    have hs (j : Fin 3) : fourthS x j = fourthB x * fourthU x 0 j - fourthA x * fourthU x 1 j := by
      simp only [fourthS, fourthX, evaluate_sub_mid, evaluate_smul_mid]; rfl
    have hv (j : Fin 3) : evaluate x (fourthX x) (fourthC x) (unit (fourthCols j)) =
        fourthB x * fourthU x 2 j - fourthA x * fourthU x 3 j := by
      simp only [fourthX, evaluate_sub_left, evaluate_smul_left]; rfl
    -- Three vanishing entries in the first column.
    have r₀ : fourthR x 0 = 0 := by
      have s := evaluate_swap_right x (unit 0) (unit 3) (unit 2)
      simp only [fourthR, fourthCols, fourthC, Matrix.cons_val_zero, evaluate_add_mid,
        evaluate_sub_mid, evaluate_smul_mid, evaluate_self_right]
      rw [s]
      ring
    have u₀ : fourthU x 1 0 = 0 := evaluate_self_right x (unit 0) (unit 2)
    have v₀ : fourthU x 3 0 = 0 := evaluate_self_outer x (unit 2) (fourthC x)
    simp only [fourthT, evaluate_add_right, evaluate_smul_right]
    rw [show evaluate x (fourthX x) (fourthC x) (unit 2) = _ from hv 0,
      show evaluate x (fourthX x) (fourthC x) (unit 4) = _ from hv 1,
      show evaluate x (fourthX x) (fourthC x) (unit 5) = _ from hv 2, hs 0, hs 1, hs 2, r₀, u₀, v₀]
    simp only [fourthA, fourthB]
    ring

end Fourth

/-- The Grassmannian permutation of the fourth test. -/
noncomputable def fourthPerm : Equiv.Perm (Fin 7) := listPerm ![0, 2, 3, 5, 1, 4, 6] (by decide)

/-- An integer amplitude vector at which all pivots of the fourth construction are nonzero. -/
def fourthSample : Fin 35 → ℤ := fun j =>
  if j = 3 ∨ j = 10 then 2 else if j = 0 ∨ j = 2 ∨ j = 5 ∨ j = 16 ∨ j = 18 ∨ j = 19 then 1 else 0

set_option maxRecDepth 10000 in
private lemma fourth_pivots (k : Fin 4) :
    fourthRows fourthSample k (fourthPerm (Fin.castLE (by norm_num) k)) ≠ 0 := by
  have h : ∀ k : Fin 4, fourthRows fourthSample k (![0, 2, 3, 5] k) ≠ 0 := by decide
  fin_cases k <;> simp only [fourthPerm, listPerm] <;> exact h _

theorem hasSchubertFlag_fourth (ψ : Fock 7) : HasSchubertFlag ψ tripleOrder fourthPerm 4 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := fourth_vanish (X : Fin 35 → MvPolynomial (Fin 35) ℂ)
  let f := Int.castRingHom ℂ
  refine hasSchubertFlag_of_polynomial_rows fourthPerm (fourthRows X) ?_ h₀ h₁ h₂ h₃
    ⟨f ∘ fourthSample, ?_⟩ ψ
  · intro k j hj
    fin_cases k <;> fin_cases j <;> simp [fourthPerm, listPerm] at hj <;>
      simp [fourthRows, fourthX, fourthC, fourthT, unit]
  · intro k
    have hX : (eval (f ∘ fourthSample) : MvPolynomial (Fin 35) ℂ →+* ℂ) ∘ X =
        f ∘ fourthSample := by
      funext j; simp
    have e (j : Fin 7) :
        eval (f ∘ fourthSample) (fourthRows X k j) = f (fourthRows fourthSample k j) := by
      have h := congrFun (fourthRows_map X (eval (f ∘ fourthSample)) k) j
      have h' := congrFun (fourthRows_map fourthSample f k) j
      rw [hX] at h
      simp only [Function.comp_apply] at h h'
      rw [h, h']
    rw [e]
    exact (Int.cast_ne_zero).mpr (fourth_pivots k)

/-- The fourth Klyachko inequality at filling $(3,7)$. -/
theorem fourth_le_two {ψ : Fock 7} (hψ : IsNState 3 ψ) {n : Fin 7 → ℝ}
    (hd : rdm1 ψ = Matrix.diagonal fun i => (n i : ℂ)) (hn : Antitone n) :
    n 0 + n 2 + n 3 + n 5 ≤ 2 := by
  simpa [fourthPerm, listPerm] using sum_le_two_of_flag (hasSchubertFlag_fourth ψ) hψ hd hn

/-- Klyachko's four inequalities for every pure three-fermion state in seven orbitals,
in its natural-orbital basis with decreasing occupations. -/
theorem klyachko_seven_inequalities {ψ : Fock 7} (hψ : IsNState 3 ψ) {n : Fin 7 → ℝ}
    (hd : rdm1 ψ = Matrix.diagonal fun i => (n i : ℂ)) (hn : Antitone n) :
    n 0 + n 1 + n 3 + n 6 ≤ 2 ∧ n 0 + n 1 + n 4 + n 5 ≤ 2 ∧
      n 1 + n 2 + n 3 + n 4 ≤ 2 ∧ n 0 + n 2 + n 3 + n 5 ≤ 2 :=
  ⟨first_le_two hψ hd hn, second_le_two hψ hd hn, third_le_two hψ hd hn,
    fourth_le_two hψ hd hn⟩


end QM.ManyBody.Klyachko.SevenOrbital
