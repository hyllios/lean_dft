/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination
import ForMathlib.LinearAlgebra.Matrix.SturmRecurrence

/-!
# Jacobi matrices: simple spectrum and Sturm oscillation

The polynomial argument is in `ForMathlib.LinearAlgebra.Matrix.SturmRecurrence`. This module
applies it to the matrix eigenvalue equation.

A real `n × n` matrix is a *Jacobi matrix* if it is symmetric, tridiagonal and its off-diagonal
entries are negative. Its eigenvalues are simple, every eigenvector has nonzero end entries, and
the eigenvector of the `k`-th eigenvalue (counted from below, starting at `0`) has exactly `k` sign
changes (Gantmacher–Krein).

The proof works with the polynomials `q k = det (J_[k] - X)` of the leading `k × k` blocks, defined
by their three-term recurrence (`sturmPoly`), never with determinants: an eigenvector is the
shooting solution `x k = x 0 * q k (μ) / (b 0 ⋯ b (k-1))` of the recurrence given by the rows, so
the eigenvalues are the roots of `q n`. By induction, `q (k+1)` has `k+1` simple real roots that
strictly interlace those of `q k` (intermediate value theorem), and the sequence
`q k (μ), …, q 0 (μ)` has as many sign changes as `q k` has roots below `μ`.

## Main definitions

* `Matrix.IsJacobi`: symmetric, tridiagonal, negative off-diagonal entries.

Sign changes are counted with Mathlib's `List.signVariations` of `List.ofFn x`.

## Main results

* `Matrix.IsJacobi.card_roots_charpoly`: `n` distinct eigenvalues.
* `Matrix.IsJacobi.eigenvector_unique`: every eigenspace is one-dimensional.
* `Matrix.IsJacobi.eigenvector_first_ne_zero`, `Matrix.IsJacobi.eigenvector_last_ne_zero`,
  `Matrix.IsJacobi.eigenvector_zero_interior`: the end entries of an eigenvector are nonzero, and
  its two neighbours of an interior zero have opposite signs.
* `Matrix.IsJacobi.signVariations_eigenvector` (**oscillation theorem**): an eigenvector of the
  eigenvalue `μ` has as many sign changes as there are eigenvalues below `μ`.
* `Matrix.IsJacobi.eigenvector_pos_or_neg`: a ground-state eigenvector has no zero entry and
  constant sign.
-/

open Polynomial Finset

namespace Matrix

namespace JacobiAux

/-! ### Matrices as sequences -/

variable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)

/-- The diagonal of `J` as a sequence (`0` beyond `n`). -/
def diagSeq (k : ℕ) : ℝ := if h : k < n then J ⟨k, h⟩ ⟨k, h⟩ else 0

/-- Minus the superdiagonal of `J` as a sequence (`1` beyond `n`). -/
def offSeq (k : ℕ) : ℝ := if h : k + 1 < n then -J ⟨k, by omega⟩ ⟨k + 1, h⟩ else 1

/-- The entries of `J` indexed by `ℕ` (`0` outside). -/
def ent (i m : ℕ) : ℝ := if h : i < n ∧ m < n then J ⟨i, h.1⟩ ⟨m, h.2⟩ else 0

/-- A vector indexed by `ℕ` (`0` beyond `n`). -/
def extVec (x : Fin n → ℝ) (m : ℕ) : ℝ := if h : m < n then x ⟨m, h⟩ else 0

lemma extVec_of_ge (x : Fin n → ℝ) {m : ℕ} (hm : n ≤ m) : extVec x m = 0 := by
  simp [extVec, not_lt.mpr hm]

lemma extVec_val (x : Fin n → ℝ) (i : Fin n) : extVec x i = x i := by
  simp [extVec, i.isLt]

lemma mulVec_eq_sum_range (x : Fin n → ℝ) {i : ℕ} (hi : i < n) :
    (J *ᵥ x) ⟨i, hi⟩ = ∑ m ∈ range n, ent J i m * extVec x m := by
  rw [← Fin.sum_univ_eq_sum_range (fun m => ent J i m * extVec x m)]
  simp [mulVec, dotProduct, ent, extVec, hi]

lemma sum_range_eq_of_support (g : ℕ → ℝ) (S : Finset ℕ) (h1 : ∀ m, n ≤ m → g m = 0)
    (h2 : ∀ m < n, m ∉ S → g m = 0) : ∑ m ∈ range n, g m = ∑ m ∈ S, g m := by
  classical
  have e1 : ∑ m ∈ range n, g m = ∑ m ∈ S ∪ range n, g m :=
    sum_subset subset_union_right fun m _ hm => h1 m (by simpa using hm)
  have e2 : ∑ m ∈ S, g m = ∑ m ∈ S ∪ range n, g m := by
    refine sum_subset subset_union_left fun m _ hS => ?_
    rcases lt_or_ge m n with h | h
    · exact h2 m h hS
    · exact h1 m h
  rw [e1, e2]

end JacobiAux

variable {n : ℕ}

/-- A real `n × n` matrix is a **Jacobi matrix** if it is symmetric, tridiagonal, and its
off-diagonal entries `J i (i+1)` are negative. -/
structure IsJacobi (J : Matrix (Fin n) (Fin n) ℝ) : Prop where
  isSymm : J.IsSymm
  tridiagonal : ∀ i j : Fin n, (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → J i j = 0
  superdiag_neg : ∀ i j : Fin n, (j : ℕ) = i + 1 → J i j < 0

namespace IsJacobi

open JacobiAux

variable {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsJacobi)
include hJ

lemma offSeq_pos (k : ℕ) : 0 < offSeq J k := by
  unfold offSeq
  split_ifs with h
  · exact neg_pos.mpr (hJ.superdiag_neg _ _ rfl)
  · exact one_pos

lemma offSeq_ne_zero : ∀ k, offSeq J k ≠ 0 := fun k => (hJ.offSeq_pos k).ne'

lemma symm_apply (i j : Fin n) : J j i = J i j := by
  simpa using congrFun (congrFun hJ.isSymm i) j

lemma row_zero (x : Fin n → ℝ) (h : 0 < n) :
    (J *ᵥ x) ⟨0, h⟩ = diagSeq J 0 * extVec x 0 - offSeq J 0 * extVec x 1 := by
  rw [mulVec_eq_sum_range, sum_range_eq_of_support _ {0, 1}]
  · rw [sum_pair zero_ne_one]
    by_cases h1 : 1 < n
    · simp [ent, diagSeq, offSeq, h, h1]
    · simp [ent, diagSeq, h, extVec_of_ge x (not_lt.mp h1)]
  · intro m hm; simp [extVec_of_ge x hm]
  · intro m hm hS
    simp only [mem_insert, mem_singleton, not_or] at hS
    simp only [ent, h, hm, and_self, ↓reduceDIte]
    rw [hJ.tridiagonal _ _ (Or.inl (by simp; omega)), zero_mul]

lemma row_succ (x : Fin n → ℝ) {i : ℕ} (h : i + 1 < n) :
    (J *ᵥ x) ⟨i + 1, h⟩ = -offSeq J i * extVec x i + diagSeq J (i + 1) * extVec x (i + 1) -
      offSeq J (i + 1) * extVec x (i + 2) := by
  rw [mulVec_eq_sum_range, sum_range_eq_of_support _ {i, i + 1, i + 2}]
  · rw [sum_insert (by simp), sum_pair (by omega)]
    have e1 : ent J (i + 1) i = -offSeq J i := by
      simp [ent, offSeq, h, show i < n by omega, hJ.symm_apply]
    have e2 : ent J (i + 1) (i + 1) = diagSeq J (i + 1) := by simp [ent, diagSeq, h]
    have e3 : ent J (i + 1) (i + 2) * extVec x (i + 2) =
        -offSeq J (i + 1) * extVec x (i + 2) := by
      by_cases h2 : i + 2 < n
      · simp [ent, offSeq, h, h2]
      · simp [extVec_of_ge x (not_lt.mp h2)]
    rw [e1, e2, e3]; ring
  · intro m hm; simp [extVec_of_ge x hm]
  · intro m hm hS
    simp only [mem_insert, mem_singleton, not_or] at hS
    simp only [ent, h, hm, and_self, ↓reduceDIte]
    rw [hJ.tridiagonal _ _ (by simp; omega), zero_mul]

variable {x : Fin n → ℝ} {μ : ℝ}

omit hJ in
lemma eigen_apply (hx : J *ᵥ x = μ • x) {i : ℕ} (hi : i < n) :
    (J *ᵥ x) ⟨i, hi⟩ = μ * extVec x i := by
  rw [hx]; simp [extVec, hi]

/-- An eigenvector is the shooting solution of the three-term recurrence:
`x k * (b 0 ⋯ b (k-1)) = x 0 * q k (μ)`, also for `k = n` (where `x n = 0`). -/
lemma shoot (hx : J *ᵥ x = μ • x) :
    ∀ k ≤ n, extVec x k * ∏ i ∈ range k, offSeq J i =
      extVec x 0 * (sturmPoly (diagSeq J) (offSeq J) k).eval μ
  | 0, _ => by simp
  | 1, h1 => by
    have := hJ.row_zero x (by omega)
    rw [eigen_apply hx] at this
    simp only [prod_range_one, eval_sturmPoly_one]
    linarith
  | k + 2, hk => by
    have ih1 := shoot hx k (by omega)
    have ih2 := shoot hx (k + 1) (by omega)
    have := hJ.row_succ x (i := k) (by omega)
    rw [eigen_apply hx] at this
    rw [prod_range_succ] at ih2 ⊢
    rw [prod_range_succ, eval_sturmPoly_add_two]
    set P := ∏ i ∈ range k, offSeq J i
    linear_combination (P * offSeq J k) * this - offSeq J k ^ 2 * ih1 +
      (diagSeq J (k + 1) - μ) * ih2

lemma extVec_zero_ne_zero (hx : J *ᵥ x = μ • x) (hx0 : x ≠ 0) : extVec x 0 ≠ 0 := by
  intro h0
  apply hx0
  funext i
  have := hJ.shoot hx i i.isLt.le
  rw [h0, zero_mul, extVec_val] at this
  exact (mul_eq_zero.mp this).resolve_right
    (prod_pos fun j _ => hJ.offSeq_pos j).ne'

/-- The eigenvalues are the roots of `q n`. -/
lemma exists_eigenvector_iff (μ : ℝ) :
    (∃ x ≠ 0, J *ᵥ x = μ • x) ↔ (sturmPoly (diagSeq J) (offSeq J) n).eval μ = 0 := by
  constructor
  · rintro ⟨x, hx0, hx⟩
    have := hJ.shoot hx n le_rfl
    rw [extVec_of_ge x le_rfl, zero_mul, eq_comm] at this
    exact (mul_eq_zero.mp this).resolve_left (hJ.extVec_zero_ne_zero hx hx0)
  · intro hQ
    set Q := fun k => (sturmPoly (diagSeq J) (offSeq J) k).eval μ
    set P := fun k => ∏ i ∈ range k, offSeq J i
    have hP : ∀ k, 0 < P k := fun k => prod_pos fun j _ => hJ.offSeq_pos j
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hQ
    set x : Fin n → ℝ := fun i => Q i / P i
    have hX : ∀ k ≤ n, extVec x k = Q k / P k := by
      intro k hk
      rcases hk.lt_or_eq with hk | rfl
      · simp [extVec, hk, x]
      · rw [extVec_of_ge x le_rfl]; simp [Q, hQ]
    refine ⟨x, fun h => ?_, ?_⟩
    · have := congrFun h ⟨0, hn⟩
      simp [x, Q, P] at this
    funext ⟨i, hi⟩
    rw [Pi.smul_apply, smul_eq_mul, show x ⟨i, hi⟩ = extVec x i by simp [extVec, hi]]
    rcases i with _ | i
    · rw [hJ.row_zero x hn, hX 0 (by omega), hX 1 (by omega)]
      have := hP 0
      simp only [Q, P, eval_sturmPoly_zero, eval_sturmPoly_one, prod_range_one, range_zero,
        prod_empty]
      field_simp [(hJ.offSeq_pos 0).ne']
      ring
    · rw [hJ.row_succ x hi, hX i (by omega), hX (i + 1) (by omega), hX (i + 2) (by omega)]
      simp only [Q, P, eval_sturmPoly_add_two, prod_range_succ]
      have := hP i
      have := hJ.offSeq_pos i
      have := hJ.offSeq_pos (i + 1)
      field_simp
      ring

/-- The roots of the characteristic polynomial are those of `q n`. -/
lemma roots_charpoly :
    J.charpoly.roots.toFinset = (sturmPoly (diagSeq J) (offSeq J) n).roots.toFinset := by
  ext μ
  rw [Multiset.mem_toFinset, Multiset.mem_toFinset, mem_roots J.charpoly_monic.ne_zero,
    mem_roots (sturmPoly_ne_zero _), IsRoot.def, IsRoot.def, eval_charpoly,
    ← hJ.exists_eigenvector_iff, ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  have hs : scalar (Fin n) μ *ᵥ v = μ • v := by
    funext i; simp [scalar_apply, mulVec_diagonal]
  rw [sub_mulVec, sub_eq_zero, eq_comm, hs]

/-- **Simple spectrum**: a Jacobi matrix has `n` distinct eigenvalues. -/
theorem card_roots_charpoly : J.charpoly.roots.toFinset.card = n := by
  rw [hJ.roots_charpoly, card_roots_sturmPoly hJ.offSeq_ne_zero]

/-- Every eigenspace of a Jacobi matrix is one-dimensional. -/
theorem eigenvector_unique {v w : Fin n → ℝ} (hv : J *ᵥ v = μ • v) (hw : J *ᵥ w = μ • w)
    (hv0 : v ≠ 0) : ∃ c : ℝ, w = c • v := by
  have h0 := hJ.extVec_zero_ne_zero hv hv0
  refine ⟨extVec w 0 / extVec v 0, funext fun i => ?_⟩
  have h1 := hJ.shoot hv i i.isLt.le
  have h2 := hJ.shoot hw i i.isLt.le
  rw [extVec_val] at h1 h2
  have hP : 0 < ∏ j ∈ range i, offSeq J j := prod_pos fun j _ => hJ.offSeq_pos j
  rw [Pi.smul_apply, smul_eq_mul]
  field_simp
  apply mul_right_cancel₀ hP.ne'
  linear_combination extVec v 0 * h2 - extVec w 0 * h1

/-- The first entry of an eigenvector of a Jacobi matrix is nonzero. -/
theorem eigenvector_first_ne_zero (hx : J *ᵥ x = μ • x) (hx0 : x ≠ 0) (i : Fin n)
    (hi : (i : ℕ) = 0) : x i ≠ 0 := by
  have := hJ.extVec_zero_ne_zero hx hx0
  rwa [← hi, extVec_val] at this

/-- The last entry of an eigenvector of a Jacobi matrix is nonzero. -/
theorem eigenvector_last_ne_zero (hx : J *ᵥ x = μ • x) (hx0 : x ≠ 0) (i : Fin n)
    (hi : (i : ℕ) + 1 = n) : x i ≠ 0 := by
  have hQ := (hJ.exists_eigenvector_iff μ).mp ⟨x, hx0, hx⟩
  have hQ1 : (sturmPoly (diagSeq J) (offSeq J) ((i : ℕ) + 1)).eval μ = 0 := by convert hQ
  have hQ' := eval_ne_zero_of_succ hJ.offSeq_ne_zero hQ1
  have h := hJ.shoot hx i i.isLt.le
  rw [extVec_val] at h
  intro hxi
  rw [hxi, zero_mul, eq_comm] at h
  exact (mul_ne_zero (hJ.extVec_zero_ne_zero hx hx0) hQ') h

/-- At an interior zero of an eigenvector of a Jacobi matrix, the two neighbours have opposite
signs. -/
theorem eigenvector_zero_interior (hx : J *ᵥ x = μ • x) (hx0 : x ≠ 0) (i j k : Fin n)
    (hj : (j : ℕ) + 1 = i) (hk : (k : ℕ) = i + 1) (h : x i = 0) : x j * x k < 0 := by
  obtain ⟨m, hm⟩ : ∃ m, (j : ℕ) = m := ⟨_, rfl⟩
  have hX0 := hJ.extVec_zero_ne_zero hx hx0
  have hi : extVec x (m + 1) = 0 := by rw [← hm, hj, extVec_val, h]
  have hP : ∀ l, 0 < ∏ j ∈ range l, offSeq J j := fun l => prod_pos fun j _ => hJ.offSeq_pos j
  have hQ1 : (sturmPoly (diagSeq J) (offSeq J) (m + 1)).eval μ = 0 := by
    have := hJ.shoot hx (m + 1) (by omega)
    rw [hi, zero_mul, eq_comm] at this
    exact (mul_eq_zero.mp this).resolve_left hX0
  have hQ2 := eval_ne_zero_of_pred hJ.offSeq_ne_zero hQ1
  have hX2 : extVec x (m + 2) ≠ 0 := by
    intro h2
    have := hJ.shoot hx (m + 2) (by omega)
    rw [h2, zero_mul, eq_comm] at this
    exact mul_ne_zero hX0 hQ2 this
  have hrow := hJ.row_succ x (i := m) (by omega)
  rw [eigen_apply hx, hi] at hrow
  have ej : x j = extVec x m := by rw [← hm, extVec_val]
  have ek : x k = extVec x (m + 2) := by rw [show m + 2 = (k : ℕ) by omega, extVec_val]
  rw [ej, ek]
  have hb0 := hJ.offSeq_pos m
  have hb1 := hJ.offSeq_pos (m + 1)
  have hsq := mul_self_pos.mpr hX2
  have e : offSeq J m * (extVec x m * extVec x (m + 2)) =
      -(offSeq J (m + 1) * (extVec x (m + 2) * extVec x (m + 2))) := by
    linear_combination extVec x (m + 2) * hrow
  nlinarith


/-- Reversing the order of the basis keeps a Jacobi matrix Jacobi. -/
lemma submatrix_rev : (J.submatrix Fin.rev Fin.rev).IsJacobi where
  isSymm := hJ.isSymm.submatrix _
  tridiagonal i j h := by
    have := i.isLt; have := j.isLt
    exact hJ.tridiagonal _ _ (by simp only [Fin.val_rev]; omega)
  superdiag_neg i j h := by
    have := i.isLt; have := j.isLt
    rw [submatrix_apply, ← hJ.symm_apply]
    exact hJ.superdiag_neg _ _ (by simp only [Fin.val_rev]; omega)

lemma signVariations_eigenvector_aux (hx : J *ᵥ x = μ • x) (hx0 : x ≠ 0)
    (hpos : ∀ i : Fin n, (i : ℕ) + 1 = n → 0 < x i) :
    (List.ofFn x).signVariations = (J.charpoly.roots.toFinset.filter (· < μ)).card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · exact absurd (Subsingleton.elim _ _) hx0
    · exact ⟨m, rfl⟩
  set J' := J.submatrix Fin.rev Fin.rev
  have hJ' : J'.IsJacobi := hJ.submatrix_rev
  set x' : Fin (m + 1) → ℝ := x ∘ Fin.rev
  have hx' : J' *ᵥ x' = μ • x' := by
    have := submatrix_mulVec_equiv J x' Fin.rev Fin.revPerm
    have e : x' ∘ Fin.revPerm.symm = x := by
      funext i; simp [x', Fin.revPerm_symm]
    rw [e, hx] at this
    exact this
  have hx'0 : x' ≠ 0 := fun h => hx0 (funext fun i => by
    simpa [x'] using congrFun h (Fin.rev i))
  have hc : J'.charpoly = J.charpoly := by
    have := charpoly_reindex Fin.revPerm J
    rw [reindex_apply, Fin.revPerm_symm] at this
    exact this
  set a' := diagSeq J'
  set b' := offSeq J'
  rw [← hc, hJ'.roots_charpoly]
  have hQ := (hJ'.exists_eigenvector_iff μ).mp ⟨x', hx'0, hx'⟩
  change _ = numBelow a' b' (m + 1) μ
  rw [numBelow_of_root_succ hJ'.offSeq_ne_zero hQ, ← signVariations_sturmList hJ'.offSeq_ne_zero]
  apply List.signVariations_congr
  rw [sturmList, List.map_ofFn, List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  have hi := i.isLt
  have h := hJ'.shoot hx' (m - i) (by omega)
  have e1 : extVec x' (m - i) = x i := by
    simp only [extVec, show m - (i : ℕ) < m + 1 by omega, ↓reduceDIte, x', Function.comp_apply]
    congr 1
    ext
    simp only [Fin.val_rev]
    omega
  have e0 : 0 < extVec x' 0 := by
    simp only [extVec, show 0 < m + 1 by omega, ↓reduceDIte]
    exact hpos _ (by simp)
  have hP : 0 < ∏ j ∈ range (m - i), offSeq J' j := prod_pos fun j _ => hJ'.offSeq_pos j
  rw [e1] at h
  have : x i = (extVec x' 0 / ∏ j ∈ range (m - i), offSeq J' j) *
      (sturmPoly a' b' (m - i)).eval μ := by
    field_simp
    linear_combination h
  rw [this, sign_mul, sign_pos (div_pos e0 hP), one_mul]

/-- **Oscillation theorem** (Gantmacher–Krein): an eigenvector of a Jacobi matrix for the
eigenvalue `μ` has exactly as many sign changes as there are eigenvalues below `μ`. -/
theorem signVariations_eigenvector (hx : J *ᵥ x = μ • x) (hx0 : x ≠ 0) :
    (List.ofFn x).signVariations = (J.charpoly.roots.toFinset.filter (· < μ)).card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · exact absurd (Subsingleton.elim _ _) hx0
    · exact ⟨m, rfl⟩
  have hl := hJ.eigenvector_last_ne_zero hx hx0 (Fin.last m) (by simp)
  rcases lt_or_gt_of_ne hl with hneg | hpos
  · have hx' : J *ᵥ (-x) = μ • (-x) := by rw [mulVec_neg, hx, smul_neg]
    have h := hJ.signVariations_eigenvector_aux hx' (neg_ne_zero.mpr hx0) fun i hi => by
      have : i = Fin.last m := Fin.ext (by simp; omega)
      subst this; simpa using hneg
    have e : List.ofFn (-x) = (List.ofFn x).map (fun t => -t) := by
      rw [List.map_ofFn]; rfl
    rw [← h, e, List.signVariations_map_of_sign_eq_neg (fun t => Left.sign_neg t)]
  · exact hJ.signVariations_eigenvector_aux hx hx0 fun i hi => by
      have : i = Fin.last m := Fin.ext (by simp; omega)
      subst this; exact hpos

/-- **Ground state**: an eigenvector for the lowest eigenvalue of a Jacobi matrix has no zero entry
and constant sign. -/
theorem eigenvector_pos_or_neg (hx : J *ᵥ x = μ • x) (hx0 : x ≠ 0)
    (hμ : ∀ ν ∈ J.charpoly.roots, μ ≤ ν) : (∀ i, 0 < x i) ∨ ∀ i, x i < 0 := by
  set a := diagSeq J
  set b := offSeq J
  have hb : ∀ k, b k ≠ 0 := hJ.offSeq_ne_zero
  have hN : numBelow a b n μ = 0 := by
    rw [numBelow, ← hJ.roots_charpoly, card_eq_zero, filter_eq_empty_iff]
    intro ν hν
    exact not_lt.mpr (hμ ν (Multiset.mem_toFinset.mp hν))
  have hQ : ∀ k < n, 0 < (sturmPoly a b k).eval μ := by
    intro k hk
    have hk0 : numBelow a b k μ = 0 := by
      have := numBelow_mono (a := a) hb μ hk.le; omega
    have hne : (sturmPoly a b k).eval μ ≠ 0 := by
      intro h0
      have h1 := numBelow_of_root hb h0
      have := numBelow_mono (a := a) hb μ (show k + 1 ≤ n by omega)
      omega
    simpa [hk0] using sign_eval hb hne
  have hX0 := hJ.extVec_zero_ne_zero hx hx0
  have key : ∀ i : Fin n, x i = (extVec x 0 / ∏ j ∈ range i, b j) * (sturmPoly a b i).eval μ := by
    intro i
    have h := hJ.shoot hx i i.isLt.le
    rw [extVec_val] at h
    have hP : 0 < ∏ j ∈ range i, b j := prod_pos fun j _ => hJ.offSeq_pos j
    field_simp
    linear_combination h
  rcases lt_or_gt_of_ne hX0 with h0 | h0
  · refine Or.inr fun i => ?_
    rw [key]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos h0 (prod_pos fun j _ => hJ.offSeq_pos j))
      (hQ i i.isLt)
  · refine Or.inl fun i => ?_
    rw [key]
    exact mul_pos (div_pos h0 (prod_pos fun j _ => hJ.offSeq_pos j)) (hQ i i.isLt)

end IsJacobi

end Matrix
