/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Complex.Basic

/-!
# Determinant maximization for noncrossing bipartite chords

Place two color classes at distinct positions in a circular order and cut the order
at any gap. Orienting entries by the resulting linear order makes all nonzero terms
of each minor agree in sign. A Vandermonde product records the change of sign when
the rows of a matching are permuted.

## Main results

* `Matrix.norm_det_le_orderSigning` bounds the determinant for arbitrary complex phases.
-/

namespace Matrix
open Finset

/-- Two disjoint edges do not cross when both endpoints of the second lie on the
same side of the first chord. Positions are read from a fixed cut of the circle. -/
def NoncrossingSupport {m n : Type*} (x : m → ℝ) (y : n → ℝ) (B : Matrix m n ℂ) : Prop :=
  ∀ i i' j j', i ≠ i' → j ≠ j' → B i j ≠ 0 → B i' j' ≠ 0 →
    (x i' ∈ Set.Ioo (min (x i) (y j)) (max (x i) (y j)) ↔
      y j' ∈ Set.Ioo (min (x i) (y j)) (max (x i) (y j)))

/-- Restricting to a minor preserves the same noncrossing chord order. -/
theorem NoncrossingSupport.submatrix {m n u v : Type*} {x : m → ℝ} {y : n → ℝ}
    {B : Matrix m n ℂ} (h : NoncrossingSupport x y B) (I : u ↪ m) (J : v ↪ n) :
    NoncrossingSupport (x ∘ I) (y ∘ J) (B.submatrix I J) :=
  fun _ _ _ _ hi hj => h _ _ _ _ (I.injective.ne hi) (J.injective.ne hj)

/-- Real signed modulus of an edge directed from row position `a` to column position `b`. -/
noncomputable def orderSigning {m n : Type*} (x : m → ℝ) (y : n → ℝ) (B : Matrix m n ℂ) :
    Matrix m n ℝ := of fun i j => if x i < y j then ‖B i j‖ else -‖B i j‖

variable {k : ℕ}

private def upperProd (f : Fin k → Fin k → ℝ) := ∏ i, ∏ j ∈ Ioi i, f i j

private lemma upper_eq (f : Fin k → Fin k → ℝ) :
    upperProd f = ∏ i, ∏ j, if i < j then f i j else 1 := by
  apply prod_congr rfl
  intro i _
  rw [← prod_filter]
  congr 1
  ext j
  simp

private lemma split_prod (f : Fin k → Fin k → ℝ) :
    (∏ i, ∏ j, f i j) = (∏ i, f i i) * upperProd f * upperProd (fun i j => f j i) := by
  simp only [upper_eq]
  rw [prod_comm (f := fun i j => if i < j then f j i else 1)]
  have he (i j : Fin k) : f i j = (if i = j then f i j else 1) *
      (if i < j then f i j else 1) * (if j < i then f i j else 1) := by
    rcases lt_trichotomy i j with h | rfl | h <;> simp [*, ne_of_lt, ne_of_gt, not_lt_of_gt]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [he i j]
  simp only [prod_mul_distrib]
  simp

private def orient (x y : Fin k → ℝ) :=
  (vandermonde x).det * (vandermonde (fun i => -y i)).det * ∏ i, ∏ j, (y j - x i)

private lemma orient_ne_zero (x y : Fin k → ℝ) (hx : Function.Injective x)
    (hy : Function.Injective y) (hd : ∀ i j, x i ≠ y j) : orient x y ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (det_vandermonde_ne_zero_iff.mpr hx)
    (det_vandermonde_ne_zero_iff.mpr (fun _ _ he => hy (neg_inj.mp he)))) ?_
  exact prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ =>
    sub_ne_zero.mpr (hd i j).symm

private lemma orient_perm (x y : Fin k → ℝ) (σ : Equiv.Perm (Fin k)) :
    orient (x ∘ σ) y = ((σ.sign : ℤ) : ℝ) * orient x y := by
  have hv : vandermonde (x ∘ σ) = (vandermonde x).submatrix σ id := rfl
  simp only [orient, hv, det_permute, Function.comp_apply,
    Equiv.prod_comp σ (fun i => ∏ j, (y j - x i))]
  ring

private lemma orient_factor (x y : Fin k → ℝ) :
    orient x y = (∏ i, (y i - x i)) * upperProd (fun i j =>
      (x j - x i) * (y i - y j) * (y j - x i) * (y i - x j)) := by
  rw [orient, split_prod (fun i j => y j - x i)]
  simp only [det_vandermonde, upperProd, prod_mul_distrib, neg_sub_neg]
  ring

private lemma chord_factor_nonneg {a b c d : ℝ}
    (h : c ∈ Set.Ioo (min a b) (max a b) ↔ d ∈ Set.Ioo (min a b) (max a b)) :
    0 ≤ (c - a) * (b - d) * (d - a) * (b - c) := by
  have between (z : ℝ) : (z - a) * (z - b) < 0 ↔
      z ∈ Set.Ioo (min a b) (max a b) := by
    rw [mul_neg_iff, Set.mem_Ioo, min_lt_iff, lt_max_iff]
    constructor <;> rintro h' <;> rcases le_total a b with hab | hab <;> grind
  have h' := (between c).trans (h.trans (between d).symm)
  have hn : 0 ≤ ((c - a) * (c - b)) * ((d - a) * (d - b)) := by
    by_cases hc : (c - a) * (c - b) < 0
    · exact mul_nonneg_of_nonpos_of_nonpos hc.le (h'.mp hc).le
    · exact mul_nonneg (le_of_not_gt hc) (le_of_not_gt (fun hd => hc (h'.mpr hd)))
  linarith only [hn]

private lemma term_nonneg (x y : Fin k → ℝ) (B : Matrix (Fin k) (Fin k) ℂ)
    (h : NoncrossingSupport x y B) (σ : Equiv.Perm (Fin k)) :
    0 ≤ orient x y * (σ.sign • ∏ i, orderSigning x y B (σ i) i) := by
  classical
  by_cases zeroEdge : ∃ i, B (σ i) i = 0
  · obtain ⟨i, hi⟩ := zeroEdge
    have hz : orderSigning x y B (σ i) i = 0 := by simp [orderSigning, hi]
    rw [prod_eq_zero (f := fun j => orderSigning x y B (σ j) j) (mem_univ i) hz]
    simp
  push Not at zeroEdge
  rw [Units.smul_def, zsmul_eq_mul, ← mul_assoc, mul_comm (orient x y), ← orient_perm,
    orient_factor]
  have hp : 0 ≤ upperProd (fun i j => ((x ∘ σ) j - (x ∘ σ) i) * (y i - y j) *
      (y j - (x ∘ σ) i) * (y i - (x ∘ σ) j)) := by
    refine prod_nonneg fun i _ => prod_nonneg fun j hj => chord_factor_nonneg ?_
    have hij := (mem_Ioi.mp hj).ne
    exact h _ _ _ _ (σ.injective.ne hij) hij (zeroEdge i) (zeroEdge j)
  rw [mul_right_comm, ← prod_mul_distrib]
  refine mul_nonneg (prod_nonneg fun i _ => ?_) hp
  dsimp [orderSigning]
  split_ifs with hxy
  · exact mul_nonneg (sub_nonneg.mpr hxy.le) (norm_nonneg _)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_not_gt hxy)) (by simp)

private lemma abs_sum_of_common_sign {ι : Type*} [Fintype ι] (t : ι → ℝ) {q : ℝ}
    (hq : q ≠ 0) (h : ∀ i, 0 ≤ q * t i) : |∑ i, t i| = ∑ i, |t i| := by
  apply mul_left_cancel₀ (abs_ne_zero.mpr hq)
  rw [← abs_mul, mul_sum, mul_sum, abs_of_nonneg (sum_nonneg fun i _ => h i)]
  exact sum_congr rfl fun i _ => by rw [← abs_mul, abs_of_nonneg (h i)]

/-- On noncrossing support with distinct vertex positions, the real order signing
maximizes the absolute determinant among all choices of entry phases. -/
theorem norm_det_le_orderSigning (x y : Fin k → ℝ) (B : Matrix (Fin k) (Fin k) ℂ)
    (hx : Function.Injective x) (hy : Function.Injective y) (hd : ∀ i j, x i ≠ y j)
    (h : NoncrossingSupport x y B) : ‖B.det‖ ≤ |(orderSigning x y B).det| := by
  classical
  have hn := orient_ne_zero x y hx hy hd
  rw [det_apply, det_apply, abs_sum_of_common_sign _ hn (term_nonneg x y B h)]
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun σ _ => ?_)
  have ha (i : Fin k) : |orderSigning x y B (σ i) i| = ‖B (σ i) i‖ := by
    change |if _ then _ else _| = _
    split_ifs <;> simp
  rcases Int.units_eq_one_or σ.sign with hs | hs <;>
    simp [hs, Units.smul_def, norm_prod, abs_prod, ha]

/-- The diagonal and cyclic matching traverse an alternating cycle with `2 * k` edges.
The sign of the edge product is `(-1) ^ (k - 1)` whenever the cycle edges are present. -/
private lemma cycle_flux (x y : Fin k → ℝ) (B : Matrix (Fin k) (Fin k) ℂ)
    (hx : Function.Injective x) (hy : Function.Injective y) (hd : ∀ i j, x i ≠ y j)
    (h : NoncrossingSupport x y B) (h₁ : ∀ i, B i i ≠ 0)
    (h₂ : ∀ i, B (finRotate k i) i ≠ 0) :
    0 < (-1 : ℝ) ^ (k - 1) * ∏ i, (orderSigning x y B i i *
      orderSigning x y B (finRotate k i) i) := by
  let q := orient x y
  let C := orderSigning x y B
  have hq : q ≠ 0 := orient_ne_zero x y hx hy hd
  have ht (σ : Equiv.Perm (Fin k)) (hp : ∀ i, B (σ i) i ≠ 0) :
      0 < q * (((σ.sign : ℤ) : ℝ) * ∏ i, C (σ i) i) := by
    apply lt_of_le_of_ne _ (Ne.symm (mul_ne_zero hq (mul_ne_zero ?_ ?_)))
    · simpa [Units.smul_def, zsmul_eq_mul, q, C] using term_nonneg x y B h σ
    · rcases Int.units_eq_one_or σ.sign with hs | hs <;> simp [hs]
    · refine prod_ne_zero_iff.mpr fun i _ => ?_
      change (if x (σ i) < y i then ‖B (σ i) i‖ else -‖B (σ i) i‖) ≠ 0
      split_ifs <;> simp [hp i]
  have hpos := mul_pos (ht 1 h₁) (ht (finRotate k) h₂)
  simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply,
    sign_finRotate, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one] at hpos
  apply pos_of_mul_pos_right (a := q ^ 2) _ (sq_nonneg _)
  rw [prod_mul_distrib]
  change 0 < q ^ 2 * (_ * ((∏ i, C i i) * ∏ i, C (finRotate k i) i))
  linarith only [hpos]

/-- Every simple alternating cycle in the original rectangular support has the canonical
flux. The embeddings enumerate its row and column vertices in cycle traversal order. -/
theorem orderSigning_cycle_flux {m n : Type*} (x : m → ℝ) (y : n → ℝ) (B : Matrix m n ℂ)
    (hx : Function.Injective x) (hy : Function.Injective y) (hd : ∀ i j, x i ≠ y j)
    (h : NoncrossingSupport x y B) (I : Fin k ↪ m) (J : Fin k ↪ n)
    (h₁ : ∀ i, B (I i) (J i) ≠ 0) (h₂ : ∀ i, B (I (finRotate k i)) (J i) ≠ 0) :
    0 < (-1 : ℝ) ^ (k - 1) * ∏ i, (orderSigning x y B (I i) (J i) *
      orderSigning x y B (I (finRotate k i)) (J i)) :=
  cycle_flux _ _ (B.submatrix I J) (hx.comp I.injective) (hy.comp J.injective)
    (fun i j => hd (I i) (J j)) (h.submatrix I J) h₁ h₂

end Matrix
