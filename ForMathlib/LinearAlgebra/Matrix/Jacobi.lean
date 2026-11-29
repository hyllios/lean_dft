/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Data.List.SignVariations
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.LinearCombination

/-!
# Jacobi matrices: simple spectrum and Sturm oscillation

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

/-! ### The Sturm sequence of a three-term recurrence -/

variable (a b : ℕ → ℝ)

/-- `sturmPoly a b k = det (J_[k] - X)` for the leading `k × k` block of the Jacobi matrix with
diagonal `a` and off-diagonal `-b`, defined by its three-term recurrence. -/
noncomputable def sturmPoly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C (a 0) - X
  | k + 2 => (C (a (k + 1)) - X) * sturmPoly (k + 1) - C (b k ^ 2) * sturmPoly k

@[simp] lemma eval_sturmPoly_zero (μ : ℝ) : (sturmPoly a b 0).eval μ = 1 := by
  simp [sturmPoly]

@[simp] lemma eval_sturmPoly_one (μ : ℝ) : (sturmPoly a b 1).eval μ = a 0 - μ := by
  simp [sturmPoly]

lemma eval_sturmPoly_add_two (k : ℕ) (μ : ℝ) :
    (sturmPoly a b (k + 2)).eval μ =
      (a (k + 1) - μ) * (sturmPoly a b (k + 1)).eval μ - b k ^ 2 * (sturmPoly a b k).eval μ := by
  simp [sturmPoly]

lemma natDegree_sturmPoly_le : ∀ k, (sturmPoly a b k).natDegree ≤ k
  | 0 => by simp [sturmPoly]
  | 1 => by
    simp only [sturmPoly]
    exact (natDegree_sub_le _ _).trans (by simp)
  | k + 2 => by
    simp only [sturmPoly]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have h1 : (C (a (k + 1)) - X : ℝ[X]).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (by simp)
      have h2 := natDegree_sturmPoly_le (k + 1)
      omega
    · exact natDegree_C_mul_le _ _ |>.trans ((natDegree_sturmPoly_le k).trans (by omega))

variable {a b}

/-- Two consecutive members of the Sturm sequence have no common root. -/
lemma sturmPoly_eval_ne_zero_or (hb : ∀ k, b k ≠ 0) (μ : ℝ) :
    ∀ k, (sturmPoly a b k).eval μ ≠ 0 ∨ (sturmPoly a b (k + 1)).eval μ ≠ 0
  | 0 => by simp
  | k + 1 => by
    rcases sturmPoly_eval_ne_zero_or hb μ k with h | h
    · by_contra hc
      push Not at hc
      have := eval_sturmPoly_add_two a b k μ
      rw [hc.1, hc.2, mul_zero, zero_sub, zero_eq_neg, mul_eq_zero] at this
      exact this.elim (fun h' => hb k (pow_eq_zero_iff two_ne_zero |>.mp h')) h
    · exact Or.inl h

lemma eval_ne_zero_of_succ (hb : ∀ k, b k ≠ 0) {μ : ℝ} {k : ℕ}
    (h : (sturmPoly a b (k + 1)).eval μ = 0) : (sturmPoly a b k).eval μ ≠ 0 :=
  (sturmPoly_eval_ne_zero_or hb μ k).resolve_right (not_not.mpr h)

lemma eval_ne_zero_of_pred (hb : ∀ k, b k ≠ 0) {μ : ℝ} {k : ℕ}
    (h : (sturmPoly a b k).eval μ = 0) : (sturmPoly a b (k + 1)).eval μ ≠ 0 :=
  (sturmPoly_eval_ne_zero_or hb μ k).resolve_left (not_not.mpr h)

/-! ### Far from the spectrum all members have a fixed sign -/

/-- A three-term recurrence `s (k+2) = c k s (k+1) - d k s k` with `c k ≥ 1 + d k ≥ 1` starting
from `s 0 = 1 ≤ s 1` stays `≥ 1` and increases. -/
lemma one_le_of_rec {s c d : ℕ → ℝ} (m : ℕ) (h0 : s 0 = 1) (h1 : 1 ≤ s 1)
    (hrec : ∀ k, s (k + 2) = c k * s (k + 1) - d k * s k) (hc : ∀ k < m, 1 + d k ≤ c k)
    (hd : ∀ k, 0 ≤ d k) : ∀ k ≤ m, 1 ≤ s k ∧ s k ≤ s (k + 1)
  | 0, _ => ⟨h0.ge, h0 ▸ h1⟩
  | k + 1, hk => by
    obtain ⟨h1k, h2k⟩ := one_le_of_rec m h0 h1 hrec hc hd k (by omega)
    refine ⟨h1k.trans h2k, ?_⟩
    rw [hrec k]
    have := hc k (by omega)
    have := hd k
    nlinarith

lemma eval_sturmPoly_neg (a : ℕ → ℝ) (μ : ℝ) :
    ∀ k, (sturmPoly (-a) b k).eval (-μ) = (-1) ^ k * (sturmPoly a b k).eval μ
  | 0 => by simp
  | 1 => by simp; ring
  | k + 2 => by
    rw [eval_sturmPoly_add_two, eval_sturmPoly_add_two, eval_sturmPoly_neg a μ (k + 1),
      eval_sturmPoly_neg a μ k]
    simp only [Pi.neg_apply, pow_succ]
    ring

/-- Below some `L`, all of `q 0, …, q m` are positive. -/
lemma exists_lower (a : ℕ → ℝ) (m : ℕ) :
    ∃ L, ∀ μ ≤ L, ∀ k ≤ m, 0 < (sturmPoly a b k).eval μ := by
  set S := ∑ j ∈ range (m + 1), |a j| + ∑ j ∈ range (m + 1), b j ^ 2
  have hA : ∀ j ≤ m, |a j| ≤ ∑ j ∈ range (m + 1), |a j| := fun j hj =>
    single_le_sum (f := fun j => |a j|) (fun _ _ => abs_nonneg _) (mem_range.2 (by omega))
  have hB : ∀ j ≤ m, b j ^ 2 ≤ ∑ j ∈ range (m + 1), b j ^ 2 := fun j hj =>
    single_le_sum (f := fun j => b j ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 (by omega))
  have hA0 : 0 ≤ ∑ j ∈ range (m + 1), |a j| := sum_nonneg fun _ _ => abs_nonneg _
  have hB0 : 0 ≤ ∑ j ∈ range (m + 1), b j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨-(1 + S), fun μ hμ k hk => ?_⟩
  have := one_le_of_rec (s := fun k => (sturmPoly a b k).eval μ) (c := fun k => a (k + 1) - μ)
    (d := fun k => b k ^ 2) m (by simp) ?_ (fun k => eval_sturmPoly_add_two a b k μ) ?_
    (fun _ => sq_nonneg _) k hk
  · linarith [this.1]
  · have := hA 0 (by omega)
    simp only [eval_sturmPoly_one]
    linarith [neg_abs_le (a 0)]
  · intro j hj
    have := hA (j + 1) (by omega)
    have := hB j (by omega)
    linarith [neg_abs_le (a (j + 1))]

/-- Above some `R`, all of `(-1)^k q k` for `k ≤ m` are positive. -/
lemma exists_upper (a : ℕ → ℝ) (m : ℕ) :
    ∃ R, ∀ μ ≥ R, ∀ k ≤ m, 0 < (-1) ^ k * (sturmPoly a b k).eval μ := by
  obtain ⟨L, hL⟩ := exists_lower (b := b) (-a) m
  refine ⟨-L, fun μ hμ k hk => ?_⟩
  rw [← eval_sturmPoly_neg]
  exact hL (-μ) (by linarith) k hk

/-! ### Roots and interlacing -/

/-- `f` is strictly increasing on `{0, …, m-1}`. -/
def StrictMonoBelow (f : ℕ → ℝ) (m : ℕ) : Prop := ∀ i j, i < j → j < m → f i < f j

lemma strictMonoBelow_of_succ {f : ℕ → ℝ} {m : ℕ} (h : ∀ i, i + 1 < m → f i < f (i + 1)) :
    StrictMonoBelow f m := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hij | rfl
    · exact (ih hij (by omega)).trans (h j hj)
    · exact h i hj

/-- A nonzero polynomial of degree `≤ k` with `k` distinct roots `r 0, …, r (k-1)`: its root set is
`{r i}` and it factors as `c ∏ (X - r i)`. -/
lemma roots_of_distinct {p : ℝ[X]} {k : ℕ} {r : ℕ → ℝ} (hp : p ≠ 0) (hdeg : p.natDegree ≤ k)
    (hr : StrictMonoBelow r k) (hroot : ∀ i < k, p.eval (r i) = 0) :
    p.roots.toFinset = (range k).image r ∧
      ∀ μ, p.eval μ = p.leadingCoeff * ∏ i ∈ range k, (μ - r i) := by
  have hinj : Set.InjOn r (range k) := by
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact (hr i j h hj).ne hij
    · exact (hr j i h hi).ne hij.symm
  have hcard : ((range k).image r).card = k := by
    rw [card_image_of_injOn hinj, card_range]
  have hsub : (range k).image r ⊆ p.roots.toFinset := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    rw [Multiset.mem_toFinset, mem_roots hp]
    exact hroot i (mem_range.mp hi)
  have h1 := Multiset.toFinset_card_le p.roots
  have h2 := card_roots' p
  have h3 := card_le_card hsub
  have hset : p.roots.toFinset = (range k).image r :=
    (eq_of_subset_of_card_le hsub (by omega)).symm
  refine ⟨hset, fun μ => ?_⟩
  have hnodup : p.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  have hval : p.roots = ((range k).image r).val := by
    rw [← hset, Multiset.toFinset_val, hnodup.dedup]
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (show p.roots.card = p.natDegree by
    omega)]
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, hval, ← Finset.prod_eq_multiset_prod,
    prod_image hinj]
  simp

/-- A product of nonzero reals has the sign `(-1) ^ (number of negative factors)`. -/
lemma neg_one_pow_mul_prod_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, f i ≠ 0)
    [DecidablePred fun i => f i < 0] :
    0 < (-1) ^ (s.filter fun i => f i < 0).card * ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih := ih fun i hi => hf i (mem_insert_of_mem hi)
    rw [prod_insert ha, filter_insert]
    rcases lt_or_gt_of_ne (hf a (mem_insert_self a s)) with h | h
    · simp only [h, ↓reduceIte]
      rw [card_insert_of_notMem (fun h' => ha (mem_filter.mp h').1), pow_succ]
      nlinarith
    · simp only [show ¬f a < 0 from not_lt.mpr h.le, ↓reduceIte]
      nlinarith

/-- The sign of `q k (μ)` is `(-1) ^ (number of roots below μ)`, for an increasing enumeration `r`
of the roots of `q k`. -/
lemma sign_of_roots {k : ℕ} {r : ℕ → ℝ} (hr : StrictMonoBelow r k)
    (hroot : ∀ i < k, (sturmPoly a b k).eval (r i) = 0) {μ : ℝ}
    (hμ : (sturmPoly a b k).eval μ ≠ 0) :
    0 < (-1) ^ ((range k).filter fun i => r i < μ).card * (sturmPoly a b k).eval μ := by
  obtain ⟨L, hL⟩ := exists_lower (b := b) a k
  have hne : sturmPoly a b k ≠ 0 := fun h => by
    have := hL L le_rfl k le_rfl
    rw [h, eval_zero] at this
    exact lt_irrefl _ this
  obtain ⟨-, hfac⟩ := roots_of_distinct hne (natDegree_sturmPoly_le a b k) hr hroot
  set c := (sturmPoly a b k).leadingCoeff
  have hprod : ∀ ν, ∏ i ∈ range k, (ν - r i) = (-1) ^ k * ∏ i ∈ range k, (r i - ν) := by
    intro ν
    have := prod_neg (s := range k) (fun i => r i - ν)
    rw [card_range] at this
    rw [← this]
    simp
  have hsign : ∀ ν, (∀ i < k, r i ≠ ν) →
      0 < (-1) ^ ((range k).filter fun i => r i < ν).card * ∏ i ∈ range k, (r i - ν) := by
    intro ν hν
    have := neg_one_pow_mul_prod_pos (range k) (fun i => r i - ν)
      (fun i hi => sub_ne_zero.mpr (hν i (mem_range.mp hi)))
    simpa only [sub_neg] using this
  -- all roots lie above `L`
  have hLr : ∀ i < k, L < r i := fun i hi => by
    by_contra h
    have := hL (r i) (not_lt.mp h) k le_rfl
    rw [hroot i hi] at this
    exact lt_irrefl _ this
  have hfL : ((range k).filter fun i => r i < L) = ∅ :=
    filter_eq_empty_iff.mpr fun i hi => not_lt.mpr (hLr i (mem_range.mp hi)).le
  have hPL := hsign L fun i hi => (hLr i hi).ne'
  rw [hfL, card_empty, pow_zero, one_mul] at hPL
  have hc : 0 < c * (-1) ^ k := by
    have := hL L le_rfl k le_rfl
    rw [hfac, hprod] at this
    by_contra h
    push Not at h
    nlinarith
  have hμr : ∀ i < k, r i ≠ μ := fun i hi h => hμ (h ▸ hroot i hi)
  rw [hfac, hprod]
  have := hsign μ hμr
  have h2 := mul_pos hc this
  calc (0 : ℝ) < _ := h2
    _ = _ := by ring

/-- Bracketing a root between two points where `f` has opposite signs. -/
lemma exists_root_of_mul_neg {f : ℝ → ℝ} (hf : Continuous f) {u v : ℝ} (huv : u < v)
    (h : f u * f v < 0) : ∃ z, u < z ∧ z < v ∧ f z = 0 := by
  rcases lt_or_gt_of_ne (show f u ≠ 0 by rintro h'; simp [h'] at h) with hu | hu
  · have hv : 0 < f v := by nlinarith
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo huv.le hf.continuousOn ⟨hu, hv⟩
    exact ⟨z, hz.1, hz.2, hz0⟩
  · have hv : f v < 0 := by nlinarith
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo' huv.le hf.continuousOn ⟨hv, hu⟩
    exact ⟨z, hz.1, hz.2, hz0⟩

variable (a b) in
/-- Interlacing at level `k`: `q k` has the roots `r 0 < ⋯ < r (k-1)`, `q (k+1)` has the roots
`s 0 < ⋯ < s k`, and `s i < r i < s (i+1)`. -/
def Interlace (k : ℕ) : Prop :=
  ∃ r s : ℕ → ℝ, StrictMonoBelow r k ∧ (∀ i < k, (sturmPoly a b k).eval (r i) = 0) ∧
    StrictMonoBelow s (k + 1) ∧ (∀ i < k + 1, (sturmPoly a b (k + 1)).eval (s i) = 0) ∧
    ∀ i < k, s i < r i ∧ r i < s (i + 1)

lemma interlace_zero : Interlace a b 0 :=
  ⟨0, fun _ => a 0, fun _ _ _ h => by omega, fun _ h => by omega, fun _ _ h h' => by omega,
    fun _ _ => by simp, fun _ h => by omega⟩

lemma interlace_succ (hb : ∀ k, b k ≠ 0) {k : ℕ} (h : Interlace a b k) : Interlace a b (k + 1) := by
  obtain ⟨r, s, hr, hrr, hs, hss, hint⟩ := h
  -- the sign of `q k` at the roots of `q (k+1)` alternates
  have hsk : ∀ i < k + 1, 0 < (-1) ^ i * (sturmPoly a b k).eval (s i) := by
    intro i hi
    have hne := eval_ne_zero_of_succ hb (hss i hi)
    have hfil : ((range k).filter fun j => r j < s i) = range i := by
      ext j
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨hj, hrj⟩
        by_contra hji
        push Not at hji
        have : s i ≤ s j := by
          rcases hji.lt_or_eq with h' | rfl
          · exact (hs i j h' (by omega)).le
          · exact le_rfl
        linarith [(hint j hj).1]
      · intro hji
        refine ⟨by omega, (hint j (by omega)).2.trans_le ?_⟩
        rcases (show j + 1 ≤ i by omega).lt_or_eq with h' | h'
        · exact (hs _ _ h' hi).le
        · rw [h']
    have := sign_of_roots hr hrr hne
    rwa [hfil, card_range] at this
  have hsk2 : ∀ i < k + 1, 0 < (-1) ^ (i + 1) * (sturmPoly a b (k + 2)).eval (s i) := by
    intro i hi
    rw [eval_sturmPoly_add_two, hss i hi, pow_succ]
    have := hsk i hi
    have := pow_pos (sq_pos_of_ne_zero (hb k)) 1
    nlinarith
  obtain ⟨L, hL⟩ := exists_lower (b := b) a (k + 2)
  obtain ⟨R, hR⟩ := exists_upper (b := b) a (k + 2)
  have hLs : L < s 0 := by
    by_contra h'
    have := hL (s 0) (not_lt.mp h') (k + 1) (by omega)
    rw [hss 0 (by omega)] at this
    exact lt_irrefl _ this
  have hRs : s k < R := by
    by_contra h'
    have := hR (s k) (not_lt.mp h') (k + 1) (by omega)
    rw [hss k (by omega), mul_zero] at this
    exact lt_irrefl _ this
  set t : ℕ → ℝ := fun j => if j = 0 then L else if j ≤ k + 1 then s (j - 1) else R with ht
  have htsign : ∀ j ≤ k + 2, 0 < (-1) ^ j * (sturmPoly a b (k + 2)).eval (t j) := by
    intro j hj
    rcases j with _ | j
    · simpa [ht] using hL L le_rfl (k + 2) le_rfl
    · by_cases hjk : j + 1 ≤ k + 1
      · simpa [ht, hjk] using hsk2 j (by omega)
      · have : j + 1 = k + 2 := by omega
        simp only [ht, this]
        simpa using hR R le_rfl (k + 2) le_rfl
  have htlt : ∀ j < k + 2, t j < t (j + 1) := by
    intro j hj
    rcases j with _ | j
    · simpa [ht] using hLs
    · by_cases hjk : j + 2 ≤ k + 1
      · simp only [ht, Nat.add_one_ne_zero, ↓reduceIte, show j + 1 ≤ k + 1 by omega, hjk,
          add_tsub_cancel_right]
        exact hs j (j + 1) (by omega) (by omega)
      · have : j = k := by omega
        subst this
        simpa [ht] using hRs
  have hroot : ∀ j < k + 2, ∃ z, t j < z ∧ z < t (j + 1) ∧ (sturmPoly a b (k + 2)).eval z = 0 := by
    intro j hj
    refine exists_root_of_mul_neg (sturmPoly a b (k + 2)).continuous (htlt j hj) ?_
    have h1 := htsign j (by omega)
    have h2 := htsign (j + 1) (by omega)
    have h3 := mul_pos h1 h2
    rw [pow_succ] at h3
    have h4 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    nlinarith
  choose! s' hs'1 hs'2 hs'3 using hroot
  refine ⟨s, s', hs, hss, strictMonoBelow_of_succ fun i hi => ?_, hs'3, fun i hi => ?_⟩
  · exact (hs'2 i (by omega)).trans (hs'1 (i + 1) hi)
  · have e : t (i + 1) = s i := by simp [ht, show i + 1 ≤ k + 1 by omega]
    exact ⟨e ▸ hs'2 i (by omega), e ▸ hs'1 (i + 1) (by omega)⟩

lemma interlace (hb : ∀ k, b k ≠ 0) : ∀ k, Interlace a b k
  | 0 => interlace_zero
  | k + 1 => interlace_succ hb (interlace hb k)

/-! ### Counting roots below `μ` -/

variable (a b) in
/-- The number of roots of `q k` below `μ`. -/
noncomputable def numBelow (k : ℕ) (μ : ℝ) : ℕ :=
  ((sturmPoly a b k).roots.toFinset.filter (· < μ)).card

lemma numBelow_eq {k : ℕ} {r : ℕ → ℝ} (hr : StrictMonoBelow r k)
    (hroot : ∀ i < k, (sturmPoly a b k).eval (r i) = 0) (μ : ℝ) :
    numBelow a b k μ = ((range k).filter fun i => r i < μ).card := by
  obtain ⟨L, hL⟩ := exists_lower (b := b) a k
  have hne : sturmPoly a b k ≠ 0 := fun h => by
    have := hL L le_rfl k le_rfl
    rw [h, eval_zero] at this
    exact lt_irrefl _ this
  obtain ⟨hset, -⟩ := roots_of_distinct hne (natDegree_sturmPoly_le a b k) hr hroot
  rw [numBelow, hset, filter_image, card_image_of_injOn]
  intro i hi j hj hij
  simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact (hr i j h hj.1).ne hij
  · exact (hr j i h hi.1).ne hij.symm

lemma card_roots_sturmPoly (hb : ∀ k, b k ≠ 0) (k : ℕ) :
    (sturmPoly a b k).roots.toFinset.card = k := by
  obtain ⟨r, -, hr, hrr, -⟩ := interlace hb k
  obtain ⟨L, hL⟩ := exists_lower (b := b) a k
  have hne : sturmPoly a b k ≠ 0 := fun h => by
    have := hL L le_rfl k le_rfl
    rw [h, eval_zero] at this
    exact lt_irrefl _ this
  obtain ⟨hset, -⟩ := roots_of_distinct hne (natDegree_sturmPoly_le a b k) hr hrr
  rw [hset, card_image_of_injOn, card_range]
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact (hr i j h hj).ne hij
  · exact (hr j i h hi).ne hij.symm

lemma sign_eval (hb : ∀ k, b k ≠ 0) {k : ℕ} {μ : ℝ} (hμ : (sturmPoly a b k).eval μ ≠ 0) :
    0 < (-1) ^ numBelow a b k μ * (sturmPoly a b k).eval μ := by
  obtain ⟨r, -, hr, hrr, -⟩ := interlace hb k
  rw [numBelow_eq hr hrr]
  exact sign_of_roots hr hrr hμ

lemma numBelow_le_succ (hb : ∀ k, b k ≠ 0) (k : ℕ) (μ : ℝ) :
    numBelow a b k μ ≤ numBelow a b (k + 1) μ ∧ numBelow a b (k + 1) μ ≤ numBelow a b k μ + 1 := by
  obtain ⟨r, s, hr, hrr, hs, hss, hint⟩ := interlace hb k
  rw [numBelow_eq hr hrr, numBelow_eq hs hss]
  constructor
  · refine card_le_card fun i => ?_
    simp only [mem_filter, mem_range]
    exact fun ⟨hi, h⟩ => ⟨by omega, (hint i hi).1.trans h⟩
  · calc ((range (k + 1)).filter fun i => s i < μ).card
        ≤ (insert 0 (((range k).filter fun i => r i < μ).image (· + 1))).card := by
          refine card_le_card fun i => ?_
          simp only [mem_filter, mem_range, mem_insert, mem_image]
          rintro ⟨hi, h⟩
          rcases i with _ | i
          · exact Or.inl rfl
          · exact Or.inr ⟨i, ⟨by omega, (hint i (by omega)).2.trans h⟩, rfl⟩
      _ ≤ _ := (card_insert_le _ _).trans (by rw [card_image_of_injective _ (add_left_injective 1)])

/-- At a root of `q (k+1)`, `q k` and `q (k+1)` have the same number of roots below. -/
lemma numBelow_of_root_succ (hb : ∀ k, b k ≠ 0) {k : ℕ} {μ : ℝ}
    (h : (sturmPoly a b (k + 1)).eval μ = 0) : numBelow a b (k + 1) μ = numBelow a b k μ := by
  obtain ⟨r, s, hr, hrr, hs, hss, hint⟩ := interlace hb k
  rw [numBelow_eq hr hrr, numBelow_eq hs hss]
  obtain ⟨L, hL⟩ := exists_lower (b := b) a (k + 1)
  have hne : sturmPoly a b (k + 1) ≠ 0 := fun h => by
    have := hL L le_rfl (k + 1) le_rfl
    rw [h, eval_zero] at this
    exact lt_irrefl _ this
  obtain ⟨hset, -⟩ := roots_of_distinct hne (natDegree_sturmPoly_le a b (k + 1)) hs hss
  have hμ : μ ∈ (sturmPoly a b (k + 1)).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hne]; exact h
  rw [hset] at hμ
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hμ
  rw [mem_range] at hj
  have e1 : ((range (k + 1)).filter fun i => s i < s j) = range j := by
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hi, h⟩
      by_contra hij
      push Not at hij
      rcases hij.lt_or_eq with h' | rfl
      · exact lt_asymm h (hs j i h' hi)
      · exact lt_irrefl _ h
    · exact fun hij => ⟨by omega, hs i j hij hj⟩
  have e2 : ((range k).filter fun i => r i < s j) = range j := by
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hi, h⟩
      by_contra hij
      push Not at hij
      have : s j ≤ s i := by
        rcases hij.lt_or_eq with h' | rfl
        · exact (hs j i h' (by omega)).le
        · exact le_rfl
      linarith [(hint i hi).1]
    · intro hij
      refine ⟨by omega, (hint i (by omega)).2.trans_le ?_⟩
      rcases (show i + 1 ≤ j by omega).lt_or_eq with h' | h'
      · exact (hs _ _ h' hj).le
      · rw [h']
  rw [e1, e2]

/-- At a root of `q k`, `q (k+1)` has one more root below. -/
lemma numBelow_of_root (hb : ∀ k, b k ≠ 0) {k : ℕ} {μ : ℝ}
    (h : (sturmPoly a b k).eval μ = 0) : numBelow a b (k + 1) μ = numBelow a b k μ + 1 := by
  obtain ⟨r, s, hr, hrr, hs, hss, hint⟩ := interlace hb k
  rw [numBelow_eq hr hrr, numBelow_eq hs hss]
  obtain ⟨L, hL⟩ := exists_lower (b := b) a k
  have hne : sturmPoly a b k ≠ 0 := fun h => by
    have := hL L le_rfl k le_rfl
    rw [h, eval_zero] at this
    exact lt_irrefl _ this
  obtain ⟨hset, -⟩ := roots_of_distinct hne (natDegree_sturmPoly_le a b k) hr hrr
  have hμ : μ ∈ (sturmPoly a b k).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hne]; exact h
  rw [hset] at hμ
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hμ
  rw [mem_range] at hj
  have e1 : ((range (k + 1)).filter fun i => s i < r j) = range (j + 1) := by
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hi, h⟩
      by_contra hij
      push Not at hij
      have : s (j + 1) ≤ s i := by
        rcases (show j + 1 ≤ i by omega).lt_or_eq with h' | h'
        · exact (hs _ _ h' hi).le
        · rw [h']
      linarith [(hint j hj).2]
    · intro hij
      refine ⟨by omega, lt_of_le_of_lt ?_ (hint j hj).1⟩
      rcases (show i ≤ j by omega).lt_or_eq with h' | rfl
      · exact (hs _ _ h' (by omega)).le
      · exact le_rfl
  have e2 : ((range k).filter fun i => r i < r j) = range j := by
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hi, h⟩
      by_contra hij
      push Not at hij
      rcases hij.lt_or_eq with h' | rfl
      · exact lt_asymm h (hr j i h' hi)
      · exact lt_irrefl _ h
    · exact fun hij => ⟨by omega, hr i j hij hj⟩
  rw [e1, e2, card_range, card_range]

/-! ### Sturm's count -/

lemma sign_eq_sign_iff {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : SignType.sign x = SignType.sign y ↔ 0 < x * y := by
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
  · simp [sign_neg, hx, hy, mul_pos_of_neg_of_neg hx hy]
  · simp [sign_neg, sign_pos, hx, hy, hx.le]
  · simp [sign_neg, sign_pos, hx, hy, hy.le]
  · simp [sign_pos, hx, hy, mul_pos hx hy]

/-- Signs `(-1)^m x > 0`, `(-1)^n y > 0` with `n ∈ {m, m+1}` agree iff `n = m`. -/
lemma sign_eq_sign_iff_of_pow {x y : ℝ} {m n : ℕ} (hx : 0 < (-1) ^ m * x) (hy : 0 < (-1) ^ n * y)
    (hn : n = m ∨ n = m + 1) : SignType.sign y = SignType.sign x ↔ n = m := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  rw [sign_eq_sign_iff hy0 hx0]
  have h := mul_pos hy hx
  have h1 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rcases hn with rfl | rfl
  · simp only [iff_true]; nlinarith
  · simp only [Nat.succ_ne_self, iff_false, not_lt]
    rw [pow_succ] at h
    nlinarith

variable (a b) in
/-- The list `q k (μ), q (k-1) (μ), …, q 0 (μ)`. -/
noncomputable def sturmList (k : ℕ) (μ : ℝ) : List ℝ :=
  List.ofFn fun i : Fin (k + 1) => (sturmPoly a b (k - i)).eval μ

lemma sturmList_succ (k : ℕ) (μ : ℝ) :
    sturmList a b (k + 1) μ = (sturmPoly a b (k + 1)).eval μ :: sturmList a b k μ := by
  simp [sturmList, List.ofFn_succ, Fin.val_succ]

/-- **Sturm's count**: `q k (μ), …, q 0 (μ)` has as many sign changes as `q k` has roots below `μ`. -/
lemma signVariations_sturmList (hb : ∀ k, b k ≠ 0) (μ : ℝ) (k : ℕ) :
    (sturmList a b k μ).signVariations = numBelow a b k μ := by
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    rcases k with _ | k
    · simp [sturmList, numBelow, sturmPoly]
    have ih := IH k (by omega)
    rw [sturmList_succ]
    by_cases h1 : (sturmPoly a b (k + 1)).eval μ = 0
    · rw [h1, List.signVariations_zero_cons, ih, numBelow_of_root_succ hb h1]
    by_cases h0 : (sturmPoly a b k).eval μ = 0
    · -- `k = j + 1`, skip the zero
      rcases k with _ | j
      · simp at h0
      rw [sturmList_succ, h0, List.signVariations_cons_zero_cons]
      have hj := eval_ne_zero_of_succ hb h0
      have hl : sturmList a b j μ = (sturmPoly a b j).eval μ :: (sturmList a b j μ).tail := by
        rcases j with _ | j
        · simp [sturmList]
        · rw [sturmList_succ]; rfl
      have ihj := IH j (by omega)
      rw [hl, List.signVariations_cons_cons_of_ne_zero _ h1 hj, ← hl, ihj]
      have e1 := numBelow_of_root hb h0
      have e2 := numBelow_le_succ (a := a) hb (j + 1) μ
      have hrec : (sturmPoly a b (j + 2)).eval μ = -(b j ^ 2 * (sturmPoly a b j).eval μ) := by
        rw [eval_sturmPoly_add_two, h0]; ring
      -- the signs of `q (j+2)` and `q j` are opposite
      have hopp : SignType.sign ((sturmPoly a b (j + 2)).eval μ) ≠
          SignType.sign ((sturmPoly a b j).eval μ) := by
        rw [Ne, sign_eq_sign_iff h1 hj, hrec]
        have := sq_pos_of_ne_zero (hb j)
        have := mul_self_pos.mpr hj
        nlinarith
      simp only [hopp, ↓reduceIte]
      have hs2 := sign_eval hb h1
      have hs0 := sign_eval hb hj
      have hs1 := numBelow_of_root_succ hb (k := j) h0
      -- `numBelow (j+2) = numBelow j + 1`
      rcases e2 with ⟨e2a, e2b⟩
      by_contra hne
      have heq : numBelow a b (j + 2) μ = numBelow a b j μ := by omega
      exact hopp ((sign_eq_sign_iff_of_pow hs0 hs2 (Or.inl heq)).mpr heq)
    · have hl : sturmList a b k μ = (sturmPoly a b k).eval μ :: (sturmList a b k μ).tail := by
        rcases k with _ | k
        · simp [sturmList]
        · rw [sturmList_succ]; rfl
      rw [hl, List.signVariations_cons_cons_of_ne_zero _ h1 h0, ← hl, ih]
      have e2 := numBelow_le_succ (a := a) hb k μ
      have hn : numBelow a b (k + 1) μ = numBelow a b k μ ∨
          numBelow a b (k + 1) μ = numBelow a b k μ + 1 := by omega
      have := sign_eq_sign_iff_of_pow (sign_eval hb h0) (sign_eval hb h1) hn
      split_ifs with hs
      · rw [this.mp hs]; simp
      · rcases hn with hn | hn
        · exact absurd (this.mpr hn) hs
        · omega

lemma sturmPoly_ne_zero (k : ℕ) : sturmPoly a b k ≠ 0 := fun h => by
  obtain ⟨L, hL⟩ := exists_lower (b := b) a k
  have := hL L le_rfl k le_rfl
  rw [h, eval_zero] at this
  exact lt_irrefl _ this

lemma numBelow_mono (hb : ∀ k, b k ≠ 0) (μ : ℝ) {k l : ℕ} (hkl : k ≤ l) :
    numBelow a b k μ ≤ numBelow a b l μ := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih => exact ih.trans (numBelow_le_succ hb l μ).1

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
