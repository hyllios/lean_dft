/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Data.List.SignVariations
import Mathlib.Topology.Algebra.Polynomial

/-!
# Sturm oscillation for a three-term polynomial recurrence

The roots of consecutive recurrence polynomials strictly interlace when the off-diagonal
coefficients are nonzero. Sign variations then count the roots below the evaluation point.

## Main results

* `Matrix.JacobiAux.card_roots_sturmPoly` counts the real roots.
* `Matrix.JacobiAux.signVariations_sturmList` proves the oscillation count.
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

end JacobiAux

end Matrix
