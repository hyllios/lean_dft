/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Polynomial.RootIndex
import Mathlib.Analysis.Polynomial.Order

/-!
# The Sturm–Tarski query on the real line

## Main results

* `reciprocity` and `index_mod` compute the index by Euclidean division.
* `sturm_tarski` expresses a sum of signs on distinct real roots in terms of the index.
-/

noncomputable section

namespace Polynomial.RootIndex

open Filter Topology SignType Set

/-- Distinct real roots, with the empty set convention for the zero polynomial. -/
def zeros (p : ℝ[X]) : Finset ℝ := p.roots.toFinset

lemma mem_zeros {p : ℝ[X]} (hp : p ≠ 0) {x : ℝ} : x ∈ zeros p ↔ p.eval x = 0 := by
  rw [zeros, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]

/-- Eventual sign toward negative infinity. -/
def bottom (p : ℝ[X]) := sign (p.comp (-X)).leadingCoeff

lemma eventual_top (p : ℝ[X]) :
    ∀ᶠ x in atTop, sign (p.eval x) = sign p.leadingCoeff := by
  by_cases hp : p = 0
  · simp [hp]
  have h : ∀ᶠ x in atTop, ∀ z ∈ zeros p, z < x :=
    (eventually_all_finset _).2 fun z _ => eventually_gt_atTop z
  filter_upwards [h] with x hx
  have hr : ∀ y, p.IsRoot y → y < x := fun y hy => hx y ((mem_zeros hp).2 hy)
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp) with hn | hn
  · rw [sign_eq_neg_one_iff.mpr hn, sign_eq_neg_one_iff]
    exact eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos hr hn.le
  · rw [sign_eq_one_iff.mpr hn, sign_eq_one_iff]
    exact zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hr hn.le

lemma eventual_bot (p : ℝ[X]) : ∀ᶠ x in atBot, sign (p.eval x) = bottom p := by
  filter_upwards [tendsto_neg_atBot_atTop.eventually (eventual_top (p.comp (-X)))] with x hx
  simpa [bottom, eval_comp] using hx

private def partialJump (s : Finset ℝ) (p : ℝ[X]) (x : ℝ) :=
  ∑ z ∈ s, if z ≤ x then jump z p else 0

private lemma regular_right {s : Finset ℝ} {p : ℝ[X]} (hs : zeros p ⊆ s)
    {x : ℝ} (hx : x ∉ s) : signRight x p = sign (p.eval x) := by
  by_cases hp : p = 0
  · simp [hp]
  exact signRight_of_eval_ne_zero fun he => hx (hs ((mem_zeros hp).2 he))

private lemma partial_right (s : Finset ℝ) (p : ℝ[X]) (x : ℝ) :
    ∀ᶠ y in 𝓝[>] x, y ∉ s ∧ partialJump s p y = partialJump s p x := by
  have h : ∀ᶠ y in 𝓝[>] x, ∀ z ∈ s, z ≠ y ∧ (z ≤ y ↔ z ≤ x) := by
    refine (eventually_all_finset _).2 fun z _ => ?_
    rcases le_or_gt z x with hz | hz
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have h := hz.trans_lt (show x < y from hy)
      exact ⟨h.ne, iff_of_true h.le hz⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz)] with y hy
      exact ⟨hy.ne', iff_of_false hy.not_ge hz.not_ge⟩
  filter_upwards [h] with y hy
  exact ⟨fun hm => (hy y hm).1 rfl, Finset.sum_congr rfl fun z hz => by simp only [(hy z hz).2]⟩

private lemma partial_left {s : Finset ℝ} {p : ℝ[X]} (hs : zeros p ⊆ s) (x : ℝ) :
    ∀ᶠ y in 𝓝[<] x, y ∉ s ∧ partialJump s p x - partialJump s p y = jump x p := by
  have h : ∀ᶠ y in 𝓝[<] x, ∀ z ∈ s, z ≠ y ∧ (z ≤ y ↔ z < x) := by
    refine (eventually_all_finset _).2 fun z _ => ?_
    rcases lt_or_ge z x with hz | hz
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hz)] with y hy
      exact ⟨hy.ne, iff_of_true hy.le hz⟩
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have h := (show y < x from hy).trans_le hz
      exact ⟨h.ne', iff_of_false h.not_ge hz.not_gt⟩
  filter_upwards [h] with y hy
  refine ⟨fun hm => (hy y hm).1 rfl, ?_⟩
  unfold partialJump
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ z ∈ s, if z = x then jump z p else 0 := by
      refine Finset.sum_congr rfl fun z hz => ?_
      simp only [(hy z hz).2]
      rcases lt_trichotomy z x with h | rfl | h
      · simp [h, h.le, h.ne]
      · simp
      · simp [h.not_ge, h.not_gt, h.ne']
    _ = _ := by
      rw [Finset.sum_ite_eq']
      split
      · rfl
      · rename_i hx
        by_cases hp : p = 0
        · simp [hp]
        exact (jump_regular fun he => hx (hs ((mem_zeros hp).2 he))).symm

private lemma constant_of_eventual {g : ℝ → ℝ} (h : ∀ x, ∀ᶠ y in 𝓝 x, g y = g x)
    (x y : ℝ) : g y = g x := by
  have hc : IsClopen {t | g t = g x} := by
    constructor
    swap
    · apply isOpen_iff_mem_nhds.2
      intro z hz
      filter_upwards [h z] with t ht
      exact ht.trans hz
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.2
      intro z hz
      filter_upwards [h z] with t ht
      exact fun he => hz (ht.symm.trans he)
  exact (show y ∈ {t | g t = g x} by rw [hc.eq_univ ⟨x, rfl⟩]; trivial)

/-- The signed jumps telescope even for multiple roots. -/
theorem sum_jump {s : Finset ℝ} {p : ℝ[X]} (hs : zeros p ⊆ s) :
    ∑ x ∈ s, jump x p = val (sign p.leadingCoeff) - val (bottom p) := by
  let g (x : ℝ) := val (signRight x p) - partialJump s p x
  have hg (x : ℝ) : ∀ᶠ y in 𝓝 x, g y = g x := by
    have hc : ∀ᶠ y in 𝓝[≠] x, g y = g x := by
      rw [← nhdsLT_sup_nhdsGT, eventually_sup]
      constructor
      · filter_upwards [partial_left hs x, eventually_left x p] with y hy he
        unfold g
        rw [regular_right hs hy.1, he]
        have hj := hy.2
        unfold jump at hj
        linarith
      · filter_upwards [partial_right s p x, eventually_sign_eq_signRight x p] with y hy he
        unfold g
        rw [regular_right hs hy.1, he, hy.2]
    filter_upwards [eventually_nhdsWithin_iff.mp hc] with y hy
    by_cases h : y = x
    · rw [h]
    exact hy h
  have h₁ : ∀ᶠ y in atTop, ∀ z ∈ s, z < y :=
    (eventually_all_finset _).2 fun z _ => eventually_gt_atTop z
  have h₂ : ∀ᶠ y in atBot, ∀ z ∈ s, y < z :=
    (eventually_all_finset _).2 fun z _ => eventually_lt_atBot z
  obtain ⟨a, ha, he⟩ := (h₁.and (eventual_top p)).exists
  obtain ⟨b, hb, hf⟩ := (h₂.and (eventual_bot p)).exists
  have ht := constant_of_eventual hg b a
  have hra : partialJump s p a = ∑ z ∈ s, jump z p :=
    Finset.sum_congr rfl fun z hz => ite_eq_left (ha z hz).le
  have hrb : partialJump s p b = 0 := Finset.sum_eq_zero fun z hz => ite_eq_right (hb z hz).not_ge
  unfold g at ht
  rw [regular_right hs (fun h => (ha a h).false), regular_right hs (fun h => (hb b h).false),
    he, hf, hra, hrb] at ht
  linarith

/-- Twice the signed Cauchy index on the full real line. -/
def index (p q : ℝ[X]) : ℝ := ∑ x ∈ zeros p, localIndex x p q

private lemma index_eq {p : ℝ[X]} (q : ℝ[X]) {s : Finset ℝ} (hs : zeros p ⊆ s) :
    index p q = ∑ x ∈ s, localIndex x p q := by
  refine Finset.sum_subset hs ?_
  intro x _ hx
  by_cases hp : p = 0
  · simp [hp]
  exact local_regular (fun he => hx ((mem_zeros hp).2 he)) q

theorem reciprocity (p q : ℝ[X]) :
    index p q + index q p = val (sign (p * q).leadingCoeff) - val (bottom (p * q)) := by
  let s := zeros p ∪ zeros q
  have hs : zeros (p * q) ⊆ s := by
    by_cases h : p * q = 0
    · simp [h, zeros]
    intro x hx
    rw [mem_zeros h, eval_mul, mul_eq_zero] at hx
    exact Finset.mem_union.mpr (hx.imp (mem_zeros (left_ne_zero_of_mul h)).mpr
      (mem_zeros (right_ne_zero_of_mul h)).mpr)
  rw [index_eq q (show zeros p ⊆ s from Finset.subset_union_left),
    index_eq p (show zeros q ⊆ s from Finset.subset_union_right), ← Finset.sum_add_distrib,
    ← sum_jump hs]
  exact Finset.sum_congr rfl fun x _ => local_reciprocity x p q

theorem index_mod (p q : ℝ[X]) : index p q = index p (q % p) := by
  apply Finset.sum_congr rfl
  intro x _
  simpa only [EuclideanDomain.mod_add_div] using local_add_mul x p (q % p) (q / p)

theorem sturm_tarski (p q : ℝ[X]) :
    index p (derivative p * q) = 2 * ∑ x ∈ zeros p, val (sign (q.eval x)) := by
  by_cases hp : p = 0
  · simp [hp, index, zeros]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx => local_derivative x p q hp ((mem_zeros hp).1 hx)

end Polynomial.RootIndex
