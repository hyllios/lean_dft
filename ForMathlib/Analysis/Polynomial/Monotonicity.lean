/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Polynomial.SignRight
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Monotonicity from polynomial comparisons

## Main results

* `exists_monotoneOn_or_antitoneOn_of_oneSided` reduces monotonicity on a right
  neighborhood to fixed directions for the two local comparisons. No
  continuity or differentiability of the function is required.
* `exists_monotoneOn_or_antitoneOn_of_polynomial` applies this criterion when
  comparisons with neighboring values are given by polynomial sign tests.
-/

public section

open Filter Topology Set Polynomial SignType

private theorem monotone_of_sides {f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x ∈ Ioo a b, (∀ᶠ y in 𝓝[<] x, f y ≤ f x) ∧ (∀ᶠ y in 𝓝[>] x, f x ≤ f y)) :
    MonotoneOn f (Ioo a b) := by
  intro x hx y hy hxy
  let S := {t | t ∈ Icc x y ∧ f x ≤ f t}
  have xs : x ∈ S := ⟨⟨le_rfl, hxy⟩, le_rfl⟩
  have bound : y ∈ upperBounds S := fun _ hz => hz.1.2
  let c := sSup S
  have xc : x ≤ c := le_csSup ⟨y, bound⟩ xs
  have cy : c ≤ y := csSup_le ⟨x, xs⟩ bound
  obtain ⟨hl, hr⟩ := h c ⟨hx.1.trans_le xc, cy.trans_lt hy.2⟩
  have fc : f x ≤ f c := by
    obtain ⟨l, hlt, sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hl
    obtain ⟨t, ht, lt⟩ := exists_lt_of_lt_csSup (s := S) ⟨x, xs⟩ hlt
    rcases (le_csSup ⟨y, bound⟩ ht : t ≤ c).eq_or_lt with he | hc
    · exact ht.2.trans_eq (congrArg f he)
    · exact ht.2.trans (sub ⟨lt, hc⟩)
  rcases cy.eq_or_lt with he | lt
  · exact fc.trans_eq (congrArg f he)
  obtain ⟨r, hrt, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  obtain ⟨t, ct, ht⟩ := exists_between (lt_min lt hrt)
  have ts : t ∈ S := ⟨⟨xc.trans ct.le, (lt_min_iff.mp ht).1.le⟩,
    fc.trans (sub ⟨ct, (lt_min_iff.mp ht).2⟩)⟩
  exact (ct.not_ge (le_csSup ⟨y, bound⟩ ts)).elim

-- In each interval two points lie in one another's prescribed neighborhoods.
-- Code each point by a rational subinterval containing it.
private theorem overlapping_sides {a b : ℝ} (hab : a < b) {P Q : ℝ → ℝ → Prop}
    (h : ∀ x ∈ Ioo a b, (∀ᶠ y in 𝓝[<] x, P x y) ∧ (∀ᶠ y in 𝓝[>] x, Q x y)) :
    ∃ x y, x < y ∧ Q x y ∧ P y x := by
  have code (x : ℝ) (hx : x ∈ Ioo a b) :
      ∃ p : ℚ × ℚ, (p.1 : ℝ) < x ∧ x < p.2 ∧
        (∀ y ∈ Ioo (p.1 : ℝ) x, P x y) ∧ (∀ y ∈ Ioo x (p.2 : ℝ), Q x y) := by
    obtain ⟨l, hl, left⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (h x hx).1
    obtain ⟨r, hr, right⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h x hx).2
    obtain ⟨u, hlu, hux⟩ := exists_rat_btwn (show l < x from hl)
    obtain ⟨v, hxv, hvr⟩ := exists_rat_btwn (show x < r from hr)
    exact ⟨(u, v), hux, hxv, fun _ hy => left ⟨hlu.trans hy.1, hy.2⟩,
      fun _ hy => right ⟨hy.1, hy.2.trans hvr⟩⟩
  choose! p hp using code
  by_contra bad
  have no (x) (hx : x ∈ Ioo a b) (y) (hy : y ∈ Ioo a b) (eq : p x = p y) : ¬ x < y := by
    intro lt
    have h₁ := hp x hx
    have h₂ := hp y hy
    rw [eq] at h₁
    exact bad ⟨x, y, lt, h₁.2.2.2 y ⟨lt, h₂.2.1⟩, h₂.2.2.1 x ⟨h₁.1, lt⟩⟩
  have inj : InjOn p (Ioo a b) := fun x hx y hy eq =>
    le_antisymm (not_lt.mp (no y hy x hx eq.symm)) (not_lt.mp (no x hx y hy eq))
  have hc := (mapsTo_univ p (Ioo a b)).countable_of_injOn inj countable_univ
  have sub := hc.isTotallyDisconnected _ (Subset.refl _) isPreconnected_Ioo
  obtain ⟨x, ax, xb⟩ := exists_between hab
  obtain ⟨y, xy, yb⟩ := exists_between xb
  exact xy.ne (sub (show x ∈ Ioo a b from ⟨ax, xb⟩) ⟨ax.trans xy, yb⟩)

/-- Each side gives a fixed comparison direction on some right neighborhood
of a. The size of the inner neighborhood may depend on the comparison point. -/
def OneSidedComparisons (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ((∀ᶠ x in 𝓝[>] a, ∀ᶠ y in 𝓝[<] x, f y ≤ f x) ∨
    (∀ᶠ x in 𝓝[>] a, ∀ᶠ y in 𝓝[<] x, f x < f y)) ∧
  ((∀ᶠ x in 𝓝[>] a, ∀ᶠ y in 𝓝[>] x, f x ≤ f y) ∨
    (∀ᶠ x in 𝓝[>] a, ∀ᶠ y in 𝓝[>] x, f y < f x))

/-- Uniform local comparison directions imply monotonicity on a right interval. -/
theorem exists_monotoneOn_or_antitoneOn_of_oneSided {f : ℝ → ℝ} {a : ℝ}
    (h : OneSidedComparisons f a) :
    ∃ ε > (0 : ℝ), MonotoneOn f (Ioo a (a + ε)) ∨ AntitoneOn f (Ioo a (a + ε)) := by
  obtain ⟨left, right⟩ := h
  rcases left with lhs | lhs <;> rcases right with rhs | rhs <;>
    obtain ⟨b, hb, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (lhs.and rhs) <;>
    change a < b at hb
  · refine ⟨b - a, sub_pos.mpr hb, Or.inl ?_⟩
    rw [add_sub_cancel]
    exact monotone_of_sides fun _ hx => sub hx
  · obtain ⟨x, y, _, hxy, hyx⟩ := overlapping_sides hb (fun _ hx => sub hx)
    exact (hxy.not_ge hyx).elim
  · obtain ⟨x, y, _, hxy, hyx⟩ := overlapping_sides hb (fun _ hx => sub hx)
    exact (hyx.not_ge hxy).elim
  · refine ⟨b - a, sub_pos.mpr hb, Or.inr ?_⟩
    rw [add_sub_cancel]
    have hm : MonotoneOn (fun x => -f x) (Ioo a b) := by
      apply monotone_of_sides
      intro x hx
      exact ⟨(sub hx).1.mono fun _ hy => neg_le_neg hy.le,
        (sub hx).2.mono fun _ hy => neg_le_neg hy.le⟩
    exact fun _ hx _ hy hxy => neg_le_neg_iff.mp (hm hx hy hxy)

/-- The immediate right sign in the second variable stabilizes as the first
variable approaches a from the right. Strip vanishing constant coefficients
by differentiating in the second variable. -/
theorem Polynomial.eventually_signRight_map_eval (a : ℝ) (p : ℝ[X][X]) :
    ∃ s, ∀ᶠ x in 𝓝[>] a, signRight 0 (p.map (evalRingHom x)) = s := by
  by_cases hc : p.coeff 0 = 0
  · by_cases hd : p.natDegree = 0
    · have hp : p = 0 := by rw [eq_C_of_natDegree_eq_zero hd, hc, map_zero]
      exact ⟨0, .of_forall fun x => by simp [hp]⟩
    obtain ⟨s, hs⟩ := Polynomial.eventually_signRight_map_eval a p.derivative
    refine ⟨s, hs.mono fun x hx => ?_⟩
    have hz : (p.map (evalRingHom x)).eval 0 = 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_map, hc, map_zero]
    rw [signRight_of_eval_eq_zero hz, derivative_map, hx]
  refine ⟨signRight a (p.coeff 0), ?_⟩
  filter_upwards [eventually_sign_eq_signRight a (p.coeff 0)] with x hx
  have eq : (p.map (evalRingHom x)).eval 0 = (p.coeff 0).eval x := by
    rw [← coeff_zero_eq_eval_zero, coeff_map]; rfl
  have hn : (p.map (evalRingHom x)).eval 0 ≠ 0 := by
    rw [eq, ← sign_ne_zero, hx]
    exact signRight_ne_zero hc
  rw [signRight_of_eval_ne_zero hn, eq, hx]
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt hd

/-- A predicate of two real arguments determined by the signs of finitely
many bivariate polynomials, with an arbitrary Boolean combination of signs. -/
@[expose] def HasPolynomialSignTest (P : ℝ → ℝ → Prop) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ[X][X]) (test : (Fin n → SignType) → Prop),
    ∀ x u, P x u ↔ test (fun i => sign (((p i).map (evalRingHom x)).eval u))

theorem HasPolynomialSignTest.eventually {P : ℝ → ℝ → Prop}
    (h : HasPolynomialSignTest P) (a : ℝ) :
    (∀ᶠ x in 𝓝[>] a, ∀ᶠ u in 𝓝[>] (0 : ℝ), P x u) ∨
    (∀ᶠ x in 𝓝[>] a, ∀ᶠ u in 𝓝[>] (0 : ℝ), ¬ P x u) := by
  obtain ⟨n, p, test, ht⟩ := h
  choose s hs using fun i => Polynomial.eventually_signRight_map_eval a (p i)
  have he : ∀ᶠ x in 𝓝[>] a, ∀ᶠ u in 𝓝[>] (0 : ℝ), P x u ↔ test s := by
    filter_upwards [eventually_all.mpr hs] with x hx
    filter_upwards [eventually_all.mpr (fun i =>
      eventually_sign_eq_signRight 0 ((p i).map (evalRingHom x)))] with u hu
    rw [ht]
    exact iff_of_eq (congrArg test (funext fun i => (hu i).trans (hx i)))
  by_cases b : test s
  · exact Or.inl (he.mono fun _ h => h.mono fun _ e => e.mpr b)
  · exact Or.inr (he.mono fun _ h => h.mono fun _ e => b ∘ e.mp)

private theorem from_left {x : ℝ} {P : ℝ → Prop}
    (h : ∀ᶠ u in 𝓝[>] (0 : ℝ), P (x - u)) : ∀ᶠ y in 𝓝[<] x, P y := by
  obtain ⟨ε, hp, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨x - ε, sub_lt_self _ hp, fun y hy => ?_⟩
  have hh : P (x - (x - y)) := sub ⟨sub_pos.mpr hy.2, sub_lt_comm.mp hy.1⟩
  rwa [sub_sub_cancel] at hh

private theorem from_right {x : ℝ} {P : ℝ → Prop}
    (h : ∀ᶠ u in 𝓝[>] (0 : ℝ), P (x + u)) : ∀ᶠ y in 𝓝[>] x, P y := by
  obtain ⟨ε, hp, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨x + ε, lt_add_of_pos_right _ hp, fun y hy => ?_⟩
  have hh : P (x + (y - x)) := sub ⟨sub_pos.mpr hy.1, sub_lt_iff_lt_add'.mpr hy.2⟩
  rwa [add_sub_cancel] at hh

/-- If comparisons with the values at x ± u reduce to polynomial signs in
x and u, the function is monotone in one direction just to the right of a.
There is no uniform lower bound required on the size of the u-neighborhood. -/
theorem exists_monotoneOn_or_antitoneOn_of_polynomial {f : ℝ → ℝ} (a : ℝ)
    (left : HasPolynomialSignTest fun x u => f (x - u) ≤ f x)
    (right : HasPolynomialSignTest fun x u => f x ≤ f (x + u)) :
    ∃ ε > (0 : ℝ), MonotoneOn f (Ioo a (a + ε)) ∨ AntitoneOn f (Ioo a (a + ε)) := by
  apply exists_monotoneOn_or_antitoneOn_of_oneSided
  constructor
  · rcases left.eventually a with h | h
    · exact Or.inl (h.mono fun _ hx => from_left hx)
    · exact Or.inr (h.mono fun _ hx => from_left (hx.mono fun _ => lt_of_not_ge))
  · rcases right.eventually a with h | h
    · exact Or.inl (h.mono fun _ hx => from_right hx)
    · exact Or.inr (h.mono fun _ hx => from_right (hx.mono fun _ => lt_of_not_ge))
