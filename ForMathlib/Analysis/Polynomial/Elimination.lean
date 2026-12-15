/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Polynomial.SignDetermination

/-!
# Scalar Tarski–Seidenberg projection

## Main results

* `Semialgebraic.scalar_projection` eliminates one real variable. It tests the
  leftmost interval, the roots of the atomic polynomials and the open intervals
  immediately to their right. Zero polynomials require no sample points.
-/

noncomputable section

namespace Semialgebraic

open Polynomial Polynomial.RootIndex SignType Filter Topology Set

variable {E : Type} [AddCommGroup E] [Module ℝ E]

private lemma family_of_coord {f : E × ℝ → ℝ} (hf : PolynomialFn (E × ℝ) f) :
    ∃ p : E → ℝ[X], Family p ∧ ∀ x t, (p x).eval t = f (x, t) := by
  induction hf with
  | const c => exact ⟨_, .const (C c), fun x t => eval_C⟩
  | linear l =>
    let a := l.comp (LinearMap.inl ℝ E ℝ)
    have h : RationalFn (fun x => a x) := .of_poly (.linear a)
    refine ⟨_, (Family.scalar h).add (.const (X * C (l (0, 1)))), ?_⟩
    intro x t
    have he : (x, t) = (x, 0) + t • ((0, 1) : E × ℝ) := by simp
    rw [eval_add, eval_C, eval_mul, eval_X, eval_C, he, map_add, map_smul]
    rfl
  | add _ _ h k =>
    obtain ⟨p, hp, ep⟩ := h
    obtain ⟨q, hq, eq⟩ := k
    exact ⟨_, hp.add hq, fun x t => by rw [eval_add, ep, eq]⟩
  | mul _ _ h k =>
    obtain ⟨p, hp, ep⟩ := h
    obtain ⟨q, hq, eq⟩ := k
    exact ⟨_, hp.mul hq, fun x t => by rw [eval_mul, ep, eq]⟩

/-- Fiber tests and a finite set of possible boundaries represented by a root oracle. -/
private structure Samples (P : E → ℝ → Prop) where
  point : RootTest P
  right : E → ℝ → Prop
  right_test : RootTest right
  right_spec : ∀ x y, ∀ᶠ z in 𝓝[>] y, P x z ↔ right x y
  low : E → Prop
  low_test : Formula E low
  low_spec : ∀ x, ∀ᶠ z in atBot, P x z ↔ low x
  boundary : E → ℝ → Prop
  scan : ∀ Q, RootTest Q → Formula E (fun x => ∃ y, boundary x y ∧ Q x y)
  regular : ∀ x y, ¬ boundary x y → ∀ᶠ z in 𝓝 y, P x z ↔ P x y

namespace Samples

variable {P Q : E → ℝ → Prop}

private def atom {p : E → ℝ[X]} (hp : Family p) :
    Samples (fun x y => sign ((p x).eval y) ≠ 1) where
  point := RootTest.nonpos hp
  right x y := signRight y (p x) ≠ 1
  right_test := RootTest.right hp
  right_spec x y := by
    filter_upwards [eventually_sign_eq_signRight y (p x)] with z hz
    rw [hz]
  low x := bottom (p x) ≠ 1
  low_test := hp.bottom_simple.test (· ≠ 1)
  low_spec x := by
    filter_upwards [eventual_bot (p x)] with z hz
    rw [hz]
  boundary x y := y ∈ zeros (p x)
  scan _ h := h.exists_root hp
  regular x y hy := by
    by_cases h : p x = 0
    · simp [h]
    have hn : (p x).eval y ≠ 0 := fun he => hy ((mem_zeros h).mpr he)
    rcases lt_or_gt_of_ne hn with h | h
    · filter_upwards [((p x).continuous.tendsto y).eventually (gt_mem_nhds h)] with z hz
      rw [sign_eq_neg_one_iff.mpr hz, sign_eq_neg_one_iff.mpr h]
    · filter_upwards [((p x).continuous.tendsto y).eventually (lt_mem_nhds h)] with z hz
      rw [sign_eq_one_iff.mpr hz, sign_eq_one_iff.mpr h]

private def neg (s : Samples P) : Samples (fun x y => ¬P x y) where
  point := s.point.neg
  right x y := ¬s.right x y
  right_test := s.right_test.neg
  right_spec x y := (s.right_spec x y).mono fun _ h => not_congr h
  low x := ¬s.low x
  low_test := s.low_test.neg
  low_spec x := (s.low_spec x).mono fun _ h => not_congr h
  boundary := s.boundary
  scan := s.scan
  regular x y hy := (s.regular x y hy).mono fun _ h => not_congr h

private def and (s : Samples P) (t : Samples Q) :
    Samples (fun x y => P x y ∧ Q x y) where
  point := s.point.and t.point
  right x y := s.right x y ∧ t.right x y
  right_test := s.right_test.and t.right_test
  right_spec x y := ((s.right_spec x y).and (t.right_spec x y)).mono
    fun _ h => and_congr h.1 h.2
  low x := s.low x ∧ t.low x
  low_test := s.low_test.and t.low_test
  low_spec x := ((s.low_spec x).and (t.low_spec x)).mono fun _ h => and_congr h.1 h.2
  boundary x y := s.boundary x y ∨ t.boundary x y
  scan R hr := ((s.scan R hr).or (t.scan R hr)).congr fun x => by
    simp only [or_and_right, exists_or]
  regular x y hy := ((s.regular x y (fun h => hy (.inl h))).and
    (t.regular x y (fun h => hy (.inr h)))).mono fun _ h => and_congr h.1 h.2

private lemma of_formula {R : E × ℝ → Prop} (h : Formula (E × ℝ) R) :
    Nonempty (Samples (fun x y => R (x, y))) := by
  induction h with
  | @le f g hf hg =>
    obtain ⟨p, hp, he⟩ := family_of_coord (hf.sub hg)
    have eq : (fun x y => f (x, y) ≤ g (x, y)) = fun x y => sign ((p x).eval y) ≠ 1 := by
      funext x y
      simp [he, sign_eq_one_iff]
    rw [eq]
    exact ⟨atom hp⟩
  | neg _ ih => exact ⟨ih.some.neg⟩
  | and _ _ ih jh => exact ⟨ih.some.and jh.some⟩

private lemma project (s : Samples P) : Formula E (fun x => ∃ y, P x y) := by
  refine (s.low_test.or (s.scan _ (s.point.or s.right_test))).congr ?_
  intro x
  constructor
  · rintro (hl | ⟨y, _, hy | hy⟩)
    · exact ((s.low_spec x).mono fun _ h => h.mpr hl).exists
    · exact ⟨y, hy⟩
    · exact ((s.right_spec x y).mono fun _ h => h.mpr hy).exists
  · rintro ⟨y, hy⟩
    by_cases hl : s.low x
    · exact .inl hl
    right
    let A := {z | P x z}
    let a := sInf A
    have hn : A.Nonempty := ⟨y, hy⟩
    have hb : BddBelow A := by
      obtain ⟨b, hb⟩ := eventually_atBot.1 (s.low_spec x)
      exact ⟨b, fun z hz => le_of_not_gt fun h => hl ((hb z h.le).mp hz)⟩
    have hr : P x a ∨ s.right x a := by
      by_cases h : P x a
      · exact .inl h
      obtain ⟨b, hb', hi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (s.right_spec x a)
      obtain ⟨z, hz, hz'⟩ := exists_lt_of_csInf_lt hn hb'
      have hlt : a < z := lt_of_le_of_ne (csInf_le hb hz) (by rintro rfl; exact h hz)
      exact .inr ((hi (show z ∈ Ioo a b from ⟨hlt, hz'⟩)).mp hz)
    refine ⟨a, ?_, hr⟩
    by_contra h
    have he := s.regular x a h
    have ha : P x a := by
      rcases hr with ha | ha
      · exact ha
      obtain ⟨z, hz, hz'⟩ := ((s.right_spec x a).and
        (he.filter_mono (nhdsWithin_le_nhds (s := Ioi a)))).exists
      exact hz'.mp (hz.mpr ha)
    obtain ⟨z, hz, hz'⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := Iio a))).and
      self_mem_nhdsWithin).exists
    exact (show z < a from hz').not_ge (csInf_le hb (hz.mpr ha))

end Samples

/-- Scalar Tarski–Seidenberg projection for polynomial inequalities in real linear
coordinates. No compactness or nondegeneracy of the fibers is needed. -/
theorem scalar_projection : Projection := by
  intro V _ _ _ P h
  exact (Samples.of_formula h).some.project

end Semialgebraic
