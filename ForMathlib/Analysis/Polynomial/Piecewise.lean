/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Polynomial.Projection
import Mathlib.Basic.Sign.Basic

/-!
# Finite branching over polynomial tests

## Main results

* `Branch` records a finite decision tree whose tests are quantifier-free formulas.
* `RationalFn` allows arithmetic, total division and branching while retaining
  a quantifier-free test for each sign. `Simple` denotes a tree of constant leaves.
-/

namespace Semialgebraic

open SignType

variable {E : Type} [AddCommGroup E] [Module ℝ E] {α β γ : Type}

/-- Close a class of functions under finite branching on polynomial inequalities. -/
inductive Branch (B : (E → α) → Prop) : (E → α) → Prop
  | leaf {f} : B f → Branch B f
  | ite {p : E → Prop} [DecidablePred p] {f g} : Formula E p →
      Branch B f → Branch B g → Branch B (fun x => if p x then f x else g x)

namespace Branch

variable {A : (E → α) → Prop} {B : (E → β) → Prop} {C : (E → γ) → Prop}
  {f : E → α} {g : E → β}

lemma congr (hf : Branch A f) {h : E → α} (he : ∀ x, f x = h x) : Branch A h :=
  (funext he : f = h) ▸ hf

lemma bind (hf : Branch A f) (k : E → α → β)
    (hk : ∀ a, A a → Branch B (fun x => k x (a x))) :
    Branch B (fun x => k x (f x)) := by
  induction hf with
  | leaf h => exact hk _ h
  | ite hp _ _ ih jh =>
    exact (ite hp ih jh).congr fun x => by dsimp only; split <;> rfl

lemma map₂ (hf : Branch A f) (hg : Branch B g) (k : α → β → γ)
    (hk : ∀ a b, A a → B b → C (fun x => k (a x) (b x))) :
    Branch C (fun x => k (f x) (g x)) := by
  apply hf.bind (fun x y => k y (g x))
  intro a ha
  exact hg.bind (fun x y => k (a x) y) fun b hb => leaf (hk a b ha hb)

lemma test (hf : Branch A f) (k : E → α → Prop)
    (hk : ∀ a, A a → Formula E (fun x => k x (a x))) :
    Formula E (fun x => k x (f x)) := by
  induction hf with
  | leaf h => exact hk _ h
  | ite hp _ _ ih jh =>
    exact ((hp.and ih).or (hp.neg.and jh)).congr fun x => by
      dsimp only
      split <;> simp_all

end Branch

/-- Finite branching with constant leaves. -/
def Simple (f : E → α) := Branch (fun a => ∃ c, a = fun _ => c) f

namespace Simple

variable {f : E → α} {g : E → β}

lemma const (c : α) : Simple (fun _ : E => c) := Branch.leaf ⟨c, rfl⟩

lemma ite {p : E → Prop} [DecidablePred p] (hp : Formula E p)
    {f g : E → α} (hf : Simple f) (hg : Simple g) :
    Simple (fun x => if p x then f x else g x) := Branch.ite hp hf hg

lemma congr (hf : Simple f) {g : E → α} (h : ∀ x, f x = g x) : Simple g :=
  Branch.congr hf h

lemma map (hf : Simple f) (k : α → β) : Simple (fun x => k (f x)) :=
  Branch.bind hf (fun _ => k) (by rintro _ ⟨c, rfl⟩; exact const _)

lemma map₂ (hf : Simple f) (hg : Simple g) (k : α → β → γ) :
    Simple (fun x => k (f x) (g x)) :=
  Branch.map₂ hf hg k (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, rfl⟩)

lemma test (hf : Simple f) (k : α → Prop) : Formula E (fun x => k (f x)) :=
  Branch.test hf (fun _ => k) (by rintro _ ⟨a, rfl⟩; exact Formula.const _)

lemma bind (hf : Simple f) (k : E → α → β)
    (hk : ∀ a, Simple (fun x => k x a)) : Simple (fun x => k x (f x)) :=
  Branch.bind hf k (by rintro _ ⟨a, rfl⟩; exact hk _)

lemma sum {ι : Type} (s : Finset ι) {a : ι → E → ℝ} (ha : ∀ i, Simple (a i)) :
    Simple (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i).map₂ ih (· + ·)

end Simple

abbrev Piece (f : E → ℝ) := Branch (PolynomialFn E) f

private lemma piece_mul {f g : E → ℝ} (hf : Piece f) (hg : Piece g) :
    Piece (fun x => f x * g x) :=
  hf.map₂ hg (· * ·) (fun _ _ => PolynomialFn.mul)

private lemma piece_add {f g : E → ℝ} (hf : Piece f) (hg : Piece g) :
    Piece (fun x => f x + g x) :=
  hf.map₂ hg (· + ·) (fun _ _ => PolynomialFn.add)

private lemma piece_sign {f : E → ℝ} (hf : Piece f) : Simple (fun x => sign (f x)) := by
  apply hf.bind (fun _ y => sign y)
  intro a ha
  have hp := Formula.le ha (.const 0)
  have hn := Formula.le (.const 0) ha
  refine (Simple.ite hp (Simple.ite hn (.const 0) (.const (-1))) (.const 1)).congr ?_
  intro x
  split_ifs with h k
  · simp [le_antisymm h k]
  · exact (sign_eq_neg_one_iff.mpr (lt_of_not_ge k)).symm
  · exact (sign_eq_one_iff.mpr (lt_of_not_ge h)).symm

/-- A quotient of two piecewise polynomial functions, with positive denominator. -/
def RationalFn (f : E → ℝ) : Prop :=
  ∃ p q : E → ℝ, Piece p ∧ Piece q ∧ (∀ x, 0 < q x) ∧ ∀ x, f x = p x / q x

namespace RationalFn

variable {f g : E → ℝ}

lemma of_poly (hf : PolynomialFn E f) : RationalFn f :=
  ⟨f, fun _ => 1, .leaf hf, .leaf (.const 1), fun _ => one_pos, fun _ => (div_one _).symm⟩

lemma const (r : ℝ) : RationalFn (fun _ : E => r) := of_poly (.const r)

lemma congr (hf : RationalFn f) (h : ∀ x, f x = g x) : RationalFn g :=
  (funext h : f = g) ▸ hf

lemma mul (hf : RationalFn f) (hg : RationalFn g) : RationalFn (fun x => f x * g x) := by
  obtain ⟨p, q, hp, hq, hpos, he⟩ := hf
  obtain ⟨a, b, ha, hb, hbpos, h⟩ := hg
  exact ⟨_, _, piece_mul hp ha, piece_mul hq hb, fun x => mul_pos (hpos x) (hbpos x),
    fun x => by dsimp only; rw [he, h, div_mul_div_comm]⟩

lemma add (hf : RationalFn f) (hg : RationalFn g) : RationalFn (fun x => f x + g x) := by
  obtain ⟨p, q, hp, hq, hpos, he⟩ := hf
  obtain ⟨a, b, ha, hb, hbpos, h⟩ := hg
  refine ⟨_, _, piece_add (piece_mul hp hb) (piece_mul hq ha),
    piece_mul hq hb, fun x => mul_pos (hpos x) (hbpos x), ?_⟩
  intro x
  dsimp only
  rw [he, h, div_add_div _ _ (hpos x).ne' (hbpos x).ne']

lemma neg (hf : RationalFn f) : RationalFn (fun x => -f x) := by
  simpa using (const (-1)).mul hf

lemma sub (hf : RationalFn f) (hg : RationalFn g) : RationalFn (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma inv (hf : RationalFn f) : RationalFn (fun x => (f x)⁻¹) := by
  obtain ⟨p, q, hp, hq, hpos, he⟩ := hf
  have hz : Formula E (fun x => p x = 0) :=
    hp.test (fun _ y => y = 0) (fun _ h => Formula.eq h (.const 0))
  refine ⟨_, _, piece_mul hq hp, Branch.ite hz (.leaf (.const 1)) (piece_mul hp hp), ?_, ?_⟩
  · intro x
    split
    · exact one_pos
    · exact mul_self_pos.mpr ‹_›
  · intro x
    dsimp only
    rw [he]
    split
    · simp [*]
    · rename_i h
      rw [inv_div]
      field_simp

lemma ite {p : E → Prop} [DecidablePred p] (hp : Formula E p)
    (hf : RationalFn f) (hg : RationalFn g) :
    RationalFn (fun x => if p x then f x else g x) := by
  obtain ⟨a, b, ha, hb, hbpos, h⟩ := hf
  obtain ⟨c, d, hc, hd, hdpos, k⟩ := hg
  refine ⟨_, _, Branch.ite hp ha hc, Branch.ite hp hb hd, ?_, ?_⟩
  · intro x
    split
    · exact hbpos x
    · exact hdpos x
  · intro x
    dsimp only
    split
    · exact h x
    · exact k x

lemma sign_simple (hf : RationalFn f) : Simple (fun x => sign (f x)) := by
  obtain ⟨p, q, hp, _, hpos, he⟩ := hf
  refine (piece_sign hp).congr fun x => ?_
  rw [he, div_eq_mul_inv, sign_mul, sign_eq_one_iff.mpr (inv_pos.mpr (hpos x)), mul_one]

lemma eq_zero (hf : RationalFn f) : Formula E (fun x => f x = 0) :=
  (hf.sign_simple.test (· = 0)).congr fun _ => sign_eq_zero_iff

lemma sum {ι : Type} (s : Finset ι) {a : ι → E → ℝ} (ha : ∀ i, RationalFn (a i)) :
    RationalFn (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i).add ih

end RationalFn

lemma Simple.rational {f : E → α} (hf : Simple f) (k : E → α → ℝ)
    (hk : ∀ a, RationalFn (fun x => k x a)) : RationalFn (fun x => k x (f x)) := by
  unfold Simple at hf
  induction hf with
  | leaf h =>
    obtain ⟨c, rfl⟩ := h
    exact hk c
  | ite hp _ _ ih jh =>
    exact (RationalFn.ite hp ih jh).congr fun x => by dsimp only; split <;> rfl

end Semialgebraic
