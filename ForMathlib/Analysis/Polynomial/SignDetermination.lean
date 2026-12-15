/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Polynomial.ParametricIndex

/-!
# Sign determination at real roots

## Main results

* `RootTest.exists_root` eliminates a real variable constrained to a finite root set.
* `RootTest.right` tests the sign immediately to the right, using derivatives at roots.
-/

noncomputable section

namespace Semialgebraic

open Polynomial Polynomial.RootIndex SignType

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Linear combinations of signs form an algebra by multiplicativity of signs. -/
inductive Weight : (E → ℝ → ℝ) → Prop
  | term {p : E → ℝ[X]} (c : ℝ) : Family p →
      Weight (fun x y => c * val (sign ((p x).eval y)))
  | add {f g} : Weight f → Weight g → Weight (fun x y => f x y + g x y)

namespace Weight

variable {f g : E → ℝ → ℝ}

lemma congr (hf : Weight f) (h : ∀ x y, f x y = g x y) : Weight g :=
  (show f = g from funext fun x => funext (h x)) ▸ hf

lemma const (r : ℝ) : Weight (fun (_ : E) _ => r) := by
  simpa using term (E := E) r (Family.const 1)

lemma scale (r : ℝ) (hf : Weight f) : Weight (fun x y => r * f x y) := by
  induction hf with
  | term c hp => simpa only [mul_assoc] using term (r * c) hp
  | add _ _ h k => simpa only [mul_add] using h.add k

lemma sub (hf : Weight f) (hg : Weight g) : Weight (fun x y => f x y - g x y) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

lemma mul (hf : Weight f) (hg : Weight g) : Weight (fun x y => f x y * g x y) := by
  induction hf with
  | add _ _ h k => simpa only [add_mul] using h.add k
  | term c hp =>
    induction hg with
    | add _ _ h k => simpa only [mul_add] using h.add k
    | term d hq =>
      refine (term (c * d) (hp.mul hq)).congr ?_
      intro x y
      simp only [eval_mul, sign_mul, val_mul]
      ring

lemma sum (hf : Weight f) {p : E → ℝ[X]} (hp : Family p) :
    Simple (fun x => ∑ y ∈ zeros (p x), f x y) := by
  induction hf with
  | term c hq => simpa only [Finset.mul_sum] using (hp.query hq).map (c * ·)
  | add _ _ h k => simpa only [Finset.sum_add_distrib] using h.map₂ k (· + ·)

end Weight

private def flag (P : Prop) : ℝ := by classical exact if P then 1 else 0

@[simp] private lemma flag_true {P : Prop} (hp : P) : flag P = 1 := by simp [flag, hp]
@[simp] private lemma flag_false {P : Prop} (hp : ¬P) : flag P = 0 := by simp [flag, hp]

/-- A predicate whose indicator is a linear combination of polynomial signs. -/
def RootTest (P : E → ℝ → Prop) := Weight (fun x y => flag (P x y))

namespace RootTest

variable {P Q : E → ℝ → Prop} {p : E → ℝ[X]}

lemma congr (h : RootTest P) (he : ∀ x y, P x y ↔ Q x y) : RootTest Q :=
  (show P = Q from funext fun x => funext fun y => propext (he x y)) ▸ h

lemma const (A : Prop) : RootTest (fun (_ : E) _ => A) := Weight.const _

lemma and (h : RootTest P) (k : RootTest Q) : RootTest (fun x y => P x y ∧ Q x y) := by
  refine (Weight.mul h k).congr ?_
  intro x y
  by_cases a : P x y <;> by_cases b : Q x y <;> simp [a, b]

lemma neg (h : RootTest P) : RootTest (fun x y => ¬P x y) := by
  refine ((Weight.const 1).sub h).congr ?_
  intro x y
  by_cases a : P x y <;> simp [a]

lemma or (h : RootTest P) (k : RootTest Q) : RootTest (fun x y => P x y ∨ Q x y) :=
  (h.neg.and k.neg).neg.congr fun _ _ => by tauto

private lemma sign_weight (hp : Family p) :
    Weight (fun x y => val (sign ((p x).eval y))) := by simpa using Weight.term 1 hp

lemma zero (hp : Family p) : RootTest (fun x y => (p x).eval y = 0) := by
  have h := sign_weight hp
  refine ((Weight.const 1).sub (h.mul h)).congr ?_
  intro x y
  dsimp only
  rcases lt_trichotomy ((p x).eval y) 0 with a | a | a
  · rw [sign_eq_neg_one_iff.mpr a, flag_false a.ne]
    norm_num
  · simp [a]
  · rw [sign_eq_one_iff.mpr a, flag_false a.ne']
    norm_num

lemma nonpos (hp : Family p) : RootTest (fun x y => sign ((p x).eval y) ≠ 1) := by
  have h := sign_weight hp
  apply neg (P := fun x y => sign ((p x).eval y) = 1)
  refine (((h.mul h).add h).scale (1 / 2)).congr ?_
  intro x y
  dsimp only
  generalize sign ((p x).eval y) = s
  cases s <;> norm_num [flag, val, SignType.cast]

/-- The first nonzero derivative fixes the sign at the right of a root. -/
theorem right (hp : Family p) : RootTest (fun x y => signRight y (p x) ≠ 1) := by
  obtain ⟨n, hn⟩ := hp.bounded
  induction n generalizing p with
  | zero =>
    refine (nonpos hp).congr fun x y => ?_
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hn x))
    rw [he, signRight_C, eval_C]
  | succ n ih =>
    have hd : ∀ x, (derivative (p x)).natDegree ≤ n := fun x =>
      (natDegree_derivative_le _).trans (by have := hn x; omega)
    have h := ih hp.deriv hd
    refine (((zero hp).and h).or ((zero hp).neg.and (nonpos hp))).congr ?_
    intro x y
    by_cases he : (p x).eval y = 0
    · rw [signRight_of_eval_eq_zero he]
      simp [he]
    rw [signRight_of_eval_ne_zero he]
    simp [he]

/-- Decide whether some distinct real root passes all prescribed tests. -/
theorem exists_root (h : RootTest P) (hp : Family p) :
    Formula E (fun x => ∃ y ∈ zeros (p x), P x y) := by
  refine ((Weight.sum h hp).test (0 < ·)).congr ?_
  intro x
  constructor
  · intro ht
    by_contra! h
    have hz : ∑ y ∈ zeros (p x), flag (P x y) = 0 :=
      Finset.sum_eq_zero fun y hy => flag_false (h y hy)
    exact ht.ne' hz
  · rintro ⟨y, hy, he⟩
    refine Finset.sum_pos' (fun z _ => ?_) ⟨y, hy, by rw [flag_true he]; norm_num⟩
    by_cases hz : P x z <;> simp [hz]

end RootTest

end Semialgebraic
