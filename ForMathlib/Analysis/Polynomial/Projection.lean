/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import ForMathlib.Analysis.Polynomial.Monotonicity
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.TypeStar

/-!
# Projection of polynomial inequalities

A quantifier-free description uses real linear forms, constants, arithmetic
and Boolean operations. The only projection hypothesis concerns one real
variable. It is an explicit hypothesis throughout this file.

## Main results

* `Semialgebraic.Projection.exists_vector` iterates scalar projection over a basis.
* `Semialgebraic.Formula.signTest` converts a description on the plane to a finite
  family of bivariate polynomial signs.
-/

@[expose] public section

namespace Semialgebraic

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Polynomial functions in linear coordinates on a real vector space. -/
inductive PolynomialFn (E : Type) [AddCommGroup E] [Module ℝ E] : (E → ℝ) → Prop
  | const (a : ℝ) : PolynomialFn E (fun _ => a)
  | linear (l : E →ₗ[ℝ] ℝ) : PolynomialFn E l
  | add {f g} : PolynomialFn E f → PolynomialFn E g → PolynomialFn E (fun x => f x + g x)
  | mul {f g} : PolynomialFn E f → PolynomialFn E g → PolynomialFn E (fun x => f x * g x)

/-- A finite Boolean combination of polynomial inequalities. -/
inductive Formula (E : Type) [AddCommGroup E] [Module ℝ E] : (E → Prop) → Prop
  | le {f g} : PolynomialFn E f → PolynomialFn E g → Formula E (fun x => f x ≤ g x)
  | and {P Q} : Formula E P → Formula E Q → Formula E (fun x => P x ∧ Q x)
  | neg {P} : Formula E P → Formula E (fun x => ¬ P x)

/-- The single-real-variable case of the Tarski–Seidenberg projection theorem. -/
def Projection : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {P : V × ℝ → Prop},
    Formula (V × ℝ) P → Formula V (fun x => ∃ t, P (x, t))

namespace PolynomialFn

variable {f g : E → ℝ}

theorem neg (hf : PolynomialFn E f) : PolynomialFn E (fun x => -f x) := by
  simpa using (const (-1)).mul hf

theorem sub (hf : PolynomialFn E f) (hg : PolynomialFn E g) :
    PolynomialFn E (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type} (s : Finset ι) {p : ι → E → ℝ} (hp : ∀ i, PolynomialFn E (p i)) :
    PolynomialFn E (fun x => ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hp i).add ih

theorem comp (hf : PolynomialFn E f) (l : F →ₗ[ℝ] E) : PolynomialFn F (fun y => f (l y)) := by
  induction hf with
  | const a => exact const a
  | linear m => exact linear (m.comp l)
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

end PolynomialFn

namespace Formula

variable {P Q : E → Prop}

theorem congr (hp : Formula E P) (h : ∀ x, P x ↔ Q x) : Formula E Q := by
  rwa [show Q = P from (funext fun x => propext (h x)).symm]

theorem const (p : Prop) : Formula E (fun _ => p) := by
  by_cases h : p
  · exact (le (.const 0) (.const 0)).congr (by simp [h])
  · exact (le (.const 1) (.const 0)).congr (by simp [h])

theorem or (hp : Formula E P) (hq : Formula E Q) : Formula E (fun x => P x ∨ Q x) :=
  (hp.neg.and hq.neg).neg.congr fun _ => by tauto

theorem imp (hp : Formula E P) (hq : Formula E Q) : Formula E (fun x => P x → Q x) :=
  (hp.neg.or hq).congr fun _ => by tauto

theorem eq {f g : E → ℝ} (hf : PolynomialFn E f) (hg : PolynomialFn E g) :
    Formula E (fun x => f x = g x) :=
  ((le hf hg).and (le hg hf)).congr fun _ => le_antisymm_iff.symm

theorem comp (hp : Formula E P) (l : F →ₗ[ℝ] E) : Formula F (fun y => P (l y)) := by
  induction hp with
  | le hf hg => exact le (hf.comp l) (hg.comp l)
  | and _ _ h k => exact h.and k
  | neg _ h => exact h.neg

theorem all {ι : Type} [Finite ι] {R : E → ι → Prop}
    (hr : ∀ i, Formula E (fun x => R x i)) : Formula E (fun x => ∀ i, R x i) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, Formula E (fun x => ∀ i ∈ s, R x i) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (const (E := E) True)
  | @insert i s hi ih => simpa using (hr i).and ih

theorem some {ι : Type} [Finite ι] {R : E → ι → Prop}
    (hr : ∀ i, Formula E (fun x => R x i)) : Formula E (fun x => ∃ i, R x i) :=
  (all (R := fun x i => ¬ R x i) fun i => (hr i).neg).neg.congr fun _ => by simp

end Formula

private theorem project_sum (h : Projection) {ι : Type} (v : ι → F) (s : Finset ι)
    [FiniteDimensional ℝ E] {P : E × F → Prop} (hp : Formula (E × F) P) :
    Formula E (fun x => ∃ c : ι → ℝ, P (x, ∑ i ∈ s, c i • v i)) := by
  classical
  induction s using Finset.induction_on generalizing E with
  | empty =>
    exact (hp.comp (LinearMap.inl ℝ E F)).congr fun x => by simp
  | @insert i s hi ih =>
    let l : (E × ℝ) × F →ₗ[ℝ] E × F :=
      ((LinearMap.fst ℝ E ℝ).comp (LinearMap.fst ℝ (E × ℝ) F)).prod
        ((((LinearMap.snd ℝ E ℝ).comp (LinearMap.fst ℝ (E × ℝ) F)).smulRight (v i)) +
          LinearMap.snd ℝ (E × ℝ) F)
    apply (h (ih (hp.comp l))).congr
    intro x
    simp only [Finset.sum_insert hi]
    constructor
    · rintro ⟨t, c, hc⟩
      refine ⟨Function.update c i t, ?_⟩
      rw [Function.update_self, Finset.sum_congr (s₁ := s) (s₂ := s) rfl
        (show ∀ j ∈ s, Function.update c i t j • v j = c j • v j from fun j hj => by
          rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)])]
      exact hc
    · rintro ⟨c, hc⟩
      exact ⟨c i, c, hc⟩

/-- Eliminate a vector by projecting out the real coefficients in its basis expansion. -/
theorem Projection.exists_vector (h : Projection) [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {P : E × F → Prop} (hp : Formula (E × F) P) : Formula E (fun x => ∃ y, P (x, y)) := by
  let b := Module.finBasis ℝ F
  apply (project_sum h b Finset.univ hp).congr
  intro x
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, hc⟩
  · rintro ⟨y, hy⟩
    exact ⟨b.repr y, by simpa only [b.sum_repr] using hy⟩


theorem Projection.forall_vector (h : Projection) [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {P : E × F → Prop} (hp : Formula (E × F) P) : Formula E (fun x => ∀ y, P (x, y)) :=
  (h.exists_vector hp.neg).neg.congr fun _ => by simp

theorem Formula.vector_eq [FiniteDimensional ℝ F] (l r : E →ₗ[ℝ] F) :
    Formula E (fun x => l x = r x) := by
  let b := Module.finBasis ℝ F
  exact (Formula.all (R := fun x i => b.coord i (l x) = b.coord i (r x))
    fun i => Formula.eq (.linear ((b.coord i).comp l)) (.linear ((b.coord i).comp r))).congr
      fun _ => b.ext_elem_iff.symm

/-- All points attaining a minimum, including ties. -/
def minimize {X : Type*} (S : Set X) (f : X → ℝ) : Set X :=
  {x | x ∈ S ∧ ∀ y ∈ S, f x ≤ f y}

/-- Minimize each objective on the remaining candidates in list order. -/
def successiveMin {X ι : Type*} (f : ι → X → ℝ) : List ι → Set X → Set X
  | [], S => S
  | i :: l, S => successiveMin f l (minimize S (f i))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The comparison relation suffices, even if the objective itself is not polynomial. -/
theorem Projection.minimizers (h : Projection) {S : E → Set F} {f : F → ℝ}
    (hs : Formula (E × F) (fun p => p.2 ∈ S p.1))
    (hf : Formula (F × F) (fun p => f p.1 ≤ f p.2)) :
    Formula (E × F) (fun p => p.2 ∈ minimize (S p.1) f) := by
  let a := LinearMap.fst ℝ (E × F) F
  let b := LinearMap.snd ℝ (E × F) F
  exact hs.and (h.forall_vector
    ((hs.comp (((LinearMap.fst ℝ E F).comp a).prod b)).imp
      (hf.comp (((LinearMap.snd ℝ E F).comp a).prod b))))

theorem Projection.successive (h : Projection) {S : E → Set F} {ι : Type} (f : ι → F →ₗ[ℝ] ℝ)
    (l : List ι) (hs : Formula (E × F) (fun p => p.2 ∈ S p.1)) :
    Formula (E × F) (fun p => p.2 ∈ successiveMin (fun i => f i) l (S p.1)) := by
  induction l generalizing S with
  | nil => exact hs
  | cons i l ih =>
    apply ih (S := fun t => minimize (S t) (f i))
    exact h.minimizers hs (.le (.linear ((f i).comp (LinearMap.fst ℝ F F)))
      (.linear ((f i).comp (LinearMap.snd ℝ F F))))

open Polynomial SignType

private theorem plane_poly {f : ℝ × ℝ → ℝ} (hf : PolynomialFn (ℝ × ℝ) f) :
    ∃ p : ℝ[X][X], ∀ x u, (p.map (evalRingHom x)).eval u = f (x, u) := by
  induction hf with
  | const a => exact ⟨C (C a), by simp⟩
  | linear l =>
    refine ⟨C (C (l (1, 0)) * X) + C (C (l (0, 1))) * X, ?_⟩
    intro x u
    have e : (x, u) = x • ((1, 0) : ℝ × ℝ) + u • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_X, eval_add, eval_mul,
      eval_C, eval_X, coe_evalRingHom]
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  | add _ _ hp hq =>
    obtain ⟨p, hp⟩ := hp
    obtain ⟨q, hq⟩ := hq
    exact ⟨p + q, by simp only [Polynomial.map_add, eval_add, hp, hq, implies_true]⟩
  | mul _ _ hp hq =>
    obtain ⟨p, hp⟩ := hp
    obtain ⟨q, hq⟩ := hq
    exact ⟨p * q, by simp only [Polynomial.map_mul, eval_mul, hp, hq, implies_true]⟩

/-- Collect all polynomials occurring in a quantifier-free description on the plane. -/
theorem Formula.signTest {P : ℝ × ℝ → Prop} (hp : Formula (ℝ × ℝ) P) :
    HasPolynomialSignTest (fun x u => P (x, u)) := by
  induction hp with
  | le hf hg =>
    obtain ⟨p, hp⟩ := plane_poly (hf.sub hg)
    exact ⟨1, fun _ => p, fun s => s 0 ≤ 0,
      fun x u => by simp only [hp, sign_nonpos_iff, sub_nonpos]⟩
  | neg _ ih =>
    obtain ⟨n, p, test, ht⟩ := ih
    exact ⟨n, p, fun s => ¬ test s, fun x u => not_congr (ht x u)⟩
  | and _ _ ih₁ ih₂ =>
    obtain ⟨n, p, t, ht⟩ := ih₁
    obtain ⟨m, q, s, hs⟩ := ih₂
    exact ⟨n + m, Fin.append p q, fun v =>
      t (fun i => v (Fin.castAdd m i)) ∧ s (fun j => v (Fin.natAdd n j)),
      fun x u => by simp only [Fin.append_left, Fin.append_right, ht, hs]⟩

/-- A graph description yields sign tests comparing any linear observable
at two energies that are linear forms in the plane variables. -/
theorem Projection.graph_comparison (h : Projection) {z : ℝ → F}
    (hz : Formula (ℝ × F) (fun p => p.2 = z p.1)) (l : F →ₗ[ℝ] ℝ)
    (a b : ℝ × ℝ →ₗ[ℝ] ℝ) :
    HasPolynomialSignTest (fun x u => l (z (a (x, u))) ≤ l (z (b (x, u)))) := by
  let t := LinearMap.fst ℝ (ℝ × ℝ) (F × F)
  let pair := LinearMap.snd ℝ (ℝ × ℝ) (F × F)
  let y := (LinearMap.fst ℝ F F).comp pair
  let w := (LinearMap.snd ℝ F F).comp pair
  have cmp := Formula.le (.linear (l.comp y)) (.linear (l.comp w))
  have g := h.exists_vector ((hz.comp ((a.comp t).prod y)).and
    ((hz.comp ((b.comp t).prod w)).and cmp))
  apply Formula.signTest (P := fun p => l (z (a p)) ≤ l (z (b p)))
  apply g.congr
  intro p
  change (∃ q : F × F, q.1 = z (a p) ∧ q.2 = z (b p) ∧ l q.1 ≤ l q.2) ↔ _
  simp

end Semialgebraic
