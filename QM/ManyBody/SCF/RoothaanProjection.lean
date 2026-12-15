/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Polynomial.ComplexMatrix
import ForMathlib.Analysis.Polynomial.Elimination
import QM.ManyBody.SCF.RoothaanLevels

/-!
# Roothaan convergence from real polynomial projection

The spectral witnesses, feasibility constraints, energy and distance comparisons
are real polynomial conditions. One-variable projection then suffices for all
witnesses and competitors, including the successive coordinate minima used to
select one triple at each energy.

## Main results

* `roothaanStep_formula` eliminates the spectral data assuming scalar projection.
* `roothaanLevelSelector_formula` gives the graph of the selector under the same
  hypothesis, including its value at unattained energies.
* `roothaan_parity_of_projection` reduces the uniform-gap problem to the general
  one-real-variable projection theorem.
* `roothaan_parity` applies scalar projection to prove finite length and the fixed-point
  or two-cycle alternative for every uniformly gapped orbit.
-/

namespace QM.ManyBody

open Matrix Semialgebraic Filter Topology
open scoped ComplexOrder Matrix.Norms.Frobenius
variable {M N : ℕ} {γ : ℝ} {E : Type} [AddCommGroup E] [Module ℝ E]
local notation "Mat[" n "]" => Matrix (Fin n) (Fin n) ℂ
local notation "Triple[" n "]" => Mat[n] × Mat[n] × Mat[n]
local notation "Witness[" n "]" => Mat[n] × (Fin n → ℝ) × ℝ
variable (h : Mat[M]) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)

private lemma fock_polynomial {A : E → Mat[M]} (ha : MatrixFn A) :
    MatrixFn (fun x => fockMat h V (A x)) := by
  intro a b
  let c (i k : Fin M) :=
    V (i, a) (k, b) + V (a, i) (b, k) - V (i, a) (b, k) - V (a, i) (k, b)
  apply (ComplexFn.const (h a b)).add
  apply (ComplexFn.const (2 : ℂ)⁻¹).mul
  apply ComplexFn.sum (p := fun x i => ∑ k, c i k * A x i k)
  intro i
  exact ComplexFn.sum (p := fun x k => c i k * A x i k) fun k =>
    (ComplexFn.const _).mul (ha i k)

private lemma energy_polynomial {A B : E → Mat[M]} (ha : MatrixFn A) (hb : MatrixFn B) :
    PolynomialFn E (fun x => roothaanPairEnergy h V (A x) (B x)) := by
  have pair {X Y : E → Mat[M]} (hx : MatrixFn X) (hy : MatrixFn Y) :
      ComplexFn (fun x => ∑ i, ∑ j, X x i j * Y x i j) :=
    ComplexFn.sum (p := fun x i => ∑ j, X x i j * Y x i j) fun i =>
      ComplexFn.sum (p := fun x j => X x i j * Y x i j) fun j => (hx i j).mul (hy i j)
  exact (pair (.const h) ha).1.add (pair (fock_polynomial h V ha) hb).1

-- For an idempotent, Hermiticity implies both positivity constraints.
private lemma projector_formula (N : ℕ) {A : E → Mat[M]} (ha : MatrixFn A) :
    Formula E (fun x => A x ∈ hfDensitySet M N ∧ A x * A x = A x) := by
  apply ((ha.adjoint.eq ha).and ((ha.trace.eq (.const (N : ℂ))).and
    ((ha.mul ha).eq ha))).congr
  intro x
  constructor
  · rintro ⟨hh, ht, hi⟩
    obtain ⟨hc, hd⟩ := one_sub_proj hh hi
    exact ⟨⟨posSemidef_of_proj hh hi, posSemidef_of_proj hc hd, ht⟩, hi⟩
  · rintro ⟨ha, hi⟩
    exact ⟨ha.1.isHermitian.eq, ha.2.2, hi⟩

-- Use a free complex matrix and two matrix equations instead of quantifying
-- over a unitary subtype. The finite choice of occupied indices stays explicit.
private def spectralWitness (N : ℕ) (γ : ℝ) (A B : Mat[M]) (S : Finset (Fin M))
    (w : Witness[M]) : Prop :=
  let U := w.1
  let e := w.2.1
  let μ := w.2.2
  Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ S.card = N ∧
  (∀ i, i ∈ S → e i ≤ μ) ∧ (∀ i, i ∉ S → μ + γ ≤ e i) ∧
  (fockMat h V A)ᵀ = U * (diagonal fun i => (e i : ℂ)) * Uᴴ ∧
  B = U * (diagonal fun i => if i ∈ S then 1 else 0) * Uᴴ

private lemma step_iff_witness (A B : Mat[M]) :
    RoothaanStep h V N γ A B ↔ ∃ S w, spectralWitness h V N γ A B S w := by
  constructor
  · rintro ⟨U, e, S, μ, hn, ho, hu, hf, hb⟩
    exact ⟨S, (U.val, e, μ), U.property.1, U.property.2, hn, ho, hu, hf, hb⟩
  · rintro ⟨S, ⟨U, e, μ⟩, hl, hr, hn, ho, hu, hf, hb⟩
    exact ⟨⟨U, hl, hr⟩, e, S, μ, hn, ho, hu, hf, hb⟩

private lemma witness_formula (N : ℕ) (γ : ℝ) (S : Finset (Fin M))
    (A B : E →ₗ[ℝ] Mat[M]) (w : E →ₗ[ℝ] Witness[M]) :
    Formula E (fun x => spectralWitness h V N γ (A x) (B x) S (w x)) := by
  let U := (LinearMap.fst ℝ _ _).comp w
  let e := (LinearMap.fst ℝ _ _).comp ((LinearMap.snd ℝ _ _).comp w)
  let μ := (LinearMap.snd ℝ _ _).comp ((LinearMap.snd ℝ _ _).comp w)
  have u := MatrixFn.linear U
  have val (i : Fin M) : PolynomialFn E (fun x => e x i) :=
    .linear ((LinearMap.proj i).comp e)
  have occ := Formula.all (R := fun x i => i ∈ S → e x i ≤ μ x) fun i =>
    (Formula.const _).imp (.le (val i) (.linear μ))
  have virt := Formula.all (R := fun x i => i ∉ S → μ x + γ ≤ e x i) fun i =>
    (Formula.const _).imp (.le ((PolynomialFn.linear μ).add (.const γ)) (val i))
  have diag := (u.mul (MatrixFn.diagonal e)).mul u.adjoint
  have mask := (u.mul (.const (diagonal fun i => if i ∈ S then 1 else 0))).mul u.adjoint
  exact ((u.adjoint.mul u).eq (.const 1)).and <|
    ((u.mul u.adjoint).eq (.const 1)).and <|
    (Formula.const (S.card = N)).and <| occ.and <| virt.and <|
    ((fock_polynomial h V (.linear A)).transpose.eq diag).and ((MatrixFn.linear B).eq mask)

/-- Projection of the eigenbasis, eigenvalues and threshold leaves a polynomial
description of a gapped step in the two input matrices. -/
theorem roothaanStep_formula (proj : Semialgebraic.Projection) (N : ℕ) (γ : ℝ) :
    Formula (Mat[M] × Mat[M]) (fun p => RoothaanStep h V N γ p.1 p.2) := by
  let a := LinearMap.fst ℝ (Mat[M] × Mat[M]) Witness[M]
  let w := LinearMap.snd ℝ (Mat[M] × Mat[M]) Witness[M]
  apply (Formula.some (R := fun p S => ∃ w, spectralWitness h V N γ p.1 p.2 S w) _).congr
  · exact fun _ => (step_iff_witness h V _ _).symm
  · exact fun S => proj.exists_vector (witness_formula h V N γ S
      ((LinearMap.fst ℝ _ _).comp a) ((LinearMap.snd ℝ _ _).comp a) w)

private lemma level_formula (proj : Semialgebraic.Projection) (N : ℕ) (γ : ℝ) :
    Formula (ℝ × Triple[M]) (fun p => p.2 ∈ roothaanLevel h V N γ p.1) := by
  let t := LinearMap.fst ℝ ℝ Triple[M]
  let w := LinearMap.snd ℝ ℝ Triple[M]
  let a := (LinearMap.fst ℝ _ _).comp w
  let bc := (LinearMap.snd ℝ _ _).comp w
  let b := (LinearMap.fst ℝ _ _).comp bc
  let c := (LinearMap.snd ℝ _ _).comp bc
  have step := roothaanStep_formula h V proj N γ
  have eq := Formula.eq (energy_polynomial h V (.linear b) (.linear c)) (.linear t)
  exact ((projector_formula N (.linear a)).and
    ((step.comp (a.prod b)).and ((step.comp bc).and eq))).congr fun _ => and_assoc

-- Squaring preserves the ordering of distances and removes the square root.
private lemma displacement_formula (M : ℕ) :
    Formula (Triple[M] × Triple[M]) (fun p =>
      ‖p.1.1 - p.1.2.2‖ ≤ ‖p.2.1 - p.2.2.2‖) := by
  have poly (l : Triple[M] × Triple[M] →ₗ[ℝ] Triple[M]) :
      PolynomialFn (Triple[M] × Triple[M]) (fun p => hsSquare ((l p).1 - (l p).2.2)) := by
    let a := (LinearMap.fst ℝ _ _).comp l
    let c := (LinearMap.snd ℝ _ _).comp ((LinearMap.snd ℝ _ _).comp l)
    have d := MatrixFn.linear (a - c)
    exact (d.adjoint.mul d).trace.1
  apply (Formula.le (poly (LinearMap.fst ℝ _ _)) (poly (LinearMap.snd ℝ _ _))).congr
  intro p
  rw [hsSquare_eq_norm_sq, hsSquare_eq_norm_sq]
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

/-- The graph includes zero at empty energies. Uniqueness on the other levels
follows from the fixed order on the real coordinates. -/
theorem roothaanLevelSelector_formula (proj : Semialgebraic.Projection) (N : ℕ) (γ : ℝ) :
    Formula (ℝ × Triple[M]) (fun p => p.2 = roothaanLevelSelector h V N γ p.1) := by
  have feasible := level_formula h V proj N γ
  have best : Formula (ℝ × Triple[M]) (fun p => p.2 ∈ roothaanLevelMinima h V N γ p.1) :=
    proj.minimizers (S := roothaanLevel h V N γ) (f := fun z => ‖z.1 - z.2.2‖)
      feasible (displacement_formula M)
  have chosen : Formula (ℝ × Triple[M]) (fun p => p.2 ∈ roothaanLevelChoice h V N γ p.1) :=
    proj.successive (S := roothaanLevelMinima h V N γ)
      (Module.finBasis ℝ Triple[M]).coord (List.finRange _) best
  have empty := (proj.exists_vector feasible).neg.comp (LinearMap.fst ℝ ℝ Triple[M])
  have zero := Formula.vector_eq (LinearMap.snd ℝ ℝ Triple[M]) 0
  apply (chosen.or (empty.and zero)).congr
  rintro ⟨t, z⟩
  change z ∈ roothaanLevelChoice h V N γ t ∨
    (¬ (roothaanLevel h V N γ t).Nonempty) ∧ z = 0 ↔ z = roothaanLevelSelector h V N γ t
  by_cases hn : (roothaanLevel h V N γ t).Nonempty
  · have u := (roothaanLevelChoice_spec h V hn).1
    rw [roothaanLevelSelector, dite_eq_left hn, not_iff_false_intro hn, false_and, or_false]
    exact ⟨fun hz => u.unique hz u.exists.choose_spec, fun h => h.symm ▸ u.exists.choose_spec⟩
  · have unavailable : z ∉ roothaanLevelChoice h V N γ t := by
      intro hz
      have sub (l) (S : Set Triple[M]) :
          successiveMin (fun i => (Module.finBasis ℝ Triple[M]).coord i) l S ⊆ S := by
        induction l generalizing S with
        | nil => exact Set.Subset.rfl
        | cons i l ih => exact fun _ hx => (ih _ hx).1
      exact hn ⟨z, (sub (List.finRange _) (roothaanLevelMinima h V N γ t) hz).1⟩
    simp [roothaanLevelSelector, hn, unavailable]

/-- Scalar polynomial projection alone supplies both comparisons of every
selected coordinate. No convergence or orbit hypothesis enters the encoding. -/
theorem roothaanLevelSelector_signTests (proj : Semialgebraic.Projection) (N : ℕ) (γ : ℝ)
    (l : Triple[M] →ₗ[ℝ] ℝ) :
    let f := l ∘ roothaanLevelSelector h V N γ
    (HasPolynomialSignTest fun x u => f (x - u) ≤ f x) ∧
    (HasPolynomialSignTest fun x u => f x ≤ f (x + u)) := by
  let x := LinearMap.fst ℝ ℝ ℝ
  let u := LinearMap.snd ℝ ℝ ℝ
  have cmp := proj.graph_comparison (z := roothaanLevelSelector h V N γ)
    (roothaanLevelSelector_formula h V proj N γ) l
  exact ⟨cmp (x - u) x, cmp x (x + u)⟩

/-- Under the scalar Tarski–Seidenberg projection theorem the uniform spectral
gap gives finite length, convergence by parity and both limiting updates. -/
theorem roothaan_parity_of_projection (proj : Semialgebraic.Projection) (hγ : 0 < γ)
    (D : ℕ → Mat[M]) (initial : D 0 ∈ hfDensitySet M N) (initial_proj : D 0 * D 0 = D 0)
    (step : ∀ k, RoothaanStep h V N γ (D k) (D (k + 1))) :
    Summable (fun k => ‖D k - D (k + 2)‖) ∧
    ∃ P Q, Tendsto (fun k : ℕ => D (2 * k)) atTop (𝓝 P) ∧
      Tendsto (fun k : ℕ => D (2 * k + 1)) atTop (𝓝 Q) ∧
      RoothaanStep h V N γ P Q ∧ RoothaanStep h V N γ Q P :=
  roothaan_parity_of_polynomial_comparisons h V hγ D initial initial_proj step
    (fun i => roothaanLevelSelector_signTests h V proj N γ ((Module.finBasis ℝ Triple[M]).coord i))

/-- Uniformly gapped Roothaan iteration converges along both parities with finite
two-step length. The two limits update to each other. -/
theorem roothaan_parity (hγ : 0 < γ)
    (D : ℕ → Mat[M]) (initial : D 0 ∈ hfDensitySet M N) (initial_proj : D 0 * D 0 = D 0)
    (step : ∀ k, RoothaanStep h V N γ (D k) (D (k + 1))) :
    Summable (fun k => ‖D k - D (k + 2)‖) ∧
    ∃ P Q, Tendsto (fun k : ℕ => D (2 * k)) atTop (𝓝 P) ∧
      Tendsto (fun k : ℕ => D (2 * k + 1)) atTop (𝓝 Q) ∧
      RoothaanStep h V N γ P Q ∧ RoothaanStep h V N γ Q P ∧
        ((∃ L, Tendsto D atTop (𝓝 L)) ↔ P = Q) := by
  obtain ⟨hl, P, Q, he, ho, hp, hq⟩ :=
    roothaan_parity_of_projection h V scalar_projection hγ D initial initial_proj step
  exact ⟨hl, P, Q, he, ho, hp, hq, roothaan_converges_iff_equal he ho⟩

end QM.ManyBody
