/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.Wick.Vertices
import QM.ManyBody.HartreeFock

/-!
# Orbital sums for a general two-body interaction

## Main results

* `wick_integrand_one` and `wick_integrand_two` sum the connected diagrams over the orbital
  labels of each quartic vertex with the interaction tensor in the repository's convention.
-/

namespace QM.Green.Wick

open Matrix QM.ManyBody QM.Finite

variable {M : ℕ} {h : Matrix (Fin M) (Fin M) ℂ}

/-- Two creation indices and two annihilation indices. -/
abbrev Indices (M : ℕ) := (Fin M × Fin M) × (Fin M × Fin M)

/-- Coefficient of a labelled interaction monomial. -/
noncomputable def vertexWeight (v : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (x : Indices M) :=
  (2 : ℂ)⁻¹ * v x.1 x.2

private noncomputable def monomial (x : Indices M) : FockOp M :=
  cre x.1.1 * cre x.1.2 * ann x.2.2 * ann x.2.1

private lemma interaction_sum (v : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    twoBody v = ∑ x : Indices M, vertexWeight v x • monomial x := by
  simp [twoBody, vertexWeight, monomial, Fintype.sum_prod_type, Finset.smul_sum, smul_smul]

/-- Orbital at each of the ten labelled field positions, with external indices `a, b`. -/
def labels (a b : Fin M) (x y : Indices M) : ℕ → Fin M
  | 0 => a | 1 => b
  | 2 => x.1.1 | 3 => x.1.2 | 4 => x.2.2 | 5 => x.2.1
  | 6 => y.1.1 | 7 => y.1.2 | 8 => y.2.2 | _ => y.2.1

/-- External times τ, 0 and internal times u, v. -/
def times (τ u v : ℝ) (p : ℕ) : ℝ :=
  if p = 0 then τ else if p = 1 then 0 else if p < 6 then u else v

/-- Trace of the two propagation blocks separated by the external field, with its vacuum
contribution subtracted. -/
noncomputable def integrand {d : Type*} [Fintype d] [DecidableEq d]
    (ρ A B : Matrix d d ℂ) (k : ℕ) (ps : List (Matrix d d ℂ)) :=
  externalTrace ρ A B (ps.take k).prod (ps.drop k).prod

private noncomputable def centeredAt (h : Matrix (Fin M) (Fin M) ℂ) (β : ℝ)
    (V : FockOp M) (u : ℝ) := heisIm (oneBody h) u (center (gibbs (oneBody h) β) V)

private lemma at_sum (v : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (h : Matrix (Fin M) (Fin M) ℂ) (β u : ℝ) :
    centeredAt h β (twoBody v) u =
      ∑ x, vertexWeight v x • centeredAt h β (monomial x) u := by
  rw [interaction_sum]
  simp only [centeredAt, center, heisIm_eq_exp, Matrix.mul_sum, Matrix.sum_mul, trace_sum,
    Matrix.mul_smul, trace_smul, smul_eq_mul, Finset.sum_smul, ← Finset.sum_sub_distrib,
    Matrix.mul_sub, Matrix.sub_mul, smul_sub, smul_smul, Matrix.smul_mul]

private lemma word_vertices (hh : h.IsHermitian) (β τ u v : ℝ) (a b : Fin M) (x y : Indices M) :
    let F := field h (labels a b x y) (times τ u v)
    let ρ := gibbs (oneBody h) β
    F 0 = heisIm (oneBody h) τ (ann a) ∧ F 1 = cre b ∧
      center ρ (word F [2, 3, 4, 5]) = centeredAt h β (monomial x) u ∧
      center ρ (word F [6, 7, 8, 9]) = centeredAt h β (monomial y) v := by
  refine ⟨rfl, heisIm_zero _ _, ?_, ?_⟩ <;>
    rw [centeredAt, picture_center (oneBody_isHermitian hh)] <;>
    apply congrArg (center _) <;>
    simp +decide [field, word, labels, times, site, monomial, picture_mul, Matrix.mul_assoc]

private lemma sum_slot_one {d α : Type*} [Fintype d] [DecidableEq d] [Fintype α]
    (ρ A B : Matrix d d ℂ) (w : α → ℂ) (P : α → Matrix d d ℂ) (k : Fin 2) :
    integrand ρ A B k [∑ i, w i • P i] = ∑ i, w i * integrand ρ A B k [P i] := by
  fin_cases k <;>
    simp [integrand, externalTrace, Matrix.sum_mul,
      trace_sum, trace_smul, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, mul_left_comm]

private lemma sum_slot_two {d α : Type*} [Fintype d] [DecidableEq d] [Fintype α]
    (ρ A B : Matrix d d ℂ) (w : α → ℂ) (P Q : α → Matrix d d ℂ) (k : Fin 3) :
    integrand ρ A B k [∑ i, w i • P i, ∑ j, w j • Q j] =
      ∑ i, ∑ j, (w i * w j) * integrand ρ A B k [P i, Q j] := by
  have left (T : Matrix d d ℂ) : integrand ρ A B k [∑ i, w i • P i, T] =
      ∑ i, w i * integrand ρ A B k [P i, T] := by
    fin_cases k <;>
      simp [integrand, externalTrace, Matrix.sum_mul, trace_sum, trace_smul, Finset.mul_sum,
        mul_sub, Finset.sum_sub_distrib, mul_left_comm]
  rw [left]
  refine Finset.sum_congr rfl fun i _ => ?_
  have right : integrand ρ A B k [P i, ∑ j, w j • Q j] =
      ∑ j, w j * integrand ρ A B k [P i, Q j] := by
    fin_cases k <;>
      simp [integrand, externalTrace, Matrix.sum_mul, trace_sum, trace_smul, Finset.mul_sum,
        mul_sub, Finset.sum_sub_distrib, mul_left_comm]
  rw [right, Finset.mul_sum]
  simp only [mul_assoc]

/-- Orbital-weighted first-order connected Wick sum for one ordered time sector. -/
noncomputable def wickOne (hh : h.IsHermitian) (v : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (a b : Fin M) (β τ u : ℝ) (k : Fin 2) : ℂ :=
  ∑ x, vertexWeight v x * diagramSum (kernel hh β (labels a b x x) (times τ u 0))
    (linked (fieldWord 1 k) [0, 1, 2])

/-- Orbital-weighted second-order connected Wick sum for one ordered time sector. -/
noncomputable def wickTwo (hh : h.IsHermitian) (v : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (a b : Fin M) (β τ u w : ℝ) (k : Fin 3) : ℂ :=
  ∑ x, ∑ y, (vertexWeight v x * vertexWeight v y) *
    diagramSum (kernel hh β (labels a b x y) (times τ u w)) (linked (fieldWord 2 k) [0, 1, 2, 3])

theorem wick_integrand_one (hh : h.IsHermitian) (v : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (a b : Fin M) (β τ u : ℝ) (k : Fin 2) :
    integrand (gibbs (oneBody h) β) (heisIm (oneBody h) τ (ann a)) (cre b) k
      [centeredAt h β (twoBody v) u] = wickOne hh v a b β τ u k := by
  rw [at_sum, sum_slot_one, wickOne]
  refine Finset.sum_congr rfl fun x _ => congrArg (vertexWeight v x * ·) ?_
  obtain ⟨h0, h1, hx, _⟩ := word_vertices hh β τ u 0 a b x x
  simpa only [integrand, h0, h1, hx] using
    centered_one_vertex hh β (labels a b x x) (times τ u 0) k

theorem wick_integrand_two (hh : h.IsHermitian) (v : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (a b : Fin M) (β τ u w : ℝ) (k : Fin 3) :
    integrand (gibbs (oneBody h) β) (heisIm (oneBody h) τ (ann a)) (cre b) k
      [centeredAt h β (twoBody v) u, centeredAt h β (twoBody v) w] =
        wickTwo hh v a b β τ u w k := by
  rw [at_sum, at_sum, sum_slot_two, wickTwo]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg ((vertexWeight v x * vertexWeight v y) * ·) ?_
  obtain ⟨h0, h1, hx, hy⟩ := word_vertices hh β τ u w a b x y
  simpa only [integrand, h0, h1, hx, hy] using
    centered_two_vertices hh β (labels a b x y) (times τ u w) k

end QM.Green.Wick
