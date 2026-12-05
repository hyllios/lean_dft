/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.Wick.Trace
import QM.Green.Wick.Ordered

/-!
# Connected integrands for quartic interaction vertices

## Main results

* `centered_one_vertex` and `centered_two_vertices` evaluate the pointwise connected thermal
  traces before summing the orbital indices or integrating the vertex times.
-/

namespace QM.Green.Wick

open Matrix QM.ManyBody QM.Finite

variable {M : ℕ} {h : Matrix (Fin M) (Fin M) ℂ}

private lemma linked_cumulant (C : ℕ → ℕ → ℂ) (k : Fin 3) :
    let w := fieldWord 2 k
    let m := fun nodes => diagramSum C (onVertices w nodes)
    diagramSum C (linked w [0, 1, 2, 3]) =
      m [0, 1, 2, 3] - m [0, 1, 2] * m [3] - m [0, 1, 3] * m [2] -
        m [0, 1] * m [2, 3] + 2 * m [0, 1] * m [2] * m [3] := by
  dsimp only
  have h0 := linked_sum_single_vertex C k 0
  have h1 := linked_sum_single_vertex C k 1
  norm_num only [Fin.val_zero, Fin.val_one, Nat.reduceAdd] at h0 h1
  rw [linked_sum_two C k, h0, h1]
  ring

/-- Evaluate the connected six-field integrand. -/
theorem centered_one_vertex (hh : h.IsHermitian) (β : ℝ) (i : ℕ → Fin M) (t : ℕ → ℝ)
    (k : Fin 2) :
    let X := field h i t
    let ρ := gibbs (oneBody h) β
    let vs := [center ρ (word X [2, 3, 4, 5])]
    externalTrace ρ (X 0) (X 1) (vs.take k).prod (vs.drop k).prod =
      diagramSum (kernel hh β i t) (linked (fieldWord 1 k) [0, 1, 2]) := by
  dsimp only
  have he := eq_sub_of_add_eq (linked_sum_one (kernel hh β i t) k).symm
  have ρ1 := trace_gibbs (oneBody_isHermitian hh) β
  fin_cases k <;>
    simp (disch := decide) only [free_trace_wick_subword] at he <;>
    rw [he] <;>
    simp +decide [externalTrace, center, word, fieldWord, vertex, List.range_succ,
      Matrix.sub_mul, Matrix.mul_sub,
      trace_sub, trace_smul, ρ1, Matrix.mul_assoc] <;> ring

/-- Evaluate the connected ten-field integrand. -/
theorem centered_two_vertices (hh : h.IsHermitian) (β : ℝ) (i : ℕ → Fin M) (t : ℕ → ℝ)
    (k : Fin 3) :
    let X := field h i t
    let ρ := gibbs (oneBody h) β
    let vs := [center ρ (word X [2, 3, 4, 5]), center ρ (word X [6, 7, 8, 9])]
    externalTrace ρ (X 0) (X 1) (vs.take k).prod (vs.drop k).prod =
      diagramSum (kernel hh β i t) (linked (fieldWord 2 k) [0, 1, 2, 3]) := by
  dsimp only
  rw [linked_cumulant]
  have ρ1 := trace_gibbs (oneBody_isHermitian hh) β
  fin_cases k <;>
    simp (disch := decide) only [free_trace_wick_subword] <;>
    simp +decide [externalTrace, center, word, fieldWord, vertex, List.range_succ,
      Matrix.sub_mul, Matrix.mul_sub,
      trace_sub, trace_smul, ρ1, Matrix.mul_assoc] <;> ring

end QM.Green.Wick
