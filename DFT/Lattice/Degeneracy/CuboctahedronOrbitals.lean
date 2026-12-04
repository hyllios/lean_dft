/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Single-particle spectrum of the cuboctahedral graph Laplacian

The twelve vertices are the signed permutations of (1, 1, 0). Neighbours have
dot product one. The integer eigenvectors have mutually orthogonal columns;
normalizing them gives twelve orthonormal orbitals for the graph Laplacian.

## Main results

* `orbital_orthogonal`, `laplacian_orbital`: exact Gram matrix and eigenvalue equations.
* `spectral_resolution`: diagonalization in the complete orbital basis.
-/

namespace DFT.Lattice.Degeneracy.Cuboctahedron

open Matrix
noncomputable section

/-- Cartesian vertex coordinates, which also give the three first-excited modes. -/
def vertex : Matrix (Fin 12) (Fin 3) ℤ :=
  !![1, 1, 0; 1, -1, 0; -1, 1, 0; -1, -1, 0; 1, 0, 1; 1, 0, -1;
     -1, 0, 1; -1, 0, -1; 0, 1, 1; 0, 1, -1; 0, -1, 1; 0, -1, -1]

/-- Graph Laplacian with unit hopping. -/
def laplacian (i j : Fin 12) : ℤ :=
  if i = j then 4 else if vertex i ⬝ᵥ vertex j = 1 then -1 else 0

/-- Unnormalized orbitals, in increasing energy order. -/
def coeff : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 1, 1, 0, 1, 0, 0, -1, 0, -3, 1, 1;
     1, 1, -1, 0, -1, 0, 0, -1, 0, 1, -5, -5;
     1, -1, 1, 0, -1, 0, 0, 0, -1, -3, 1, 1;
     1, -1, -1, 0, 1, 0, 0, 0, -1, 1, -5, -5;
     1, 1, 0, 1, 0, 1, 0, 1, 0, -1, -9, 1;
     1, 1, 0, -1, 0, -1, 0, 1, 0, -1, 5, -5;
     1, -1, 0, 1, 0, -1, 0, 0, 1, -1, -9, 1;
     1, -1, 0, -1, 0, 1, 0, 0, 1, -1, 5, -5;
     1, 0, 1, 1, 0, 0, 1, 0, 0, 4, 8, -2;
     1, 0, 1, -1, 0, 0, -1, 0, 0, 4, -6, 4;
     1, 0, -1, 1, 0, 0, -1, 0, 0, 0, 14, 4;
     1, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0, 10]

/-- Energies of the twelve orbitals, counted with multiplicity. -/
def level : Fin 12 → ℕ := ![0, 2, 2, 2, 4, 4, 4, 6, 6, 6, 6, 6]
private def lengthSq : Fin 12 → ℤ := ![12, 8, 8, 8, 4, 4, 4, 4, 4, 56, 560, 240]

/-- Real normalized site amplitudes of an energy eigenmode. -/
def orbital (i k : Fin 12) : ℝ := coeff i k / Real.sqrt (lengthSq k)

private lemma gramZ : ∀ a b, ∑ i, coeff i a * coeff i b = if a = b then lengthSq a else 0 := by
  decide +kernel

private lemma eigenZ : ∀ i k, ∑ j, laplacian i j * coeff j k = (level k : ℤ) * coeff i k := by
  decide +kernel

/-- The normalized orbitals have identity Gram matrix. -/
theorem orbital_orthogonal (a b : Fin 12) :
    ∑ i, orbital i a * orbital i b = if a = b then 1 else 0 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (gramZ a b)
  push_cast at h
  simp only [orbital, div_mul_div_comm]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [h]
  split_ifs with he
  · subst b
    have hp : ∀ k, 0 < lengthSq k := by decide
    rw [Real.mul_self_sqrt (by exact_mod_cast (hp a).le)]
    exact mul_inv_cancel₀ (by exact_mod_cast (hp a).ne')
  · simp

/-- Each column solves the eigenvalue equation at every vertex. -/
theorem laplacian_orbital (i k : Fin 12) :
    ∑ j, (laplacian i j : ℝ) * orbital j k = (level k : ℝ) * orbital i k := by
  have h := congrArg (Int.cast : ℤ → ℝ) (eigenZ i k)
  push_cast at h
  simp only [orbital, ← mul_div_assoc]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, h]

/-- The twelve modes give a complete spectral resolution of the site-basis graph Laplacian. -/
theorem spectral_resolution :
    (of fun i j => (laplacian i j : ℝ)) =
      (of orbital) * diagonal (fun k => (level k : ℝ)) * (of orbital)ᵀ := by
  let Q : Matrix (Fin 12) (Fin 12) ℝ := of orbital
  let L : Matrix (Fin 12) (Fin 12) ℝ := of fun i j => (laplacian i j : ℝ)
  have gram : Qᵀ * Q = 1 := by
    ext a b
    simpa only [Matrix.mul_apply, transpose_apply, Q, of_apply, Matrix.one_apply]
      using orbital_orthogonal a b
  have eigen : L * Q = Q * diagonal (fun k => (level k : ℝ)) := by
    ext i k
    rw [Matrix.mul_diagonal, Matrix.mul_apply, mul_comm]
    exact laplacian_orbital i k
  change L = Q * _ * Qᵀ
  rw [← eigen, Matrix.mul_assoc, (mul_eq_one_comm.mp gram), Matrix.mul_one]

/-- Orbital index of a coordinate mode. -/
def excited (a : Fin 3) : Fin 12 := ⟨a.val + 1, by omega⟩

/-- The lowest four modes are the normalized constant and coordinate functions. -/
lemma orbital_low (i : Fin 12) (a : Fin 3) :
    orbital i 0 = 1 / Real.sqrt 12 ∧
    orbital i (excited a) = (vertex i a : ℝ) / Real.sqrt 8 := by
  have h : ∀ (i : Fin 12) (a : Fin 3), coeff i 0 = 1 ∧ coeff i (excited a) = vertex i a ∧
      lengthSq (excited a) = 8 := by
    intro i a; fin_cases i <;> fin_cases a <;> decide
  simp only [orbital, (h i a).1, (h i a).2.1, (h i a).2.2, Int.cast_one]
  norm_num [lengthSq]

end
end DFT.Lattice.Degeneracy.Cuboctahedron
