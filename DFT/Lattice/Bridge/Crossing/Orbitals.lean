/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Symmetric

/-!
# A three-site singlet in its orbital basis

The bare trimer has reflection symmetry and equally spaced levels.
In orbital coordinates the two-electron energy is additive. We use
real symmetric coefficient matrices for the singlet spatial factors.

## Main results

* `orbitals` diagonalizes the one-particle Hamiltonian.
* `isometry` normalizes the six singlet coordinates.
* `probes` gives the odd and even density vectors out of the ground state.
-/

namespace DFT.Lattice.Bridge.Crossing

noncomputable section
open Real Matrix Ensemble.Dimer

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev Ket := Fin 6 → ℝ

/-- Columns are the three orbitals, in order of increasing energy. -/
def modes : Mat :=
  !![1/2, halfRoot, 1/2; halfRoot, 0, -halfRoot; 1/2, -halfRoot, 1/2]

def bare : Mat :=
  !![1,-halfRoot,0; -halfRoot,1,-halfRoot; 0,-halfRoot,1]

theorem orbitals :
    modesᵀ * modes = 1 ∧ modes * modesᵀ = 1 ∧
    bare * modes = modes * diagonal ![0,1,2] := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [modes, bare, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      diagonal_apply] <;> ring_nf <;> rw [halfRoot_sq] <;> norm_num

/-- Coefficients in order 00, 01, 02, 11, 12, 22. -/
def coeff (v : Ket) : Mat :=
  !![v 0,halfRoot*v 1,halfRoot*v 2; halfRoot*v 1,v 3,halfRoot*v 4;
    halfRoot*v 2,halfRoot*v 4,v 5]

theorem isometry (v w : Ket) :
    ((coeff v)ᵀ * coeff w).trace = v ⬝ᵥ w := by
  simp [trace, Matrix.diag, coeff, Matrix.mul_apply, dotProduct, Fin.sum_univ_succ]
  ring_nf
  rw [halfRoot_sq]
  ring

theorem coordinates (A : Mat) (h : Aᵀ = A) : ∃ v, coeff v = A := by
  refine ⟨![A 0 0,2*halfRoot*A 0 1,2*halfRoot*A 0 2,A 1 1,2*halfRoot*A 1 2,A 2 2],?_⟩
  have he (i j) : A j i = A i j := congrFun (congrFun h i) j
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coeff] <;>
    ring_nf <;> rw [halfRoot_sq] <;> ring_nf <;> apply he

def additive : Ket := ![0,1,2,2,3,4]

def liftOne (A B : Mat) := A * B + B * Aᵀ

theorem add_energy (v : Ket) :
    liftOne (diagonal ![0,1,2]) (coeff v) = coeff (additive * v) := by
  ext i j
  simp only [liftOne, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> norm_num [coeff, additive, diagonal_apply] <;> ring

def reflection : Mat := !![0,0,1; 0,1,0; 1,0,0]

theorem parity : reflection * modes = modes * diagonal ![1,-1,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reflection, modes, Matrix.mul_apply, Fin.sum_univ_three, diagonal_apply]

def odd : Mat := modesᵀ * diagonal ![1,0,-1] * modes
def even : Mat := modesᵀ * diagonal ![1,-1,1] * modes

theorem probe_matrices :
    odd = !![0,halfRoot,0; halfRoot,0,halfRoot; 0,halfRoot,0] ∧
    even = !![0,0,1; 0,1,0; 1,0,0] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [odd, even, modes, Matrix.mul_apply, Fin.sum_univ_three,
      diagonal_apply] <;> ring_nf <;> rw [halfRoot_sq] <;> norm_num

def ground : Ket := ![1,0,0,0,0,0]
def oddSource : Ket := ![0,1,0,0,0,0]
def evenSource : Ket := ![0,0,2*halfRoot,0,0,0]

theorem probes :
    liftOne odd (coeff ground) = coeff oddSource ∧
    liftOne even (coeff ground) = coeff evenSource := by
  rw [probe_matrices.1, probe_matrices.2]
  constructor <;> ext i j <;>
    simp only [liftOne, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.transpose_apply] <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [ground, coeff, oddSource, evenSource] <;>
    ring_nf <;> rw [halfRoot_sq] <;> norm_num

end

end DFT.Lattice.Bridge.Crossing
