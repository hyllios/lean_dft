/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques, lean_dft contributors
-/
import QuantumInfo.States.Pure.Qubit

/-!
# Pauli observables

The finite-state, spinor and density-functional libraries use the same Cartesian axes.
These QuantumInfo observables also supply the matrices for the local spin action
adapted in `QM.Spin.Pauli` from Mihály A. Csirik's [pf_ucp](https://github.com/xyzw/pf_ucp).

## Main results

* `pauliMatrix` and `pauliAxis` are the matrix and Hermitian forms of the same observables.
-/

namespace QM.Spin

open Matrix Complex

/-- Cartesian Pauli matrices, in the order x, y, z. -/
def pauliMatrix : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![Qubit.X.val, Qubit.Y.val, Qubit.Z.val]

@[simp] theorem pauliMatrix_zero : pauliMatrix 0 = !![0, 1; 1, 0] := rfl
@[simp] theorem pauliMatrix_one : pauliMatrix 1 = !![0, -I; I, 0] := rfl
@[simp] theorem pauliMatrix_two : pauliMatrix 2 = !![1, 0; 0, -1] := rfl

theorem pauliMatrix_isHermitian (i : Fin 3) : (pauliMatrix i).IsHermitian := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [Matrix.conjTranspose_apply]

/-- The Hermitian observable associated to a Cartesian axis. -/
def pauliAxis (i : Fin 3) : HermitianMat (Fin 2) ℂ :=
  ⟨pauliMatrix i, pauliMatrix_isHermitian i⟩

end QM.Spin
