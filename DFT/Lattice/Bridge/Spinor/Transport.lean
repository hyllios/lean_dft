/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import ForMathlib.Analysis.Matrix.GramRoot

/-!
# Transport of local spin-density square roots

Compare spin matrices in the same frame and allow the two sets
of occupied columns to be aligned by any unitary.

## Main results

* `root_transport` moves the spin frame through the square root.
* `bond_gradient` controls the covariant difference on one lattice bond.
-/

namespace DFT.Lattice.Bridge.Spinor

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {U : Matrix m m ℂ} {V : Matrix n n ℂ}

theorem root_transport (Y : Matrix m n ℂ) (hu : Uᴴ * U = 1) (hv : V * Vᴴ = 1) :
    gramRoot (U * Y * V) = U * gramRoot Y * Uᴴ := by
  have hp := (posSemidef_self_mul_conjTranspose (U * Y * V)).nonneg
  have hq := (CFC.sqrt_nonneg (Y * Yᴴ)).posSemidef.mul_mul_conjTranspose_same U
  refine (CFC.sqrt_eq_iff _ _ hp hq.nonneg).mpr ?_
  rw [conjTranspose_mul,conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V, hv, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ, hu, Matrix.one_mul,
    ← Matrix.mul_assoc (CFC.sqrt _), CFC.sqrt_mul_sqrt_self _
      (posSemidef_self_mul_conjTranspose Y).nonneg, Matrix.mul_assoc Y]

theorem bond_gradient (X Y : Matrix m n ℂ) (hu : Uᴴ * U = 1) (hv : V * Vᴴ = 1) :
    (∑ i, ∑ j, ‖(gramRoot X - U * gramRoot Y * Uᴴ) i j‖ ^ 2) ≤
    2 * ∑ i, ∑ j, ‖(X - U * Y * V) i j‖ ^ 2 := by
  rw [← root_transport Y hu hv]
  exact gramRoot_sub_sq_le _ _

end

end DFT.Lattice.Bridge.Spinor
