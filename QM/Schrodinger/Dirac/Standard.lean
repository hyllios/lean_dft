/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Clifford
import Physlib.Relativity.CliffordAlgebra

/-! # The standard Dirac representation from Physlib's gamma matrices -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real ComplexConjugate

namespace QM.Schrodinger.Dirac

open spaceTime Fermion.Dirac

private abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

/-- Spatial gamma matrices in the Dirac representation. -/
def spatialGamma (i : Fin 3) : Mat := endEquivMatrix (gamma (Sum.inr i))

private lemma swap (i : Fin 3) : spatialGamma i * γ0 = -(γ0 * spatialGamma i) := by
  fin_cases i
  · exact γ1_mul_γ0
  · exact γ2_mul_γ0
  · exact γ3_mul_γ0

private lemma product (i j : Fin 3) :
    γ0 * spatialGamma i * (γ0 * spatialGamma j) = -(spatialGamma i * spatialGamma j) := by
  rw [← mul_assoc, mul_assoc γ0, swap, mul_neg, ← mul_assoc, γ0_mul_γ0, one_mul, neg_mul]

private lemma spatial (i j : Fin 3) :
    -(spatialGamma i * spatialGamma j) + -(spatialGamma j * spatialGamma i) =
      if i = j then 1 + 1 else 0 := by
  have he : spatialGamma = ![γ1, γ2, γ3] := by
    funext k
    fin_cases k <;> rfl
  rw [he]
  fin_cases i <;> fin_cases j <;> simp

private abbrev matrixOp := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 4)

private lemma herm (A : Mat) (h : A * star A = 1) (hs : A * A = 1) (u v : S) :
    ⟪matrixOp A u, v⟫_ℂ = ⟪u, matrixOp A v⟫_ℂ := by
  have he : star A = A := by
    calc star A = A * A * star A := by rw [hs, one_mul]
         _ = A := by rw [mul_assoc, h, mul_one]
  have hh : (matrixOp A).adjoint = matrixOp A := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, he]
  have hinner := ContinuousLinearMap.adjoint_inner_left (matrixOp A) v u
  rw [hh] at hinner
  exact hinner

private lemma unitary_time : γ0 * star γ0 = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (γ_mem_unitary (Sum.inl 0))

/-- The mass matrix γ⁰ and the three velocities γ⁰γʲ. -/
def standard : Frame where
  β := matrixOp γ0
  α j := matrixOp (γ0 * spatialGamma j)
  symmβ := herm γ0 unitary_time γ0_mul_γ0
  symmα j := by
    apply herm
    · have h : spatialGamma j * star (spatialGamma j) = 1 :=
        Matrix.mem_unitaryGroup_iff.mp (γ_mem_unitary (Sum.inr j))
      rw [star_mul, ← mul_assoc, mul_assoc γ0, h, mul_one, unitary_time]
    rw [product]
    fin_cases j
    · exact neg_eq_iff_eq_neg.mpr γ1_mul_γ1
    · exact neg_eq_iff_eq_neg.mpr γ2_mul_γ2
    · exact neg_eq_iff_eq_neg.mpr γ3_mul_γ3
  square := by rw [← map_mul, γ0_mul_γ0, map_one]
  mixed j := by
    rw [← map_mul, ← map_mul, mul_assoc γ0 (spatialGamma j), swap, mul_neg, map_neg,
      add_neg_cancel]
  spatial i j := by
    rw [← map_mul, ← map_mul, ← map_add, product, product, spatial]
    split <;> simp

end QM.Schrodinger.Dirac
end
