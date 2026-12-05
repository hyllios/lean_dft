/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.GroundEdge.Coordinates
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Recovering an equal-weight density from a residue range

## Main results

* `edgeRange` identifies the range of a residue with additional columns in the removal space.
* `uniform_projector_unique` recovers the normalized projector from its range.
-/

namespace QM.Green
open Matrix Complex QM.ManyBody
open scoped ComplexOrder

variable {M n : ℕ} {ι : Type*} [Fintype ι]

/-- The Gram matrix of a family of columns, written as a sum of spectral weights. -/
lemma sum_outer (A : Matrix (Fin M) ι ℂ) :
    ∑ k, vecMulVec (A.col k) (star (A.col k)) = A * Aᴴ := by
  ext i j
  simp [Matrix.mul_apply, vecMulVec_apply, Matrix.sum_apply]

private lemma gram_range (A : Matrix (Fin M) ι ℂ) :
    LinearMap.range (A * Aᴴ).mulVecLin = LinearMap.range A.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · exact A.rank_self_mul_conjTranspose

/-- Adding outer products supported in the same column space leaves its range unchanged. -/
lemma edgeRange (U : Matrix (Fin M) (Fin n) ℂ) (A : Matrix (Fin M) ι ℂ)
    (hA : ∀ j, A.col j ∈ LinearMap.range U.mulVecLin) {c : ℂ} (hc : c ≠ 0) :
    LinearMap.range (c • (U * Uᴴ + A * Aᴴ)).mulVecLin = LinearMap.range U.mulVecLin := by
  let B : Matrix (Fin M) (Fin n ⊕ ι) ℂ := fun i => Sum.elim (U i) (A i)
  have heq : U * Uᴴ + A * Aᴴ = B * Bᴴ := by
    ext i j
    change (∑ k, U i k * star (U j k)) + (∑ k, A i k * star (A j k)) =
      ∑ k, B i k * star (B j k)
    rw [Fintype.sum_sum_type]
    rfl
  rw [heq, show (c • (B * Bᴴ)).mulVecLin = c • (B * Bᴴ).mulVecLin from
    LinearMap.ext (fun x => smul_mulVec c _ x), LinearMap.range_smul _ _ hc, gram_range,
    Matrix.range_mulVecLin]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j | k, rfl⟩
    · rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j, rfl⟩
    · exact hA k
  · rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl j, rfl⟩

private lemma projection_on_range {m : ℕ} (U : Matrix (Fin M) (Fin n) ℂ)
    (V : Matrix (Fin M) (Fin m) ℂ) (hu : Uᴴ * U = 1)
    (hle : LinearMap.range V.mulVecLin ≤ LinearMap.range U.mulVecLin) :
    (U * Uᴴ) * V = V := by
  ext i j
  have hj : V.col j ∈ LinearMap.range V.mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨x, hx⟩ := hle hj
  change U *ᵥ x = V.col j at hx
  change ((U * Uᴴ) *ᵥ V.col j) i = V.col j i
  rw [← hx, mulVec_mulVec, Matrix.mul_assoc, hu, Matrix.mul_one]

/-- Orthonormal column matrices with the same range have the same normalized projector. -/
lemma uniform_projector_unique {m : ℕ} (U : Matrix (Fin M) (Fin n) ℂ)
    (V : Matrix (Fin M) (Fin m) ℂ) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (heq : LinearMap.range U.mulVecLin = LinearMap.range V.mulVecLin) :
    (n : ℂ)⁻¹ • (U * Uᴴ) = (m : ℂ)⁻¹ • (V * Vᴴ) := by
  have H := congrArg Matrix.conjTranspose (projection_on_range V U hv heq.le)
  simp only [conjTranspose_mul, conjTranspose_conjTranspose] at H
  have H' : U * Uᴴ = V * Vᴴ := by
    calc U * Uᴴ = U * (Uᴴ * (V * Vᴴ)) := by rw [H]
         _ = ((U * Uᴴ) * V) * Vᴴ := by simp only [Matrix.mul_assoc]
         _ = V * Vᴴ := by rw [projection_on_range U V hu heq.ge]
  have hnm := congrArg Matrix.trace H'
  rw [trace_mul_comm, hu, trace_mul_comm V, hv] at hnm
  simp only [trace_one, Fintype.card_fin] at hnm
  rw [H', hnm]

end QM.Green
