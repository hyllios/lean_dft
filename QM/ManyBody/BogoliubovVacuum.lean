/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Pairing

/-!
# Generalized density of a Bogoliubov vacuum

## Main results

* `generalizedRDM_blocks` gives the four blocks for a unit vector.
* `IsBogoliubovVacuum.projector` proves idempotence in the original modes.
-/

namespace QM.ManyBody

open Matrix
open scoped ComplexOrder
noncomputable section

/-- Block matrix in the order of the doubled field (annihilators first). -/
def nambuMatrix {ι : Type*} [DecidableEq ι] (γ α : Matrix ι ι ℂ) :=
  fromBlocks γ αᴴ α (1 - γᵀ)

variable {M : ℕ}

local notation "Modes" => Fin M ⊕ Fin M

/-- Density operator of a Fock vector. -/
def fockDensity (Ψ : Fock M) : FockOp M := vecMulVec Ψ.ofLp (star Ψ.ofLp)

lemma trace_fockDensity {Ψ : Fock M} (h : ‖Ψ‖ = 1) :
    (fockDensity Ψ).trace = 1 := by
  rw [fockDensity, trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_one_of_norm_eq_one h]

private lemma normal (Ψ : Fock M) (i j : Fin M) :
    (fockDensity Ψ * (cre i * ann j)).trace = rdm1 Ψ i j := by
  rw [trace_mul_comm, fockDensity, mul_vecMulVec, trace_vecMulVec, ← mulVec_mulVec,
    rdm1, EuclideanSpace.inner_eq_star_dotProduct]
  rfl

/-- The pairing convention places the anomalous expectation in the lower left. -/
theorem generalizedRDM_blocks {Ψ : Fock M} (h : ‖Ψ‖ = 1) :
    generalizedRDM (fockDensity Ψ) = nambuMatrix (rdm1 Ψ) (pairingMatrix (fockDensity Ψ)) := by
  have hh := (generalizedRDM_posSemidef (posSemidef_vecMulVec_self_star Ψ.ofLp)).isHermitian
  ext (i | i) (j | j)
  · simpa [generalizedRDM, nambuMatrix, doubledField, ann] using normal Ψ i j
  · exact (hh.apply (.inl i) (.inr j)).symm
  · rfl
  · change (fockDensity Ψ * (ann i * cre j)).trace = (1 - (rdm1 Ψ)ᵀ) i j
    rw [Matrix.sub_apply, Matrix.one_apply, transpose_apply, ← normal, eq_sub_iff_add_eq,
      ← trace_add, ← Matrix.mul_add, ann_mul_cre_add]
    split <;> simp [trace_fockDensity h]

/-- Row action of a matrix on the doubled field. -/
def rotatedField (U : Matrix (Modes) (Modes) ℂ) (a : Modes) : FockOp M :=
  ∑ i, U a i • doubledField i

/-- The transformed field has adjoint halves, and its first half annihilates the state. -/
structure IsBogoliubovVacuum (Ψ : Fock M) (U : Matrix (Modes) (Modes) ℂ) : Prop where
  unit : ‖Ψ‖ = 1
  unitary : U ∈ unitaryGroup (Modes) ℂ
  adjoint : ∀ i, rotatedField U (.inr i) = (rotatedField U (.inl i))ᴴ
  annihilate : ∀ i, rotatedField U (.inl i) *ᵥ Ψ.ofLp = 0

variable {U : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ}

/-- The anticommutator of arbitrary rows gives their Gram coefficient. -/
lemma rotated_car_entry (U : Matrix (Modes) (Modes) ℂ) (a b : Modes) :
    (rotatedField U a)ᴴ * rotatedField U b + rotatedField U b * (rotatedField U a)ᴴ =
      ((Uᵀ)ᴴ * Uᵀ) a b • (1 : FockOp M) := by
  unfold rotatedField
  rw [conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib]
  have step (i : Modes) :
      (U a i • doubledField i)ᴴ * (∑ j, U b j • doubledField j) +
      (∑ j, U b j • doubledField j) * (U a i • doubledField i)ᴴ =
      (star (U a i) * U b i) • (1 : FockOp M) := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
      Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, doubledField_car,
      smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_smul]
  simp_rw [step]
  rw [← Finset.sum_smul]
  simp [Matrix.mul_apply]

/-- Unitary changes of rows preserve the mixed CAR. -/
lemma rotated_car (hu : U ∈ unitaryGroup (Modes) ℂ) (a b : Modes) :
    (rotatedField U a)ᴴ * rotatedField U b + rotatedField U b * (rotatedField U a)ᴴ =
      if a = b then 1 else 0 := by
  have h : (Uᵀ)ᴴ * Uᵀ = 1 := by
    have he : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
    rw [transpose_conjTranspose, ← conjTranspose_transpose, ← transpose_mul, he, transpose_one]
  rw [rotated_car_entry, h, Matrix.one_apply]
  split <;> simp

/-- The doubled density in the transformed field basis. -/
lemma change_modes (ρ : FockOp M) (a b : Modes) :
    ((Uᵀ)ᴴ * generalizedRDM ρ * Uᵀ) a b =
      (ρ * ((rotatedField U a)ᴴ * rotatedField U b)).trace := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, rotatedField, rotatedField, conjTranspose_sum,
    Matrix.sum_mul, Matrix.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum, Matrix.mul_sum, Matrix.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [conjTranspose_apply, transpose_apply, conjTranspose_smul, generalizedRDM,
    Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
  ring

variable {Ψ : Fock M}

private lemma rotated_gram (h : IsBogoliubovVacuum Ψ U) :
    (Uᵀ)ᴴ * generalizedRDM (fockDensity Ψ) * Uᵀ =
      fromBlocks (0 : Matrix (Fin M) (Fin M) ℂ) 0 0 (1 : Matrix (Fin M) (Fin M) ℂ) := by
  have right (A : FockOp M) (i : Fin M) :
      (fockDensity Ψ * (A * rotatedField U (.inl i))).trace = 0 := by
    rw [trace_mul_comm, fockDensity, mul_vecMulVec, ← mulVec_mulVec, h.annihilate]
    simp
  have left (i : Fin M) (B : FockOp M) :
      (fockDensity Ψ * ((rotatedField U (.inl i))ᴴ * B)).trace = 0 := by
    rw [trace_mul_comm, fockDensity, mul_vecMulVec, trace_vecMulVec, ← mulVec_mulVec,
      dotProduct_comm, dotProduct_mulVec, ← star_mulVec, h.annihilate]
    simp
  ext (i | i) (j | j) <;> rw [change_modes]
  · exact right _ _
  · exact left _ _
  · exact right _ _
  · rw [fromBlocks_apply₂₂, Matrix.one_apply, h.adjoint, h.adjoint, conjTranspose_conjTranspose]
    have he := rotated_car h.unitary (.inl j) (.inl i)
    rw [add_comm, ← eq_sub_iff_add_eq] at he
    rw [he, Matrix.mul_sub, trace_sub, right, sub_zero]
    simp only [Sum.inl.injEq, eq_comm (a := j)]
    split <;> simp [trace_fockDensity h.unit]

/-- Every Bogoliubov vacuum has an idempotent generalized density, even with pairing. -/
theorem IsBogoliubovVacuum.projector (h : IsBogoliubovVacuum Ψ U) :
    generalizedRDM (fockDensity Ψ) * generalizedRDM (fockDensity Ψ) =
      generalizedRDM (fockDensity Ψ) := by
  have hi : Uᵀ * (Uᵀ)ᴴ = 1 := by
    have hu : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp h.unitary
    rw [transpose_conjTranspose, ← conjTranspose_transpose, ← transpose_mul, hu, transpose_one]
  let P := (Uᵀ)ᴴ * generalizedRDM (fockDensity Ψ) * Uᵀ
  have hp : P * P = P := by
    unfold P
    rw [rotated_gram h, fromBlocks_multiply]
    simp
  have he : generalizedRDM (fockDensity Ψ) = Uᵀ * P * (Uᵀ)ᴴ := by
    unfold P
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi, Matrix.one_mul, Matrix.mul_assoc,
      hi, Matrix.mul_one]
  rw [he]
  simp only [Matrix.mul_assoc]
  have hi' : (Uᵀ)ᴴ * Uᵀ = 1 := mul_eq_one_comm.mp hi
  rw [← Matrix.mul_assoc (Uᵀ)ᴴ, hi', Matrix.one_mul, ← Matrix.mul_assoc P, hp]

end

end QM.ManyBody
