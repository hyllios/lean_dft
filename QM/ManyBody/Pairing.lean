/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Matrix.Order
import QM.ManyBody.RDM2

/-!
# The fermionic pairing matrix and generalized one-body density matrix

## Main results

* `pairingMatrix_transpose` gives the antisymmetry of the anomalous expectation.
* `pairingMatrix_eq_zero_of_commute` gives its vanishing in number-conserving states.
* `generalizedRDM_posSemidef` and `one_sub_generalizedRDM_posSemidef` give both Pauli bounds
  for the doubled field, including in states with nonzero pairing.
-/

namespace QM.ManyBody

open Matrix

variable {M : ℕ}

/-- The pairing matrix with entries ⟨cᵢ cⱼ⟩ in the indicated operator order. -/
noncomputable def pairingMatrix (ρ : FockOp M) : Matrix (Fin M) (Fin M) ℂ :=
  fun i j => (ρ * (ann i * ann j)).trace

/-- Exchanging the two annihilation operators negates the pairing matrix entry. -/
theorem pairingMatrix_transpose (ρ : FockOp M) : (pairingMatrix ρ)ᵀ = -pairingMatrix ρ := by
  ext i j
  change (ρ * (ann j * ann i)).trace = -(ρ * (ann i * ann j)).trace
  rw [ann_mul_ann_eq j i, mul_neg, trace_neg]

/-- A state commuting with total particle number has zero anomalous expectation. -/
theorem pairingMatrix_eq_zero_of_commute {ρ : FockOp M} (hρ : Commute ρ numTot) :
    pairingMatrix ρ = 0 := by
  ext i j
  let P := ann i * ann j
  have hlower : numTot * P = P * numTot - P - P := by
    dsimp [P]
    rw [← mul_assoc, numTot_mul_ann, sub_mul, mul_assoc, numTot_mul_ann, Matrix.mul_sub,
      ← mul_assoc]
  have hcycle : (ρ * (numTot * P)).trace = (ρ * (P * numTot)).trace := by
    rw [← mul_assoc, hρ.eq, mul_assoc, trace_mul_comm numTot, mul_assoc]
  rw [hlower, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub] at hcycle
  change (ρ * P).trace = 0
  linear_combination -hcycle / 2

/-- The doubled field, with annihilators indexed by the left summand and creators by the right. -/
def doubledField : Fin M ⊕ Fin M → FockOp M := Sum.elim ann cre

/-- The generalized one-body density matrix Γₐᵦ = Tr(ρ dₐ† dᵦ) for the doubled field d. -/
noncomputable def generalizedRDM (ρ : FockOp M) : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ :=
  fun a b => (ρ * ((doubledField a)ᴴ * doubledField b)).trace

/-- In this field order the lower-left block is the pairing matrix ⟨cᵢ cⱼ⟩. -/
theorem generalizedRDM_inr_inl (ρ : FockOp M) (i j : Fin M) :
    generalizedRDM ρ (.inr i) (.inl j) = pairingMatrix ρ i j := rfl

/-- The doubled field satisfies the mixed canonical anticommutation relation. -/
lemma doubledField_car (a b : Fin M ⊕ Fin M) :
    (doubledField a)ᴴ * doubledField b + doubledField b * (doubledField a)ᴴ =
      if a = b then 1 else 0 := by
  cases a with
  | inl i =>
    cases b with
    | inl j => simpa [doubledField, ann, add_comm, eq_comm] using ann_mul_cre_add j i
    | inr j => simpa [doubledField, ann] using cre_mul_cre_add i j
  | inr i =>
    cases b with
    | inl j => simpa [doubledField, ann] using ann_mul_ann_add i j
    | inr j => simpa [doubledField, ann] using ann_mul_cre_add i j

open scoped ComplexOrder

open scoped MatrixOrder in
private lemma trace_gram_posSemidef {ι : Type*} {ρ : FockOp M}
    (hρ : ρ.PosSemidef) (D : ι → FockOp M) :
    (of fun a b => (ρ * ((D a)ᴴ * D b)).trace).PosSemidef := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hρ.nonneg
  let K : Matrix (Finset (Fin M) × Finset (Fin M)) ι ℂ :=
    fun p a => (D a * B) p.2 p.1
  suffices (of fun a b => (B * star B * ((D a)ᴴ * D b)).trace) = Kᴴ * K by
    rw [this]
    exact posSemidef_conjTranspose_mul_self K
  ext a b
  have hcycle : (B * star B * ((D a)ᴴ * D b)).trace =
      ((D a * B)ᴴ * (D b * B)).trace := by
    rw [mul_assoc B, trace_mul_comm B, conjTranspose_mul, star_eq_conjTranspose]
    simp only [mul_assoc]
  rw [of_apply, hcycle, Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

/-- Positivity of the generalized one-body density matrix requires only positivity of ρ. -/
theorem generalizedRDM_posSemidef {ρ : FockOp M} (hρ : ρ.PosSemidef) :
    (generalizedRDM ρ).PosSemidef :=
  trace_gram_posSemidef hρ doubledField

/-- For a normalized state, the generalized one-body density matrix is bounded above by I. -/
theorem one_sub_generalizedRDM_posSemidef {ρ : FockOp M} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (1 - generalizedRDM ρ).PosSemidef := by
  have h := (trace_gram_posSemidef hρ (fun a => (doubledField a)ᴴ)).transpose
  convert h using 1
  ext a b
  simp only [Matrix.sub_apply, Matrix.one_apply, generalizedRDM, transpose_apply, of_apply,
    conjTranspose_conjTranspose]
  have hsum := congrArg (fun A : FockOp M => (ρ * A).trace) (doubledField_car a b)
  simp only [Matrix.mul_add, trace_add] at hsum
  split_ifs at hsum ⊢ <;> simp only [mul_one, htr, mul_zero, trace_zero] at hsum <;>
    linear_combination -hsum

end QM.ManyBody
