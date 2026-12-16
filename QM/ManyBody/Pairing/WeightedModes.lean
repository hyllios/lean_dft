/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Pairing.ProjectorInverse
import QM.ManyBody.Pairing.Generator

/-!
# Quadratic penalties in nonorthogonal empty modes

The columns of V need not form a basis. A vector killed by all
these modes is killed by every linear combination, and a realizing
state of G is killed by all columns in the nullspace of G.

## Main results

* `combine_modes` propagates a common kernel along column combinations.
* `empty_of_null` annihilates a state by arbitrary empty modes.
* `generator_penalty` computes the doubled one-body generator.
-/

namespace QM.ManyBody.Nambu

noncomputable section
open Matrix
open scoped ComplexOrder

variable {M : ℕ}
local notation "I" => Fin M ⊕ Fin M
local notation "Mat" => Matrix (I) (I) ℂ

theorem combine_modes {V : Mat} (A : Mat) {x : Finset (Fin M) → ℂ}
    (h : ∀ i, mode V i *ᵥ x = 0) (j : I) : mode (V*A) j *ᵥ x = 0 := by
  have he : mode (V*A) j = ∑ k, A k j • mode V k := by
    simp only [mode, rotatedField, transpose_apply, Matrix.mul_apply, Finset.sum_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [he, Matrix.sum_mulVec]
  simp only [smul_mulVec, h, smul_zero, Finset.sum_const_zero]

theorem empty_of_null {V : Mat} {Ψ : Fock M}
    (h : generalizedRDM (fockDensity Ψ) * V = 0) (i : I) :
    mode V i *ᵥ Ψ.ofLp = 0 := by
  have he := change_modes (U := Vᵀ) (fockDensity Ψ) i i
  rw [transpose_transpose, Matrix.mul_assoc, h, Matrix.mul_zero, Matrix.zero_apply] at he
  let A := mode V i
  change 0 = (fockDensity Ψ * (Aᴴ * A)).trace at he
  rw [trace_mul_comm, fockDensity, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at he
  exact (conjTranspose_mul_self_mulVec_eq_zero _ _).mp
    ((posSemidef_conjTranspose_mul_self A).dotProduct_mulVec_zero_iff.mp he.symm)

theorem generator_penalty (V : Mat) (i j : I) :
    generator (penalty V Finset.univ) i j =
      (V*Vᴴ) i j - (V*Vᴴ) j.swap i.swap := by
  simp only [penalty,mode,rotatedField,conjTranspose_sum,conjTranspose_smul,adj,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, map_sum,
    map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, generator_pair,
    transpose_apply, Sum.swap_swap, Matrix.mul_apply, conjTranspose_apply,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hs (a b : I) : a.swap = b ↔ a = b.swap :=
    ⟨fun h => by rw [← h,Sum.swap_swap],fun h => by rw [h,Sum.swap_swap]⟩
  have ht (a : I) : i = a.swap ↔ a = i.swap := by rw [eq_comm,hs]
  simp only [mul_sub, Finset.sum_sub_distrib, hs, ht, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

end

end QM.ManyBody.Nambu
