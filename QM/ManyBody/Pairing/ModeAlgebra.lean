/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.QuadraticFermions

/-!
# Natural modes of a generalized fermionic density matrix

A unitary change of all doubled fields need not give paired adjoint rows.
Their anticommutator matrix records the resulting redundancy.

## Main results

* `anticommutator` and `expand` relate a natural mode to adjoint modes.
* `partners` shows that only complementary occupations can couple.
-/

namespace QM.ManyBody.Nambu

open Matrix
noncomputable section

variable {M : ℕ}
local notation "I" => Fin M ⊕ Fin M
local notation "Mat" => Matrix (I) (I) ℂ
local notation "Op" => FockOp M

/-- Particle–hole constraint for the convention Gᵢⱼ = ⟨dᵢ† dⱼ⟩. -/
def Compatible (G : Mat) : Prop :=
  ∀ i j, G i j + G j.swap i.swap = if i = j then 1 else 0

/-- Columns of V give coefficients of the natural modes. -/
def mode (V : Mat) (i : I) := rotatedField Vᵀ i

/-- The symmetric anticommutator coefficients. -/
def overlap (V : Mat) (i j : I) := ∑ k, V k i * V k.swap j

lemma adj (i : I) : (doubledField i)ᴴ = doubledField i.swap := by
  cases i <;> simp [doubledField, ann]

lemma car (i j : I) : doubledField i * doubledField j + doubledField j * doubledField i =
    if i.swap = j then 1 else 0 := by
  simpa only [adj, Sum.swap_swap] using doubledField_car i.swap j

lemma anticommutator (V : Mat) (i j : I) :
    mode V i * mode V j + mode V j * mode V i = overlap V i j • (1 : Op) := by
  simp only [mode, rotatedField, transpose_apply]
  rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib, overlap, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, Matrix.mul_sum,
    Matrix.sum_mul, ← Finset.sum_add_distrib]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, car, smul_ite,
    smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_smul]

variable {V G : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ}
  (hu : V ∈ unitaryGroup (Fin M ⊕ Fin M) ℂ)

include hu in
lemma mixed (i j : I) : (mode V i)ᴴ * mode V j + mode V j * (mode V i)ᴴ =
    if i = j then 1 else 0 := by
  have he : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp hu
  rw [mode, mode, rotated_car_entry, transpose_transpose, he, Matrix.one_apply]
  split <;> simp

include hu in
lemma expand (j : I) : ∑ i, overlap V i j • (mode V i)ᴴ = mode V j := by
  have he : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hu
  have h (k l : I) : ∑ i, V k i * star (V l i) = if k = l then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun he k) l
  simp only [overlap, mode, rotatedField, transpose_apply, conjTranspose_sum, conjTranspose_smul,
    adj, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hc (l : I) : (∑ i, (∑ k, V k i * V k.swap j) * star (V l i)) = V l.swap j := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_right_comm (V _ _) (V _ j), ← Finset.sum_mul, h]
    simp
  simp_rw [← Finset.sum_smul, hc]
  exact Equiv.sum_comp (Equiv.sumComm (Fin M) (Fin M)) (fun k => V k j • doubledField k)

/-- The eigenvector equation with the natural modes in columns. -/
def Diagonalizes (G V : Mat) (p : (I) → ℝ) : Prop :=
  ∀ i k, ∑ l, G k l * V l i = (p i : ℂ) * V k i

lemma eigenbasis (hG : G.IsHermitian) :
    Diagonalizes G hG.eigenvectorUnitary hG.eigenvalues := by
  intro i k
  have he := congrFun (hG.mulVec_eigenvectorBasis i) k
  simpa [Matrix.mulVec, dotProduct, Complex.real_smul] using he

/-- Adjoint mixing is confined to complementary eigenvalues, also for repeated levels. -/
lemma partners {p : (I) → ℝ} (hc : Compatible G) (hd : Diagonalizes G V p)
    (i j : I) (hn : overlap V i j ≠ 0) : p i + p j = 1 := by
  have he : ((p i : ℂ) + p j) * overlap V i j = 1 * overlap V i j := by
    have ha : (p i : ℂ) * overlap V i j =
        ∑ k, ∑ l, G k l * V l i * V k.swap j := by
      unfold overlap
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_mul, hd, mul_assoc]
    have hb : (p j : ℂ) * overlap V i j =
        ∑ k : I, ∑ l : I, G l.swap k.swap * V l i * V k.swap j := by
      rw [Finset.sum_comm]
      unfold overlap
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      have h := Equiv.sum_comp (Equiv.sumComm (Fin M) (Fin M))
        (fun k => G l.swap k * V k j)
      change (∑ k : I, G l.swap k.swap * V k.swap j) = _ at h
      rw [hd] at h
      simp_rw [mul_right_comm _ (V l i), ← Finset.sum_mul, h]
      ring
    rw [add_mul, ha, hb, ← Finset.sum_add_distrib, one_mul, overlap]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_add_distrib]
    simp_rw [← add_mul, hc k _]
    simp
  exact_mod_cast mul_right_cancel₀ hn he

end
end QM.ManyBody.Nambu
