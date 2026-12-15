/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Pairing.ModeAlgebra

/-!
# Quadratic generators in the doubled field

## Main results

* `generator_action` recovers the field commutator.
* `generator_odd` is particle–hole antisymmetry.
* `reconstruct` recovers the Hamiltonian up to a scalar.
-/

namespace QM.ManyBody.Nambu
open Matrix
noncomputable section

variable {M : ℕ}
local notation "I" => Fin M ⊕ Fin M
local notation "Mat" => Matrix (I) (I) ℂ
local notation "Op" => FockOp M

private def coefficients (H : Op) : Mat := fun i j =>
    let A := doubledField j * H - H * doubledField j
    ((doubledField i)ᴴ * A + A * (doubledField i)ᴴ) ∅ ∅

/-- Coefficient matrix of the commutator [dⱼ,H]. -/
def generator : Op →ₗ[ℂ] Mat where
  toFun := coefficients
  map_add' H K := by
    ext i j
    rw [Matrix.add_apply]
    unfold coefficients
    simp only [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm, Matrix.add_apply]
    abel
  map_smul' z H := by
    ext i j
    rw [Matrix.smul_apply]
    unfold coefficients
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ← smul_add,
      Matrix.smul_apply, RingHom.id_apply]

lemma generator_apply (H : Op) (i j : I) :
    generator H i j =
      ((doubledField i)ᴴ * (doubledField j * H - H * doubledField j) +
      (doubledField j * H - H * doubledField j) * (doubledField i)ᴴ) ∅ ∅ := rfl

lemma generator_one : generator (1 : Op) = 0 := by
  ext i j
  simp [generator_apply]

private lemma pair_action (a b j : I) :
    doubledField j * (doubledField a * doubledField b) -
      doubledField a * doubledField b * doubledField j =
    (if a.swap = j then doubledField b else 0) -
      (if b.swap = j then doubledField a else 0) := by
  have he : doubledField j * (doubledField a * doubledField b) -
      doubledField a * doubledField b * doubledField j =
      (doubledField a * doubledField j + doubledField j * doubledField a) * doubledField b -
      doubledField a * (doubledField b * doubledField j + doubledField j * doubledField b) := by
    noncomm_ring
  rw [he, car, car, ite_mul, mul_ite, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_zero]

lemma generator_pair (a b i j : I) :
    generator (doubledField a * doubledField b) i j =
      (if a.swap = j then (if i = b then 1 else 0) else 0) -
      (if b.swap = j then (if i = a then 1 else 0) else 0) := by
  rw [generator_apply, pair_action, Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_comm]
  split <;> split <;> simp [doubledField_car] <;> split_ifs <;> simp

lemma generator_action {H : Op} (h : QuadraticFermion H) (j : I) :
    doubledField j * H - H * doubledField j = ∑ i, generator H i j • doubledField i := by
  induction h with
  | one => simp [generator_one]
  | pair a b =>
    rw [pair_action]
    simp only [generator_pair, sub_smul, Finset.sum_sub_distrib]
    split <;> split <;> simp [*, ite_smul]
  | add _ _ h₁ h₂ =>
    rw [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm, h₁, h₂]
    simp [add_smul, Finset.sum_add_distrib]
  | smul z _ h =>
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, h]
    simp [Finset.smul_sum, smul_smul]

lemma generator_odd {H : Op} (h : QuadraticFermion H) (i j : I) :
    generator H i j = -generator H j.swap i.swap := by
  induction h with
  | one => simp [generator_one]
  | pair a b =>
    have he (k l : I) : k = l.swap ↔ k.swap = l :=
      ⟨by rintro rfl; simp, fun hh => by rw [← hh, Sum.swap_swap]⟩
    simp only [generator_pair, he a.swap i, he b.swap i, ← he j b, ← he j a]
    simp only [Sum.swap_swap, neg_sub]
    simp only [eq_comm]
    split_ifs <;> simp
  | add _ _ ha hb => simp [ha, hb, add_comm]
  | smul z _ ha => simp [ha]

/-- The factor 1/2 removes the redundancy of doubled modes. -/
def lift : Mat →ₗ[ℂ] Op where
  toFun B := (2⁻¹ : ℂ) • ∑ j, ∑ i, B i j • ((doubledField j)ᴴ * doubledField i)
  map_add' A B := by simp [add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' c B := by simp [Finset.smul_sum, smul_smul, mul_left_comm]

lemma lift_hermitian {B : Mat} (h : B.IsHermitian) : (lift B).IsHermitian := by
  simp only [IsHermitian, lift, LinearMap.coe_mk, AddHom.coe_mk, conjTranspose_smul,
    conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, star_inv₀, star_ofNat,
    h.apply]
  rw [Finset.sum_comm]

lemma lift_pair (a b : I) :
    lift (generator (doubledField a * doubledField b)) =
      (2⁻¹ : ℂ) • (doubledField a * doubledField b - doubledField b * doubledField a) := by
  simp only [lift, LinearMap.coe_mk, AddHom.coe_mk, generator_pair, sub_smul,
    Finset.sum_sub_distrib, ite_smul, zero_smul, one_smul]
  simp [adj]

theorem reconstruct {H : Op} (h : QuadraticFermion H) :
    ∃ c : ℂ, H = lift (generator H) + c • (1 : Op) := by
  induction h with
  | one => exact ⟨1, by simp [generator_one]⟩
  | pair a b =>
    refine ⟨if a.swap = b then 2⁻¹ else 0, ?_⟩
    rw [lift_pair, show (if a.swap = b then (2⁻¹ : ℂ) else 0) • (1 : Op) =
      (2⁻¹ : ℂ) • (if a.swap = b then (1 : Op) else 0) by split <;> simp,
      ← car]
    module
  | add _ _ h₁ h₂ =>
    obtain ⟨c, hc⟩ := h₁
    obtain ⟨d, hd⟩ := h₂
    exact ⟨c + d, by rw [map_add, map_add, add_smul, add_add_add_comm, ← hc, ← hd]⟩
  | smul z _ h =>
    obtain ⟨c, hc⟩ := h
    exact ⟨z * c, by rw [map_smul, map_smul, ← smul_smul, ← smul_add, ← hc]⟩

lemma generator_basis {H : Op} {V : Mat} {e : (I) → ℝ}
    (h : ∀ j, H * mode V j - mode V j * H = ((-e j : ℝ) : ℂ) • mode V j) :
    Diagonalizes (generator H) V e := by
  intro j i
  have he : mode V j * H - H * mode V j = (e j : ℂ) • mode V j := by
    rw [← neg_sub, h, Complex.ofReal_neg, neg_smul, neg_neg]
  have ha : (doubledField i)ᴴ * mode V j + mode V j * (doubledField i)ᴴ =
      V i j • (1 : Op) := by
    simp only [mode, rotatedField, transpose_apply, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.smul_mul, Matrix.mul_smul, ← Finset.sum_add_distrib, ← smul_add, doubledField_car]
    simp [smul_ite]
  have hg := congrArg (fun A : Op => (doubledField i)ᴴ * A + A * (doubledField i)ᴴ) he
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ha] at hg
  simp only [mode, rotatedField, transpose_apply, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.smul_mul, ← Finset.sum_sub_distrib, ← smul_sub, ← Finset.sum_add_distrib,
    ← smul_add] at hg
  have hk := congrFun (congrFun hg ∅) ∅
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hk
  simpa only [generator_apply, mul_comm (V _ j)] using hk

end
end QM.ManyBody.Nambu
