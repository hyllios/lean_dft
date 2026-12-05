/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.ParticleHole
import QM.Green.FixedInteraction

/-!
# Changing from electron to hole coordinates

## Main results

* `HoleTransform.swap_cre` and `HoleTransform.swap_ann` exchange creation and annihilation
  in every orbital, including the Jordan–Wigner signs.
-/

namespace QM.Green.HoleTransform
open Matrix Complex QM.ManyBody
variable {M : ℕ}

private def sign (s : Finset (Fin M)) : ℂ := ∏ i ∈ s, (-1 : ℂ) ^ (i : ℕ)

private lemma sign_sq (s : Finset (Fin M)) : sign s * sign s = 1 := by
  simp [sign, ← Finset.prod_mul_distrib, sign_mul_self]

private def D : FockOp M := diagonal sign

private lemma D_star : (D : FockOp M)ᴴ = D := by
  ext s t
  by_cases hs : s = t
  · subst t; simp [D, sign]
  · simp [D, hs, Ne.symm hs]

private lemma D_sq : (D : FockOp M) * D = 1 := by
  rw [D, diagonal_mul_diagonal]
  simp [sign_sq]

private lemma D_cre (i : Fin M) : D * cre i = ((-1 : ℂ) ^ (i : ℕ)) • (cre i * D) := by
  ext t s
  rw [D, diagonal_mul, Matrix.smul_apply, mul_diagonal]
  by_cases hs : i ∉ s ∧ t = insert i s
  · obtain ⟨hi, rfl⟩ := hs
    simp [cre, hi, sign, Finset.prod_insert, mul_comm, mul_left_comm]
  · simp [cre, hs]

/-- A signed complement that exchanges each creation operator with its annihilator. -/
def swap : FockOp M := ph * D

lemma swap_unit : (swap : FockOp M)ᴴ * swap = 1 := by
  rw [swap, conjTranspose_mul, D_star, ph_isHermitian.eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc ph, ph_mul_ph, one_mul, D_sq]

lemma unit_swap : (swap : FockOp M) * swapᴴ = 1 := by
  rw [swap, conjTranspose_mul, D_star, ph_isHermitian.eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc D, D_sq, one_mul, ph_mul_ph]

lemma swap_cre (i : Fin M) : swap * cre i * swapᴴ = ann i := by
  rw [swap, conjTranspose_mul, D_star, ph_isHermitian.eq, Matrix.mul_assoc ph D,
    D_cre, Matrix.mul_smul, Matrix.smul_mul]
  have e : ph * (cre i * D) * (D * ph) = ph * cre i * ph := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D D ph, D_sq, one_mul]
  rw [e, ph_cre_ph, smul_smul, sign_mul_self, one_smul]

lemma swap_ann (i : Fin M) : swap * ann i * swapᴴ = cre i := by
  have H := congrArg Matrix.conjTranspose (swap_cre i)
  simpa [ann, Matrix.mul_assoc] using H

/-- The transformation on the Hilbert space of configurations. -/
noncomputable abbrev U : Fock M →L[ℂ] Fock M := toFockCLM swap
noncomputable abbrev Uinv : Fock M →L[ℂ] Fock M := toFockCLM swapᴴ

lemma inv_apply (ψ : Fock M) : Uinv (U ψ) = ψ := by
  change (Uinv * U : Fock M →L[ℂ] Fock M) ψ = _
  unfold Uinv U
  rw [← map_mul, swap_unit, map_one, _root_.one_apply_eq_self]

lemma apply_inv (ψ : Fock M) : U (Uinv ψ) = ψ := by
  change (U * Uinv : Fock M →L[ℂ] Fock M) ψ = _
  unfold U Uinv
  rw [← map_mul, unit_swap, map_one, _root_.one_apply_eq_self]

lemma inner_U (ψ φ : Fock M) : inner ℂ (U ψ) (U φ) = inner ℂ ψ φ := by
  have h : (U : Fock M →L[ℂ] Fock M).adjoint = Uinv := by
    change star (toFockCLM swap) = toFockCLM (star swap)
    rw [map_star]
  rw [← ContinuousLinearMap.adjoint_inner_right, h, inv_apply]

lemma norm_U (ψ : Fock M) : ‖U ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_U, ← norm_eq_sqrt_re_inner]


lemma U_cre (i : Fin M) (ψ : Fock M) : U (creOp i ψ) = annOp i (U ψ) := by
  have h := congrArg (fun A : FockOp M => A * swap) (swap_cre i)
  rw [Matrix.mul_assoc (swap * cre i), swap_unit, Matrix.mul_one] at h
  simpa only [map_mul, mul_apply_eq_comp, U, creOp, annOp] using
    congrArg (fun A : FockOp M => toFockCLM A ψ) h

lemma U_ann (i : Fin M) (ψ : Fock M) : U (annOp i ψ) = creOp i (U ψ) := by
  have h := congrArg (fun A : FockOp M => A * swap) (swap_ann i)
  rw [Matrix.mul_assoc (swap * ann i), swap_unit, Matrix.mul_one] at h
  simpa only [map_mul, mul_apply_eq_comp, U, creOp, annOp] using
    congrArg (fun A : FockOp M => toFockCLM A ψ) h

lemma U_nstate {n : ℕ} {ψ : Fock M} (hn : IsNState n ψ) :
    IsNState (M - n) (U ψ) := by
  apply isNState_of_support ((norm_U ψ).trans hn.1)
  intro s hs
  change (swap *ᵥ ψ.ofLp) s = 0
  rw [swap, ← mulVec_mulVec, ph_mulVec, D, mulVec_diagonal]
  have hc : s.card ≤ M := by simpa using Finset.card_le_univ s
  rw [isNState_apply_eq_zero hn (by rw [card_compl_conf]; omega), mul_zero]

lemma inv_nstate {n : ℕ} {ψ : Fock M} (hn : IsNState n ψ) :
    IsNState (M - n) (Uinv ψ) := by
  apply isNState_of_support (by rw [← norm_U, apply_inv, hn.1])
  intro s hs
  change (swapᴴ *ᵥ ψ.ofLp) s = 0
  rw [swap, conjTranspose_mul, D_star, ph_isHermitian.eq, ← mulVec_mulVec,
    D, mulVec_diagonal, ph_mulVec]
  have hc : s.card ≤ M := by simpa using Finset.card_le_univ s
  rw [isNState_apply_eq_zero hn (by rw [card_compl_conf]; omega), mul_zero]

/-- Unitary conjugation to the hole Fock space. -/
noncomputable def transform : FockOp M →ₗ[ℂ] FockOp M where
  toFun X := swap * X * swapᴴ
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp

lemma transform_mul (X Y : FockOp M) : transform (X * Y) = transform X * transform Y := by
  change swap * (X * Y) * swapᴴ = (swap * X * swapᴴ) * (swap * Y * swapᴴ)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc swapᴴ swap, swap_unit, one_mul]

lemma transform_one : transform (1 : FockOp M) = 1 := by
  change swap * 1 * swapᴴ = _
  rw [mul_one, unit_swap]

lemma transform_hermitian {H : FockOp M} (hH : H.IsHermitian) : (transform H).IsHermitian := by
  change (swap * H * swapᴴ)ᴴ = _
  simp [conjTranspose_mul, hH.eq, Matrix.mul_assoc, transform]

lemma intertwine (H : FockOp M) (ψ : Fock M) :
    toFockCLM (transform H) (U ψ) = U (toFockCLM H ψ) := by
  rw [show transform H = swap * H * swapᴴ from rfl, map_mul, map_mul]
  simp only [mul_apply_eq_comp]
  change U (toFockCLM H (Uinv (U ψ))) = _
  rw [inv_apply]

end QM.Green.HoleTransform
