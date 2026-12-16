/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Spinor.Schur
import DFT.Lattice.Bridge.Spinor.Complement

/-!
# Constructing fields when the hopping overlap is positive

Match the left eigenvalue equation with one positive rank-one term.
The unoccupied direction can then be raised independently.

## Main results

* `interpolate` sends one spinor to another with a positive definite matrix.
* `state_iff` characterizes all ground rays attainable by local fields.
-/

namespace DFT.Lattice.Bridge.Spinor

noncomputable section
open Matrix Current
open scoped ComplexConjugate ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B T : Matrix ι ι ℂ} {x y : ι → ℂ}

omit [DecidableEq ι] in
lemma kernel_add (ha : A.PosSemidef) (hb : B.PosSemidef) (h : (A + B) *ᵥ x = 0) :
    A *ᵥ x = 0 := by
  apply ha.dotProduct_mulVec_zero_iff.mp
  have he := (ha.add hb).dotProduct_mulVec_zero_iff.mpr h
  rw [add_mulVec,dotProduct_add] at he
  exact le_antisymm (he ▸ le_add_of_nonneg_right (hb.dotProduct_mulVec_nonneg x))
    (ha.dotProduct_mulVec_nonneg x)

omit [DecidableEq ι] in
theorem interpolate (hx : x ≠ 0) (h : 0 < star x ⬝ᵥ y) :
    ∃ A : Matrix ι ι ℂ, A.PosDef ∧ A *ᵥ x = y := by
  classical
  let C := (star x ⬝ᵥ y)⁻¹ • block y
  have hc : C.PosSemidef := (block_ps y).smul (inverse_ps h.le)
  have he : (complement x + C) *ᵥ x = y := by
    have hs : star (star x ⬝ᵥ y) = star x ⬝ᵥ y := IsSelfAdjoint.of_nonneg h.le
    rw [← star_dotProduct] at hs
    rw [add_mulVec, complement_zero hx, zero_add]
    unfold C
    rw [smul_mulVec, block_apply, hs, smul_smul, inv_mul_cancel₀ h.ne', one_smul]
  have hp := (complement_ps hx).add hc
  refine ⟨_,PosDef.of_dotProduct_mulVec_pos hp.isHermitian (fun v hv => ?_),he⟩
  apply lt_of_le_of_ne' (hp.dotProduct_mulVec_nonneg v)
  intro hh
  have hk := hp.dotProduct_mulVec_zero_iff.mp hh
  obtain ⟨a,rfl⟩ := (simple_kernel.mp (simple_complement hx)).2.2 _
    (kernel_add (complement_ps hx) hc hk)
  rw [mulVec_smul, he] at hk
  rcases smul_eq_zero.mp hk with rfl | hy
  · exact hv (zero_smul _ _)
  simp [hy] at h

omit [DecidableEq ι] in
theorem state_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    (∃ A B, Simple (ham A B T) (Sum.elim x y)) ↔ 0 < star x ⬝ᵥ T *ᵥ y := by
  classical
  constructor
  · rintro ⟨A,B,h⟩
    exact positive_overlap hx hy h
  intro h
  obtain ⟨A,ha,he⟩ := interpolate hx h
  refine ⟨A,complement y + Tᴴ * A⁻¹ * T,(fields hy).mpr ⟨ha,he,?_⟩⟩
  rw [add_sub_cancel_right]
  exact simple_complement hy

end

end DFT.Lattice.Bridge.Spinor
