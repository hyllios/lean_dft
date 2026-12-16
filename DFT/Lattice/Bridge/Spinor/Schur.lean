/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Spinor.Kernel

/-!
# All site fields for a fixed simple ground spinor

Eliminate the left spinor with a positive definite left block.
The right residual has exactly one ground ray.

## Main results

* `fields` gives necessary and sufficient conditions on both fields.
* `positive_overlap` is the phase and hopping obstruction.
-/

namespace DFT.Lattice.Bridge.Spinor

noncomputable section
open Matrix Current
open scoped ComplexConjugate ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B T : Matrix ι ι ℂ} {x y : ι → ℂ}

omit [DecidableEq ι] in
lemma equations : ham A B T *ᵥ Sum.elim x y = 0 ↔
    A *ᵥ x = T *ᵥ y ∧ B *ᵥ y = Tᴴ *ᵥ x := by
  rw [ham, fromBlocks_mulVec, conjTranspose_neg, neg_mulVec, neg_mulVec, add_comm (-_),
    ← sub_eq_add_neg, ← sub_eq_add_neg]
  change Sum.elim (A *ᵥ x - T *ᵥ y) (B *ᵥ y - Tᴴ *ᵥ x) = 0 ↔ _
  constructor
  · intro h
    exact ⟨sub_eq_zero.mp (funext fun i => congrFun h (.inl i)),
      sub_eq_zero.mp (funext fun i => congrFun h (.inr i))⟩
  rintro ⟨h,k⟩
  rw [h, k, sub_self, sub_self]
  funext i
  cases i <;> rfl

lemma eliminate [Invertible A] : ham A B T *ᵥ Sum.elim x y = 0 ↔
    x = A⁻¹ *ᵥ T *ᵥ y ∧ (B - Tᴴ * A⁻¹ * T) *ᵥ y = 0 := by
  rw [equations, sub_mulVec, sub_eq_zero, ← mulVec_mulVec, ← mulVec_mulVec]
  constructor
  · rintro ⟨h,k⟩
    rw [inv_mulVec_eq_vec h.symm]
    exact ⟨rfl,k⟩
  rintro ⟨rfl,k⟩
  exact ⟨by rw [mulVec_mulVec, mul_inv_of_invertible, one_mulVec],k⟩

theorem fields (hy : y ≠ 0) : Simple (ham A B T) (Sum.elim x y) ↔
    A.PosDef ∧ A *ᵥ x = T *ᵥ y ∧ Simple (B - Tᴴ * A⁻¹ * T) y := by
  have ps (ha : A.PosDef) : (ham A B T).PosSemidef ↔ (B - Tᴴ * A⁻¹ * T).PosSemidef := by
    let := ha.isUnit.invertible
    simpa [ham] using PosDef.fromBlocks₁₁ (-T) B ha
  constructor
  · intro h
    have ha := left_pos hy h
    let := ha.isUnit.invertible
    obtain ⟨hp,he,hu⟩ := simple_kernel.mp h
    refine ⟨ha,(equations.mp he).1,simple_kernel.mpr
      ⟨(ps ha).mp hp,(eliminate.mp he).2,fun v hv => ?_⟩⟩
    obtain ⟨z,hz⟩ := hu (Sum.elim (A⁻¹ *ᵥ T *ᵥ v) v) (eliminate.mpr ⟨rfl,hv⟩)
    exact ⟨z,(pair_eq.mp hz).2⟩
  rintro ⟨ha,hx,hb⟩
  let := ha.isUnit.invertible
  obtain ⟨hp,he,hu⟩ := simple_kernel.mp hb
  have hx' := inv_mulVec_eq_vec hx.symm
  refine simple_kernel.mpr ⟨(ps ha).mpr hp,eliminate.mpr ⟨hx'.symm,he⟩,fun w => ?_⟩
  rw [← Sum.elim_comp_inl_inr w, eliminate]
  rintro ⟨h,k⟩
  obtain ⟨z,hz⟩ := hu _ k
  refine ⟨z,pair_eq.mpr ⟨?_,hz⟩⟩
  rw [h, hz, mulVec_smul, mulVec_smul, hx']

omit [DecidableEq ι] in
theorem positive_overlap (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Simple (ham A B T) (Sum.elim x y)) : 0 < star x ⬝ᵥ T *ᵥ y := by
  rw [← (equations.mp h.2.1).1]
  exact (left_pos hy h).dotProduct_mulVec_pos hx

end

end DFT.Lattice.Bridge.Spinor
