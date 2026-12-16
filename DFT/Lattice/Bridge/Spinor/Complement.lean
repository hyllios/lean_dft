/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Spinor.Kernel

/-!
# The locally unoccupied spin space

Use a rank-one density block with no normalization convention.
Its orthogonal complement gives a field that costs no energy
on the occupied direction.

## Main results

* `simple_complement` identifies the null space exactly.
* `block_apply` evaluates the local density on a test spinor.
-/

namespace DFT.Lattice.Bridge.Spinor

noncomputable section
open Matrix Current
open scoped ComplexConjugate ComplexOrder

variable {ι : Type*} [Fintype ι]

def block (x : ι → ℂ) := vecMulVec x (star x)

variable {x y : ι → ℂ}

lemma block_apply (x y : ι → ℂ) :
    block x *ᵥ y = (star x ⬝ᵥ y) • x := by
  rw [block, vecMulVec_mulVec]
  ext i
  simp [mul_comm]

omit [Fintype ι] in
lemma block_ps (x : ι → ℂ) : (block x).PosSemidef := posSemidef_vecMulVec_self_star x

lemma inverse_ps {z : ℂ} (hz : 0 ≤ z) : 0 ≤ z⁻¹ := by
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp hz
  rw [Complex.nonneg_iff, Complex.inv_re, Complex.inv_im, ← hi]
  exact ⟨div_nonneg hr (Complex.normSq_nonneg _), by simp⟩

variable [DecidableEq ι]

def complement (x : ι → ℂ) : Matrix ι ι ℂ :=
  1 - (star x ⬝ᵥ x)⁻¹ • block x

lemma complement_apply (x y : ι → ℂ) :
    complement x *ᵥ y = y - ((star x ⬝ᵥ x)⁻¹ * (star x ⬝ᵥ y)) • x := by
  rw [complement, sub_mulVec, one_mulVec, smul_mulVec, block_apply, smul_smul]

lemma complement_zero (hx : x ≠ 0) : complement x *ᵥ x = 0 := by
  rw [complement_apply, inv_mul_cancel₀ (dotProduct_star_self_pos_iff.mpr hx).ne',
    one_smul, sub_self]

lemma complement_ps (hx : x ≠ 0) : (complement x).PosSemidef := by
  have he : (complement x).IsHermitian := by
    have hh : IsSelfAdjoint ((star x ⬝ᵥ x)⁻¹) :=
      IsSelfAdjoint.of_nonneg (inverse_ps (dotProduct_star_self_pos_iff.mpr hx).le)
    exact isHermitian_one.sub (IsSelfAdjoint.smul hh (block_ps x).1)
  have heq : (complement x)ᴴ * complement x = complement x := by
    rw [he.eq]
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, complement_apply x (Pi.single i _), mulVec_sub,
      mulVec_smul, complement_zero hx, smul_zero, sub_zero, complement_apply]
  exact heq ▸ posSemidef_conjTranspose_mul_self (complement x)

theorem simple_complement (hx : x ≠ 0) : Simple (complement x) x := by
  refine simple_kernel.mpr ⟨complement_ps hx,complement_zero hx,fun v hv => ?_⟩
  rw [complement_apply,sub_eq_zero] at hv
  exact ⟨_,hv⟩

end

end DFT.Lattice.Bridge.Spinor
