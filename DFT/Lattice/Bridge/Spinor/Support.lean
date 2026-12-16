/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Spinor.Data

/-!
# Local spin support of a ground ensemble

A positive density matrix has no coherence into a zero mode of
either diagonal block. Apply this twice, first to the density and
then to a diagonal block of the shifted Hamiltonian.

## Main results

* `forbidden` forces both hopping images to vanish at zero overlap.
-/

namespace DFT.Lattice.Bridge.Spinor

noncomputable section
open Matrix Current
open scoped ComplexConjugate ComplexOrder

variable {ι : Type*} [Fintype ι]

variable {A B C D T : Matrix ι ι ℂ} {x y : ι → ℂ}

lemma support (h : (fromBlocks A C D B).PosSemidef) (hx : A *ᵥ x = 0) :
    D *ᵥ x = 0 := by
  let v : ι ⊕ ι → ℂ := Sum.elim x 0
  have he : fromBlocks A C D B *ᵥ v = Sum.elim (0 : ι → ℂ) (D *ᵥ x) := by
    rw [fromBlocks_mulVec, show v ∘ Sum.inl = x from rfl, show v ∘ Sum.inr = 0 from rfl,
      hx, mulVec_zero, mulVec_zero, add_zero, add_zero]
  have hk : fromBlocks A C D B *ᵥ v = 0 := by
    apply h.dotProduct_mulVec_zero_iff.mp
    rw [he]
    simp [v, dotProduct, Fintype.sum_sum_type]
  rw [he] at hk
  exact funext fun i => congrFun hk (.inr i)

def density (x y : ι → ℂ) (C : Matrix ι ι ℂ) :=
  fromBlocks (block x) C Cᴴ (block y)

omit [Fintype ι] in
lemma switch (h : (density x y C).PosSemidef) : (density y x Cᴴ).PosSemidef := by
  rw [density, conjTranspose_conjTranspose]
  simpa only [density, fromBlocks_submatrix_sum_swap_sum_swap] using h.submatrix Sum.swap

lemma kill_image (hy : y ≠ 0) (hp : A.PosSemidef) (hr : (density x y C).PosSemidef)
    (he : A * C = T * block y) (hz : star x ⬝ᵥ T *ᵥ y = 0) : T *ᵥ y = 0 := by
  have hc : Cᴴ *ᵥ T *ᵥ y = 0 := support hr (by rw [block_apply, hz, zero_smul])
  have ha : A *ᵥ C *ᵥ y = (star y ⬝ᵥ y) • T *ᵥ y := by
    rw [mulVec_mulVec, he, ← mulVec_mulVec, block_apply, mulVec_smul]
  have hk : A *ᵥ C *ᵥ y = 0 := by
    apply hp.dotProduct_mulVec_zero_iff.mp
    rw [ha, dotProduct_smul, star_mulVec, ← dotProduct_mulVec, hc, dotProduct_zero, smul_zero]
  rw [ha] at hk
  exact (smul_eq_zero.mp hk).resolve_left (dotProduct_star_self_pos_iff.mpr hy).ne'

theorem forbidden (hx : x ≠ 0) (hy : y ≠ 0) (hp : (ham A B T).PosSemidef)
    (hr : (density x y C).PosSemidef) (h : ham A B T * density x y C = 0)
    (hz : star x ⬝ᵥ T *ᵥ y = 0) : Tᴴ *ᵥ x = 0 ∧ T *ᵥ y = 0 := by
  rw [ham, density, fromBlocks_multiply, conjTranspose_neg] at h
  have hl := congrArg Matrix.toBlocks₂₁ h
  have hh := congrArg Matrix.toBlocks₁₂ h
  change -Tᴴ * block x + B * Cᴴ = 0 at hl
  change A * C + -T * block y = 0 at hh
  rw [neg_mul, add_comm, ← sub_eq_add_neg, sub_eq_zero] at hl
  rw [neg_mul, ← sub_eq_add_neg, sub_eq_zero] at hh
  refine ⟨kill_image hx (hp.submatrix Sum.inr) (switch hr) hl ?_,
    kill_image hy (hp.submatrix Sum.inl) hr hh hz⟩
  rw [star_dotProduct, star_mulVec, ← dotProduct_mulVec, conjTranspose_conjTranspose,
    hz,star_zero]

end

end DFT.Lattice.Bridge.Spinor
