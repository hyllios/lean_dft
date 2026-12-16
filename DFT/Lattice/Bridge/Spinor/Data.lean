/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Spinor.Parent

/-!
# Two local spin matrices and one relative phase

Each occupied local spinor is specified only up to phase.
The hopping fixes their relative phase for a simple ground ray.

## Main results

* `representable` tests the spin matrices directly.
* `relative_phase` gives uniqueness of the ground ray.
-/

namespace DFT.Lattice.Bridge.Spinor

noncomputable section
open Matrix Current
open scoped ComplexConjugate ComplexOrder

variable {ι : Type*} [Fintype ι]

variable {A B T : Matrix ι ι ℂ} {x y u v : ι → ℂ}

omit [Fintype ι] in
lemma block_smul (x : ι → ℂ) (z : ℂ) :
    block (z • x) = (z * conj z) • block x := by
  ext i j
  simp only [block, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
    star_mul, Complex.star_def, Matrix.smul_apply]
  ring

omit [Fintype ι] in
lemma phase_iff [Finite ι] (hx : x ≠ 0) : block u = block x ↔ ∃ z : ℂ, ‖z‖ = 1 ∧ u = z • x := by
  let := Fintype.ofFinite ι
  have hn := (dotProduct_star_self_pos_iff.mpr hx).ne'
  have hb : block x ≠ 0 := by
    intro he
    have hh := block_apply x x
    rw [he, zero_mulVec] at hh
    exact (smul_ne_zero hn hx) hh.symm
  constructor
  · intro h
    have hu : u ≠ 0 := by
      intro hz
      apply hb
      rw [← h,hz]
      ext i j
      simp [block]
    have he := block_apply x u
    rw [← h, block_apply] at he
    have hne := (dotProduct_star_self_pos_iff.mpr hu).ne'
    let z := (star u ⬝ᵥ u)⁻¹ * (star x ⬝ᵥ u)
    have hz : u = z • x := by
      unfold z
      rw [mul_smul, ← he, inv_smul_smul₀ hne]
    refine ⟨z,?_,hz⟩
    rw [hz, block_smul] at h
    have hs : z * conj z = 1 := smul_left_injective ℂ hb (h.trans (one_smul _ _).symm)
    have hh := congrArg norm hs
    rw [norm_mul, Complex.norm_conj, norm_one] at hh
    nlinarith [norm_nonneg z]
  rintro ⟨z,hz,rfl⟩
  rw [block_smul, Complex.mul_conj', hz]
  simp

def Fits (T P Q : Matrix ι ι ℂ) : Prop :=
  ∃ A B u v, block u = P ∧ block v = Q ∧ Simple (ham A B T) (Sum.elim u v)

lemma phased (z w : ℂ) :
    star (z • x) ⬝ᵥ T *ᵥ (w • y) = conj z * w * (star x ⬝ᵥ T *ᵥ y) := by
  rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, Complex.star_def, mul_assoc]

theorem representable (hx : x ≠ 0) (hy : y ≠ 0) :
    Fits T (block x) (block y) ↔ star x ⬝ᵥ T *ᵥ y ≠ 0 := by
  constructor
  · rintro ⟨A,B,u,v,hu,hv,h⟩
    obtain ⟨z,hz,rfl⟩ := (phase_iff hx).mp hu
    obtain ⟨w,hw,rfl⟩ := (phase_iff hy).mp hv
    have he := positive_overlap (smul_ne_zero (norm_ne_zero_iff.mp (by rw [hz]; simp)) hx)
      (smul_ne_zero (norm_ne_zero_iff.mp (by rw [hw]; simp)) hy) h
    intro hh
    rw [phased, hh, mul_zero] at he
    exact lt_irrefl _ he
  intro hn
  obtain ⟨w,hw,he⟩ := Complex.exists_norm_eq_mul_self (star x ⬝ᵥ T *ᵥ y)
  have hp : 0 < star x ⬝ᵥ T *ᵥ (w • y) := by
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul, ← he]
    simp [Complex.pos_iff, norm_pos_iff, hn]
  obtain ⟨A,B,h⟩ := (state_iff hx
    (smul_ne_zero (norm_ne_zero_iff.mp (by rw [hw]; simp)) hy)).mpr hp
  exact ⟨A,B,x,w • y,rfl,(phase_iff hy).mpr ⟨w,hw,rfl⟩,h⟩

theorem relative_phase (hx : x ≠ 0) (hy : y ≠ 0) (hu : block u = block x)
    (hv : block v = block y) (h : Simple (ham A B T) (Sum.elim x y))
    {C D : Matrix ι ι ℂ} (k : Simple (ham C D T) (Sum.elim u v)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ Sum.elim u v = z • Sum.elim x y := by
  obtain ⟨z,hz,rfl⟩ := (phase_iff hx).mp hu
  obtain ⟨w,hw,rfl⟩ := (phase_iff hy).mp hv
  have hp := positive_overlap hx hy h
  have hq := positive_overlap (smul_ne_zero (norm_ne_zero_iff.mp (by rw [hz]; simp)) hx)
    (smul_ne_zero (norm_ne_zero_iff.mp (by rw [hw]; simp)) hy) k
  rw [phased] at hq
  have he : conj z * w * (star x ⬝ᵥ T *ᵥ y) = star x ⬝ᵥ T *ᵥ y := by
    apply Complex.ext
    · rw [Complex.re_eq_norm.mpr hq.le, Complex.re_eq_norm.mpr hp.le,
        norm_mul, norm_mul, Complex.norm_conj, hz, hw, one_mul, one_mul]
    exact (Complex.nonneg_iff.mp hq.le).2.symm.trans (Complex.nonneg_iff.mp hp.le).2
  have hh : conj z * w = 1 := mul_right_cancel₀ hp.ne' (he.trans (one_mul _).symm)
  rw [← Complex.inv_eq_conj hz, inv_mul_eq_one₀ (norm_ne_zero_iff.mp (by rw [hz]; simp))] at hh
  exact ⟨z,hz,pair_eq.mpr ⟨rfl,by rw [hh]⟩⟩

end

end DFT.Lattice.Bridge.Spinor
