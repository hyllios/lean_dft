/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Spinor.Support

/-!
# Allowing a mixed ground state at fixed local spin matrices

When both occupied directions are killed by hopping, a positive
square has both localized vectors in its kernel. These are the
only extra data obtained by allowing degenerate ground spaces.

## Main results

* `ensemble_iff` characterizes arbitrary ground ensembles.
* `invertible_iff` reduces the answer to simple representability.
-/

namespace DFT.Lattice.Bridge.Spinor

noncomputable section
open Matrix Current
open scoped ComplexConjugate ComplexOrder

variable {ι : Type*} [Fintype ι]

variable {A B T : Matrix ι ι ℂ} {x y : ι → ℂ}

def Ensemble (T : Matrix ι ι ℂ) (x y : ι → ℂ) : Prop :=
  ∃ A B C, (ham A B T).PosSemidef ∧ (density x y C).PosSemidef ∧
    ham A B T * density x y C = 0

lemma pure_ensemble (hp : (ham A B T).PosSemidef)
    (he : ham A B T *ᵥ Sum.elim x y = 0) : Ensemble T x y := by
  have hh : density x y (vecMulVec x (star y)) = block (Sum.elim x y) := by
    ext i j
    cases i <;> cases j <;> simp [density,block,vecMulVec_apply]
  refine ⟨A,B,vecMulVec x (star y),hp,hh.symm ▸ block_ps _,?_⟩
  rw [hh,block,mul_vecMulVec,he]
  ext i j
  simp

theorem localized (hx : x ≠ 0) (hl : Tᴴ *ᵥ x = 0) (hr : T *ᵥ y = 0) :
    ∃ A B, (ham A B T).PosSemidef ∧ A *ᵥ x = 0 ∧ B *ᵥ y = 0 := by
  classical
  let Q := complement x
  have ht : Tᴴ * Q = Tᴴ := by
    unfold Q complement block
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,mul_vecMulVec,hl]
    simp
  have hs := congrArg Matrix.conjTranspose ht
  rw [conjTranspose_mul, conjTranspose_conjTranspose] at hs
  refine ⟨Qᴴ * Q,Tᴴ * T,?_,by rw [← mulVec_mulVec,show Q *ᵥ x = 0 from complement_zero hx,
    mulVec_zero],by rw [← mulVec_mulVec,hr,mulVec_zero]⟩
  let M := fromBlocks Q (-T) (0 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ)
  have he : Mᴴ * M = ham (Qᴴ * Q) (Tᴴ * T) T := by
    unfold M ham
    rw [fromBlocks_conjTranspose,fromBlocks_multiply]
    simp only [conjTranspose_neg,conjTranspose_zero,zero_mul,add_zero,neg_mul,
      Matrix.mul_neg,ht,hs,neg_neg]
  rw [← he]
  exact posSemidef_conjTranspose_mul_self M

theorem ensemble_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    Ensemble T x y ↔ star x ⬝ᵥ T *ᵥ y ≠ 0 ∨ Tᴴ *ᵥ x = 0 ∧ T *ᵥ y = 0 := by
  constructor
  · rintro ⟨A,B,C,hp,hr,h⟩
    exact or_iff_not_imp_left.mpr fun hn => forbidden hx hy hp hr h (not_ne_iff.mp hn)
  rintro (hn|⟨hl,hr⟩)
  · obtain ⟨A,B,u,v,hu,hv,h⟩ := (representable hx hy).mpr hn
    obtain ⟨A,B,C,hp,hr,he⟩ := pure_ensemble (simple_kernel.mp h).1 h.2.1
    unfold density at hr he
    rw [hu,hv] at hr he
    exact ⟨A,B,C,hp,hr,he⟩
  obtain ⟨A,B,hp,ha,hb⟩ := localized hx hl hr
  exact pure_ensemble hp (equations.mpr ⟨ha.trans hr.symm,hb.trans hl.symm⟩)

theorem invertible_iff (hx : x ≠ 0) (hy : y ≠ 0) (ht : Function.Injective T.mulVec) :
    Ensemble T x y ↔ Fits T (block x) (block y) := by
  rw [ensemble_iff hx hy,representable hx hy,or_iff_left]
  exact fun h => hy (ht (h.2.trans (mulVec_zero _).symm))

end

end DFT.Lattice.Bridge.Spinor
