/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Spinor.Data

/-!
# The invisible part of a local spin field

A Hermitian two by two matrix killing one occupied spinor
is a real multiple of the complementary projector.

## Main results

* `invisible` describes one site field.
* `freedom` classifies both fields preserving the eigenstate.
-/

namespace DFT.Lattice.Bridge.Spinor

noncomputable section
open Matrix Current
open scoped ComplexConjugate ComplexOrder

abbrev Vec := Fin 2 → ℂ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

variable {A B C D T : Mat} {x y : Vec}

lemma polarization (P Q : Mat) :
    P * Q + Q * P =
    trace P • Q + trace Q • P + (trace (P * Q) - trace P * trace Q) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [trace, Fin.sum_univ_two, Matrix.mul_apply] <;> ring

lemma trace_block (x : Vec) : trace (block x) = star x ⬝ᵥ x := by
  simp [trace, block, vecMulVec_apply, dotProduct, mul_comm]

lemma real_trace (h : A.IsHermitian) : (A.trace.re : ℂ) = A.trace := by
  have he := congrArg Complex.im (trace_conjTranspose A)
  rw [h.eq, Complex.star_def, Complex.conj_im] at he
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

theorem invisible (hx : x ≠ 0) (ha : A.IsHermitian) :
    A *ᵥ x = 0 ↔ ∃ r : ℝ, A = (r : ℂ) • complement x := by
  constructor
  · intro h
    have hl : A * block x = 0 := by
      rw [block, mul_vecMulVec,h]
      ext i j
      simp
    have hr := congrArg Matrix.conjTranspose hl
    rw [conjTranspose_mul,ha.eq,(block_ps x).isHermitian.eq,conjTranspose_zero] at hr
    have he := polarization A (block x)
    rw [hl,hr,trace_zero,trace_block,add_zero,zero_sub,neg_smul] at he
    refine ⟨A.trace.re,?_⟩
    rw [real_trace ha,complement,smul_sub,smul_smul]
    apply smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ)
      (dotProduct_star_self_pos_iff.mpr hx).ne'
    dsimp only
    rw [smul_sub,smul_smul,smul_smul,mul_comm _ (trace A),
      mul_left_comm _ (trace A),mul_inv_cancel₀ (dotProduct_star_self_pos_iff.mpr hx).ne',
      mul_one]
    rw [← sub_eq_add_neg, eq_comm, sub_eq_zero] at he
    exact eq_sub_iff_add_eq'.mpr he
  rintro ⟨r,rfl⟩
  rw [smul_mulVec,complement_zero hx,smul_zero]

theorem freedom (hx : x ≠ 0) (hy : y ≠ 0) (hc : C.IsHermitian) (hd : D.IsHermitian)
    (h : ham A B T *ᵥ Sum.elim x y = 0) :
    ham (A + C) (B + D) T *ᵥ Sum.elim x y = 0 ↔
      (∃ r : ℝ, C = (r : ℂ) • complement x) ∧
      (∃ s : ℝ, D = (s : ℂ) • complement y) := by
  obtain ⟨hl,hr⟩ := equations.mp h
  rw [equations, add_mulVec, add_mulVec, hl, hr, ← invisible hx hc, ← invisible hy hd]
  simp

end

end DFT.Lattice.Bridge.Spinor
