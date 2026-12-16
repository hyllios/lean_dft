/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Recovery

/-!
# Positive excitation weights for the onsite parent

Two identical real blocks, each repeated over spin, suffice to
cancel the offsite pair source. Each block is a positive diagonal
plus a positive multiple of a Gram matrix.

## Main results

* `weight_pos` verifies strict positivity in the doubled space.
* `weight_even` gives the particle-hole symmetry.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Matrix
open scoped ComplexOrder

def halfWeight := normal (495 * bridge) (630 * bridge) (9 / 17)
def weight : Doubled := fromBlocks halfWeight 0 0 halfWeight

private lemma half_pos : halfWeight.PosDef := by
  let R : Matrix (Fin 2) (Fin 4) ℂ := !![1,0,1,0; 0,1,0,1]
  let a := 495 * bridge - 9 / 17
  let b := 630 * bridge - 9 / 17
  have hk : 0 < bridge := by unfold bridge; positivity
  have ha : 0 < a := by unfold a; nlinarith [bridge_sq]
  have hb : 0 < b := by unfold b; nlinarith [bridge_sq]
  let d : Fin 4 → ℂ := ![a,a,b,b]
  have hd : (diagonal d).PosDef := by
    apply posDef_diagonal_iff.mpr
    intro i
    fin_cases i <;> simp [d,ha,hb]
  have he : halfWeight = diagonal d + (9/17 : ℂ) • (Rᴴ * R) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [halfWeight, normal, diagonal, d, a, b, R, Matrix.mul_apply, Fin.sum_univ_two]
  rw [he]
  exact hd.add_posSemidef ((posSemidef_conjTranspose_mul_self R).smul (by
    rw [show (9 / 17 : ℂ) = ((9 / 17 : ℝ) : ℂ) by norm_num]
    exact Complex.zero_le_real.mpr (by norm_num)))

theorem weight_pos : weight.PosDef := by
  have hp := half_pos
  apply PosDef.of_dotProduct_mulVec_pos
  · simp [weight, IsHermitian, fromBlocks_conjTranspose, hp.isHermitian.eq]
  intro x hx
  let u := x ∘ Sum.inl
  let v := x ∘ Sum.inr
  have he : star x ⬝ᵥ weight *ᵥ x =
      star u ⬝ᵥ halfWeight *ᵥ u + star v ⬝ᵥ halfWeight *ᵥ v := by
    rw [weight, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    simp [dotProduct, Fintype.sum_sum_type, u, v]
  rw [he]
  by_cases hu : u = 0
  · have hv : v ≠ 0 := by
      intro hv
      apply hx
      funext i
      cases i with
      | inl j => exact congrFun hu j
      | inr j => exact congrFun hv j
    simpa [hu] using hp.dotProduct_mulVec_pos hv
  exact add_pos_of_pos_of_nonneg (hp.dotProduct_mulVec_pos hu)
    (hp.posSemidef.dotProduct_mulVec_nonneg _)

theorem weight_even (i j : Fin 4 ⊕ Fin 4) : weight i j = weight j.swap i.swap := by
  have ht (a b : Fin 4) : halfWeight a b = halfWeight b a := by
    fin_cases a <;> fin_cases b <;> rfl
  cases i <;> cases j <;> first | exact ht _ _ | rfl

end

end DFT.Lattice.Bridge.Onsite
