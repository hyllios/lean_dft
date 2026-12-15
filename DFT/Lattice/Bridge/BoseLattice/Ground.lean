/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.Vacuum
import Mathlib.Analysis.Matrix.Order

/-!
# Positivity and observables of a joint vacuum

## Main results

* `mode_bound` characterizes all zeroes of the positive form.
* `vacuum_data` computes the Griffin variables of a normalized zero.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired

open QM.ManyBody.BoseMode
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

variable {ι : Type*} [DecidableEq ι] {v : State ι} {t : ι → ℝ} {φ : ι → ℂ}
  {K T : Matrix ι ι ℂ}

lemma vacuum_data (ht : ∀ i, 0 ≤ t i) (hl : ∀ i, t i < 1)
    (hv : ∀ i, mode t φ v i = 0) (hn : ‖v.x‖ = 1) (i : ι) :
    ⟪v.x, v.y i⟫_ℂ = φ i ∧ ‖v.y i‖ ^ 2 = ‖φ i‖ ^ 2 + t i ^ 2 / (1 - t i ^ 2) := by
  let b := v.y i - φ i • v.x
  let c := v.z i - conj (φ i) • v.x
  have he : b = (t i : ℂ) • c := by
    have hh := hv i
    unfold mode offset at hh
    unfold b c
    rw [sub_smul, mul_smul] at hh
    rw [smul_sub]
    exact sub_eq_zero.mp (by convert hh using 1; abel)
  have had : ⟪c, v.x⟫_ℂ = ⟪v.x, b⟫_ℂ := by
    unfold b c
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, v.adjoint,
      starRingEnd_self_apply]
  have ht' : ‖(t i : ℂ)‖ = t i := by simp [Real.norm_of_nonneg (ht i)]
  have ho : ⟪c, v.x⟫_ℂ = 0 := by
    have hh := congrArg norm had
    rw [he, inner_smul_right, norm_mul, ht', ← inner_conj_symm v.x c, RCLike.norm_conj] at hh
    apply norm_eq_zero.mp
    nlinarith [hl i, norm_nonneg ⟪c, v.x⟫_ℂ]
  have hb : ⟪v.x, b⟫_ℂ = 0 := had.symm.trans ho
  have hy : ⟪v.x, v.y i⟫_ℂ = φ i := by
    simpa [b, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn,
      sub_eq_zero] using hb
  refine ⟨hy, ?_⟩
  have h₁ : ‖v.y i‖ ^ 2 = ‖b‖ ^ 2 + ‖φ i‖ ^ 2 := by
    have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero b (φ i • v.x)
      (by rw [inner_smul_right, ← inner_conj_symm b v.x, hb, map_zero, mul_zero])
    rw [show b + φ i • v.x = v.y i by simp [b], norm_smul, hn, mul_one] at hh
    simpa only [sq] using hh
  have h₂ : ‖v.z i‖ ^ 2 = ‖c‖ ^ 2 + ‖φ i‖ ^ 2 := by
    have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero c (conj (φ i) • v.x)
      (by rw [inner_smul_right, ho, mul_zero])
    rw [show c + conj (φ i) • v.x = v.z i by simp [c], norm_smul, hn, mul_one,
      RCLike.norm_conj] at hh
    simpa only [sq] using hh
  have h₃ : ‖v.z i‖ ^ 2 = ‖v.y i‖ ^ 2 + 1 := by
    have hh := v.number i
    simp only [inner_self_eq_norm_sq_to_K, hn] at hh
    exact_mod_cast hh
  rw [he, norm_smul, ht', mul_pow] at h₁
  rw [← sub_eq_iff_eq_add', eq_div_iff (by nlinarith [ht i, hl i] : 1 - t i ^ 2 ≠ 0)]
  linear_combination h₁ - t i ^ 2 * (h₂ - h₃)

open Matrix

variable [Fintype ι]

/-- Energy before removing the constant created by normal ordering. -/
def cost (K : Matrix ι ι ℂ) (q : ι → Space ι) :=
  (∑ i, ∑ j, K i j * ⟪q i, q j⟫_ℂ).re

omit [DecidableEq ι] in
lemma cost_sum (K : Matrix ι ι ℂ) (q : ι → Space ι) :
    HasSum (fun m ↦ (star (fun i ↦ q i m) ⬝ᵥ K *ᵥ (fun i ↦ q i m)).re) (cost K q) := by
  apply Complex.hasSum_re
  have hh := hasSum_sum (s := Finset.univ) fun i _ ↦ hasSum_sum (s := Finset.univ) fun j _ ↦
    (lp.hasSum_inner (𝕜 := ℂ) (q i) (q j)).mul_left (K i j)
  refine hh.congr_fun fun m ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mulVec, dotProduct, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, Complex.star_def]
  ring

omit [DecidableEq ι] in
theorem mode_bound (hk : K.PosDef) (q : ι → Space ι) :
    0 ≤ cost K q ∧ (cost K q = 0 ↔ ∀ i, q i = 0) := by
  have hs := cost_sum K q
  have hp (m : ι → ℕ) := (Complex.nonneg_iff.mp
    (hk.posSemidef.dotProduct_mulVec_nonneg fun i ↦ q i m)).1
  refine ⟨hs.nonneg hp, ?_, ?_⟩
  · intro h i
    apply lp.ext
    funext m
    have hz : (fun j ↦ q j m) = 0 := by
      by_contra ht
      exact (Complex.pos_iff.mp (hk.dotProduct_mulVec_pos ht)).1.not_ge
        ((le_hasSum hs m (fun n _ ↦ hp n)).trans_eq h)
    exact congrFun hz i
  · intro h
    simp [cost, h]

end
end DFT.Lattice.Bridge.BoseLattice.Paired
