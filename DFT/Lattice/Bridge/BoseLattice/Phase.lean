/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.Pairing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Site phases on the full Bose ladder domain

## Main results

* `rotate` transforms a vector and both ladder actions.
* `involution` proves that inverse site phases undo the transformation.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired.Gauge

open Matrix Matrix.Spectral
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (g : ι → Circle)

/-- Phase of an occupation configuration. -/
def factor (m : ι → ℕ) := ∏ i, g i ^ m i

lemma factor_inc (i : ι) (m : ι → ℕ) : factor g (inc i m) = g i * factor g m := by
  simp only [factor, inc, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  simp [Pi.single_apply, apply_ite, mul_comm]

/-- Diagonal multiplication on the occupation space. -/
def lift (x : Space ι) : Space ι :=
  ⟨fun m ↦ (factor g m : ℂ) * x m, by
    apply Memℓp.of_norm
    simpa only [norm_mul, Circle.norm_coe, one_mul] using x.property.norm⟩

omit [DecidableEq ι] in
lemma lift_inner (x y : Space ι) : ⟪lift g x, lift g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  apply (lp.hasSum_inner (𝕜 := ℂ) (lift g x) (lift g y)).unique
  refine (lp.hasSum_inner (𝕜 := ℂ) x y).congr_fun fun m ↦ ?_
  simp only [lift, RCLike.inner_apply, map_mul, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  field_simp [Circle.coe_ne_zero]

omit [DecidableEq ι] in
lemma lift_norm (x : Space ι) : ‖lift g x‖ = ‖x‖ := by
  have hh : ‖lift g x‖ ^ 2 = ‖x‖ ^ 2 := by
    apply (norm_sum _).unique
    refine (norm_sum x).congr_fun fun m ↦ ?_
    simp [lift]
  nlinarith [norm_nonneg (lift g x), norm_nonneg x]

omit [DecidableEq ι] in
lemma undo (x : Space ι) : lift g⁻¹ (lift g x) = x := by
  have hh (m : ι → ℕ) : factor g⁻¹ m = (factor g m)⁻¹ := by
    simp [factor, Finset.prod_inv_distrib]
  apply lp.ext
  funext m
  simp [lift, hh, Circle.coe_ne_zero]

omit [DecidableEq ι] in
lemma lift_smul (c : ℂ) (x : Space ι) : lift g (c • x) = c • lift g x := by
  apply lp.ext
  funext m
  simp [lift, mul_left_comm]

/-- Rephase both actions on the same form domain. -/
def rotate (v : State ι) : State ι where
  x := lift g v.x
  y i := (g i : ℂ) • lift g (v.y i)
  z i := ((g i : ℂ)⁻¹) • lift g (v.z i)
  down i m := by
    simp only [lift, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, v.down, factor_inc,
      Circle.coe_mul]
    ring
  up i m := by
    simp only [lift, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, v.up, factor_inc,
      Circle.coe_mul]
    field_simp [Circle.coe_ne_zero]
  empty i m h := by simp [lift, v.empty i m h]

theorem involution (v : State ι) : rotate g⁻¹ (rotate g v) = v := by
  have hy (i : ι) : (rotate g⁻¹ (rotate g v)).y i = v.y i := by
    simp [rotate, lift_smul, undo, smul_smul, Circle.coe_ne_zero]
  have hz (i : ι) : (rotate g⁻¹ (rotate g v)).z i = v.z i := by
    simp [rotate, lift_smul, undo, smul_smul, Circle.coe_ne_zero]
  have hx : (rotate g⁻¹ (rotate g v)).x = v.x := undo g _
  generalize rotate g⁻¹ (rotate g v) = w at *
  have he := funext hy
  have hf := funext hz
  cases w
  cases v
  simp only at hx he hf
  subst_vars
  rfl

end
end DFT.Lattice.Bridge.BoseLattice.Paired.Gauge
