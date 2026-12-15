/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Decomposition
import QM.Schrodinger.Dirac.Free

/-! # Exact kinetic norm for the massless Dirac expression -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real ComplexConjugate

namespace QM.Schrodinger.Dirac

namespace Frame

variable (M : Frame)

/-- The mass matrix acting on the orbital. -/
def mass (f : Test) : Test := postcompCLM M.β f

/-- Clifford contraction of the three derivatives on Schwartz space. -/
def contracted (f : Test) : Test := ∑ j, postcompCLM (M.α j) (∂_{e j} f)

lemma contracted_apply (f : Test) (x : X) : M.contracted f x = M.grad f x := by
  simp only [contracted, grad, sum_apply, postcompCLM_apply, deriv_apply]

lemma mass_norm (f : Test) : ‖J (M.mass f)‖ ^ 2 = ‖J f‖ ^ 2 := by
  rw [norm_J, norm_J]
  apply integral_congr_ae
  filter_upwards with x
  change ‖M.β (f x)‖ ^ 2 = _
  have hh : M.β (M.β (f x)) = f x := by
    change (M.β * M.β) (f x) = _
    rw [M.square]
    rfl
  have he : ⟪M.β (f x), M.β (f x)⟫_ℝ = ⟪f x, M.β (M.β (f x))⟫_ℝ :=
    congrArg Complex.re (M.symmβ (f x) (M.β (f x)))
  rwa [hh, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he

lemma D_split (c : ℝ) (f : Test) :
    J (M.D c f) = ((c ^ 2 : ℝ) : ℂ) • J (M.mass f) +
      (-Complex.I * c) • J (M.contracted f) := by
  rw [D_apply, map_add, map_smul, map_smul]
  rfl

theorem contracted_norm (f : Test) :
    ‖J (M.contracted f)‖ ^ 2 = ∑ i, ‖J (∂_{e i} f)‖ ^ 2 := by
  have h := M.norm_sq 1 f
  have k := M.norm_sq (-1) f
  rw [M.D_split] at h k
  norm_num only [one_pow, Complex.ofReal_one, one_smul, mul_one, one_mul, neg_sq,
    neg_one_pow_eq_pow_mod_two, Nat.reduceMod, pow_zero, Complex.ofReal_neg, mul_neg] at h k
  rw [norm_add_sq_real] at h
  rw [neg_smul, ← sub_eq_add_neg, norm_sub_sq_real] at k
  rw [M.mass_norm, norm_smul, norm_neg, Complex.norm_I, one_mul] at h k
  linarith

end Frame

end QM.Schrodinger.Dirac
end
