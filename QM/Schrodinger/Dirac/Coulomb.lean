/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Operator

/-! # The spinor Coulomb multiplier and its Hardy bound -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real ComplexConjugate

namespace QM.Schrodinger.Dirac

private def V (ν : ℝ) (f : Test) (x : X) : S := ((-ν / ‖x‖ : ℝ) : ℂ) • f x

private lemma norm_V (ν : ℝ) (f : Test) (x : X) :
    ‖V ν f x‖ ^ 2 = ν ^ 2 * (‖f x‖ ^ 2 / ‖x‖ ^ 2) := by
  rw [V, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma mem_V (ν : ℝ) (f : Test) : MemLp (V ν f) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm ?_).mpr
  · simp_rw [norm_V]
    exact (hardy_int f).const_mul _
  unfold V
  exact (by fun_prop : Measurable fun x : X ↦ ((-ν / ‖x‖ : ℝ) : ℂ)).aestronglyMeasurable.smul
    f.continuous.aestronglyMeasurable

/-- The attractive sign convention for positive charge. -/
def potential (ν : ℝ) : core →ₗ[ℂ] H where
  toFun f := (mem_V ν f.val).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add ((mem_V ν f.val).toLp _) ((mem_V ν g.val).toLp _),
      (mem_V ν (f + g).val).coeFn_toLp,
      (mem_V ν f.val).coeFn_toLp, (mem_V ν g.val).coeFn_toLp] with x h a b d
    rw [a, h, Pi.add_apply, b, d]
    simp [V, smul_add]
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul z ((mem_V ν f.val).toLp _),
      (mem_V ν (z • f).val).coeFn_toLp, (mem_V ν f.val).coeFn_toLp] with x h a b
    rw [RingHom.id_apply, a, h, Pi.smul_apply, b]
    simp [V, smul_comm z]

lemma potential_ae (ν : ℝ) (f : core) :
    ⇑(potential ν f) =ᵐ[volume] fun x ↦ ((-ν / ‖x‖ : ℝ) : ℂ) • f.val x :=
  (mem_V ν f.val).coeFn_toLp

lemma potential_symmetric (ν : ℝ) : (op (potential ν)).IsSymmetric := by
  apply op_symmetric
  intro f g
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [potential_ae ν f, potential_ae ν g, ae_J f.val, ae_J g.val] with x a b d e
  rw [a, b, d, e, inner_smul_left, inner_smul_right, Complex.conj_ofReal]


theorem hardy (ν : ℝ) (f : core) :
    ‖potential ν f‖ ^ 2 ≤ 4 * ν ^ 2 * ∑ i, ‖J (∂_{e i} f.val)‖ ^ 2 := by
  have hn : ‖potential ν f‖ ^ 2 = ν ^ 2 * ∫ x, ‖f.val x‖ ^ 2 / ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [potential_ae ν f] with x hx
    rw [real_inner_self_eq_norm_sq, hx]
    exact norm_V _ _ _
  have h := hardy_inequality_of_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ)
    le_rfl f.val
  simp_rw [← deriv_apply] at h
  rw [integral_finsetSum _ fun i _ ↦ square_int _] at h
  norm_num only [Nat.cast_ofNat, show (2 / (3 - 2) : ℝ) ^ 2 = 4 by norm_num] at h
  rw [hn, mul_comm 4, mul_assoc]
  simp_rw [norm_J]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end QM.Schrodinger.Dirac
end
