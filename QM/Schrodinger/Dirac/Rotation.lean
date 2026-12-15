/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Cutoff

/-! # Coordinate plane rotations and their tangents -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real ComplexConjugate

namespace QM.Schrodinger.Dirac

/-- Rotation of the j,k plane. -/
def turn (j k : Fin 3) (t : ℝ) (x : X) : X :=
  x + ((Real.cos t - 1) * x j - Real.sin t * x k) • e j +
    ((Real.cos t - 1) * x k + Real.sin t * x j) • e k

lemma turn_cont (j k : Fin 3) : Continuous (fun q : ℝ × X ↦ turn j k q.1 q.2) := by
  unfold turn
  fun_prop

lemma turn_end (j k : Fin 3) (x : X) : turn j k (2 * π) x = turn j k 0 x := by
  simp [turn]

lemma turn_norm {j k : Fin 3} (h : j ≠ k) (t : ℝ) (x : X) : ‖turn j k t x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he : ⟪e j, e k⟫_ℝ = 0 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.2 h
  have hn (i) : ‖e i‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i
  have hxi (i) : ⟪x, e i⟫_ℝ = x i := EuclideanSpace.inner_basisFun_real _ _ _
  simp only [turn, norm_add_sq_real, real_inner_smul_right, inner_add_left,
    real_inner_smul_left, hn, norm_smul, he, hxi, Real.norm_eq_abs, mul_one, sq_abs]
  linear_combination (x j ^ 2 + x k ^ 2) * Real.sin_sq_add_cos_sq t

/-- The orbit map at a fixed angle is an orthogonal transformation. -/
def turnEquiv {j k : Fin 3} (h : j ≠ k) (t : ℝ) : X ≃ₗᵢ[ℝ] X := by
  let L : X →ₗᵢ[ℝ] X :=
    { toFun := turn j k t
      map_add' := by
        intro x y
        simp only [turn, PiLp.add_apply]
        module
      map_smul' := by
        intro a x
        simp only [turn, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        module
      norm_map' := turn_norm h t }
  exact L.toLinearIsometryEquiv rfl

lemma turn_integral {j k : Fin 3} (h : j ≠ k) (t : ℝ) (b : X → ℝ) :
    (∫ x, b (turn j k t x)) = ∫ x, b x := by
  let E := turnEquiv h t
  exact E.measurePreserving.integral_comp E.toHomeomorph.measurableEmbedding b

/-- Velocity field of a coordinate rotation. -/
def tangent (j k : Fin 3) (x : X) := x j • e k - x k • e j

lemma turn_deriv {j k : Fin 3} (h : j ≠ k) (x : X) (t : ℝ) :
    HasDerivAt (fun s ↦ turn j k s x) (tangent j k (turn j k t x)) t := by
  have hc := (Real.hasDerivAt_cos t).sub_const 1
  have hs := Real.hasDerivAt_sin t
  convert ((hasDerivAt_const t x).add
    (((hc.mul_const (x j)).sub (hs.mul_const (x k))).smul_const (e j))).add
      (((hc.mul_const (x k)).add (hs.mul_const (x j))).smul_const (e k)) using 1
  · rfl
  simp [tangent, turn, e, EuclideanSpace.basisFun_apply, h, h.symm]
  module

end QM.Schrodinger.Dirac
end
