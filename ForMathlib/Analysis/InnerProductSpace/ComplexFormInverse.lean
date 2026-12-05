/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Complex solution operator for a phase-invariant real form

## Main results

* `exists_complex_form_solve` gives a complex-linear weak solution operator for a
  coercive symmetric real polarization invariant under the imaginary unit.
-/

open Complex
open scoped InnerProductSpace

namespace ForMathlib

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Lax–Milgram on the realification, with complex linearity recovered from phase invariance. -/
theorem exists_complex_form_solve (J : V →L[ℂ] H) :
    letI := InnerProductSpace.rclikeToReal ℂ V
    ∀ A : V →L[ℝ] V →L[ℝ] ℝ, IsCoercive A → (∀ x y, A x y = A y x) →
      (∀ x, A (I • x) (I • x) = A x x) →
      ∃ S : H →L[ℂ] V, ∀ f z, A (S f) z = (inner ℂ f (J z)).re := by
  letI := InnerProductSpace.rclikeToReal ℂ V
  letI := InnerProductSpace.rclikeToReal ℂ H
  letI := IsScalarTower.restrictScalars ℝ ℂ V
  letI := IsScalarTower.restrictScalars ℝ ℂ H
  intro A hA symm phase
  let J' := J.restrictScalars ℝ
  let S : H →L[ℝ] V := (hA.continuousLinearEquivOfBilin.symm : V →L[ℝ] V).comp J'.adjoint
  have weak (f z) : A (S f) z = (inner ℂ f (J z)).re := by
    rw [← hA.continuousLinearEquivOfBilin_apply]
    change inner ℝ (hA.continuousLinearEquivOfBilin
      (hA.continuousLinearEquivOfBilin.symm (J'.adjoint f))) z = _
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.adjoint_inner_left]
    rfl
  have rot (x y : V) : A (I • x) (I • y) = A x y := by
    have hh := phase (x + y)
    simp only [smul_add, map_add, ContinuousLinearMap.add_apply, phase] at hh
    linarith [symm x y, symm (I • x) (I • y)]
  have anti (x y : V) : A (I • x) y = - A x (I • y) := by
    have hh := rot x (I • y)
    simpa [smul_smul, neg_eq_iff_eq_neg] using hh
  have intertwines (f : H) : S (I • f) = I • S f := by
    apply hA.continuousLinearEquivOfBilin.injective
    apply ext_inner_right ℝ
    intro z
    rw [hA.continuousLinearEquivOfBilin_apply, hA.continuousLinearEquivOfBilin_apply,
      anti, weak, weak, map_smul, inner_smul_left, inner_smul_right]
    simp
  refine ⟨{ toFun := S, map_add' := S.map_add, map_smul' := ?_, cont := S.continuous }, weak⟩
  intro c f
  change S (c • f) = c • S f
  conv_lhs => rw [← Complex.re_add_im c]
  conv_rhs => rw [← Complex.re_add_im c]
  simp only [add_smul, mul_smul, map_add]
  change S (c.re • f) + S (c.im • (I • f)) = c.re • S f + c.im • (I • S f)
  rw [map_smul, map_smul, intertwines]

/-- The inverse on the physical Hilbert space is symmetric, positive and injective. -/
theorem form_solve_properties (J : V →L[ℂ] H) (hi : Function.Injective J) (hd : DenseRange J)
    (S : H →L[ℂ] V) :
    letI := InnerProductSpace.rclikeToReal ℂ V
    ∀ A : V →L[ℝ] V →L[ℝ] ℝ, IsCoercive A → (∀ x y, A x y = A y x) →
      (∀ f z, A (S f) z = (inner ℂ f (J z)).re) →
      (J.comp S).IsSymmetric ∧ Function.Injective (J.comp S) ∧
        ∀ x, 0 ≤ (inner ℂ x (J (S x))).re := by
  letI := InnerProductSpace.rclikeToReal ℂ V
  intro A hA symm weak
  have re (x y : H) : (inner ℂ (J (S x)) y).re = (inner ℂ x (J (S y))).re := by
    rw [← inner_conj_symm, Complex.conj_re, ← weak, symm, weak]
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    apply Complex.ext (re x y)
    have h := re x (I • y)
    simpa [map_smul, inner_smul_right] using h
  · intro f g h
    have heq : S f = S g := hi h
    have orth (z : V) : (inner ℂ f (J z)).re = (inner ℂ g (J z)).re := by rw [← weak, ← weak, heq]
    have allz : ∀ z : H, (inner ℂ f z).re = (inner ℂ g z).re :=
      fun z => hd.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) orth
    apply ext_inner_right ℂ
    intro z
    apply Complex.ext (allz z)
    simpa [inner_smul_right] using allz (I • z)
  · intro x
    obtain ⟨c,hc,lb⟩ := hA
    rw [← weak]
    exact (by positivity : 0 ≤ c * ‖S x‖ * ‖S x‖).trans (lb _)

/-- The weak solution operator has dense range in the form norm. -/
theorem form_solve_dense (J : V →L[ℂ] H) (hi : Function.Injective J) (S : H →L[ℂ] V) :
    letI := InnerProductSpace.rclikeToReal ℂ V
    ∀ A : V →L[ℝ] V →L[ℝ] ℝ, IsCoercive A → (∀ x y, A x y = A y x) →
      (∀ f z, A (S f) z = (inner ℂ f (J z)).re) → DenseRange S := by
  letI := InnerProductSpace.rclikeToReal ℂ V
  letI := InnerProductSpace.rclikeToReal ℂ H
  letI := IsScalarTower.restrictScalars ℝ ℂ H
  letI := IsScalarTower.restrictScalars ℝ ℂ V
  intro A hA symm weak
  let T := S.restrictScalars ℝ
  change Dense (T.range : Set V)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro z hz
  let y := hA.continuousLinearEquivOfBilin.symm z
  have rep (t) : A y t = inner ℝ z t := by
    rw [← hA.continuousLinearEquivOfBilin_apply, ContinuousLinearEquiv.apply_symm_apply]
  have zero (f : H) : (inner ℂ f (J y)).re = 0 := by
    rw [← weak, symm, rep, real_inner_comm]
    exact hz (S f) ⟨f,rfl⟩
  have hy : J y = 0 := by
    have hh := zero (J y)
    change RCLike.re (inner ℂ (J y) (J y)) = 0 at hh
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ)] at hh
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (J y)])
  have he := hi (hy.trans (map_zero J).symm)
  exact (hA.continuousLinearEquivOfBilin.apply_symm_apply z).symm.trans
    ((congrArg hA.continuousLinearEquivOfBilin he).trans (map_zero _))

end ForMathlib
