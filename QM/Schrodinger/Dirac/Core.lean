/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Cutoff

/-! # Punctured test spinors approximate Schwartz spinors in the first Sobolev norm -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real ComplexConjugate

namespace QM.Schrodinger.Dirac

/-- Schwartz inclusion with complex scalars. -/
def J : Test →L[ℂ] H := toLpCLM ℂ S 2 volume

lemma ae_J (f : Test) : ⇑(J f) =ᵐ[volume] ⇑f := f.coeFn_toLp _ _

lemma inj_J : Function.Injective J := injective_toLp 2 volume

lemma dense_J : DenseRange J := denseRange_toLpCLM (p := 2) (by simp)

lemma ae_ne_zero : ∀ᵐ x : X ∂volume, x ≠ 0 := by
  rw [ae_iff]
  simp

lemma norm_J (f : Test) : ‖J f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_J f] with x hx
  rw [real_inner_self_eq_norm_sq, hx]

lemma square_int (f : Test) : Integrable fun x ↦ ‖f x‖ ^ 2 :=
  (f.memLp (↑(2 : ℕ)) volume).integrable_norm_pow (by decide)

lemma hardy_int (f : Test) : Integrable fun x ↦ ‖f x‖ ^ 2 / ‖x‖ ^ 2 :=
  integrable_norm_sq_div_norm_sq_of_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ)
    le_rfl f

/-- Smooth compactly supported spinors that vanish on a neighborhood of the origin. -/
def core : Submodule ℂ Test where
  carrier := {f | HasCompactSupport (⇑f) ∧ ⇑f =ᶠ[𝓝 0] fun _ ↦ 0}
  zero_mem' := ⟨HasCompactSupport.zero, EventuallyEq.rfl⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨hf.add hg, ?_⟩
    filter_upwards [hf', hg'] with x hx hy
    simp [hx, hy]
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨hf.smul_left (f := fun _ ↦ c), ?_⟩
    filter_upwards [hf'] with x hx
    simp [hx]

/-- Simultaneously cut off the origin and infinity. -/
def truncate (f : Test) (n : ℕ) : core := by
  let g (x : X) := cutoff n x • f x
  have hc : HasCompactSupport g := (cutoff_compact n).smul_right (f' := ⇑f)
  have hs : ContDiff ℝ ∞ g := (cutoff_smooth n).smul (f.smooth _)
  refine ⟨hc.toSchwartzMap hs, hc, ?_⟩
  filter_upwards [cutoff_zero n] with x hx
  change cutoff n x • f x = 0
  rw [hx, zero_smul]

lemma truncate_apply (f : Test) (n : ℕ) (x : X) :
    (truncate f n).val x = cutoff n x • f x := rfl

lemma deriv_apply (f : Test) (x v : X) :
    (∂_{v} f) x = fderiv ℝ (⇑f) x v := by
  rw [lineDerivOp_apply, f.differentiableAt.lineDeriv_eq_fderiv]

lemma truncate_deriv (f : Test) (n : ℕ) (x v : X) :
    (∂_{v} (truncate f n).val) x = cutoff n x • (∂_{v} f) x +
      (fderiv ℝ (cutoff n) x v) • f x := by
  rw [deriv_apply, deriv_apply]
  change fderiv ℝ (fun y ↦ cutoff n y • f y) x v = _
  rw [fderiv_fun_smul ((cutoff_smooth n).differentiable (by simp) _) f.differentiableAt]
  rfl

private lemma double_sq (x y : S) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma dominated (g : ℕ → Test) (f : Test) (G : X → ℝ) (hi : Integrable G)
    (hb : ∀ n x, x ≠ 0 → ‖g n x‖ ^ 2 ≤ G x)
    (he : ∀ x, x ≠ 0 → ∀ᶠ n in atTop, g n x = f x) :
    Tendsto (fun n ↦ J (g n)) atTop (𝓝 (J f)) := by
  have ht : Tendsto (fun n ↦ ∫ x, ‖(g n - f) x‖ ^ 2) atTop (𝓝 0) := by
    rw [← integral_zero (μ := (volume : Measure X)) (G := ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ 2 * G x + 2 * ‖f x‖ ^ 2)
    · exact Eventually.of_forall fun _ ↦ (square_int _).aestronglyMeasurable
    · filter_upwards with n
      filter_upwards [ae_ne_zero] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sub_apply, sub_eq_add_neg]
      exact (double_sq _ _).trans (by rw [norm_neg]; linarith [hb n x hx])
    · exact (hi.const_mul 2).add ((square_int f).const_mul 2)
    filter_upwards [ae_ne_zero] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [he x hx] with n hn
    simp [hn]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, ← norm_J, map_sub, Real.sqrt_zero,
    Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.tendsto 0).comp ht

lemma cutoff_strong (f : Test) :
    Tendsto (fun n ↦ J (truncate f n).val) atTop (𝓝 (J f)) := by
  apply dominated _ _ _ (square_int f)
  · intro n x _
    rw [truncate_apply, norm_smul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (cutoff_norm n x)) _
  intro x hx
  filter_upwards [cutoff_limit hx] with n hn
  rw [truncate_apply, hn.eq_of_nhds, one_smul]

theorem derivative_strong (f : Test) (v : X) :
    Tendsto (fun n ↦ J (∂_{v} (truncate f n).val)) atTop (𝓝 (J (∂_{v} f))) := by
  obtain ⟨K, hK, hb⟩ := cutoff_bound
  apply dominated _ _ _ (((square_int (∂_{v} f)).const_mul 2).add
    ((hardy_int f).const_mul (2 * (K * ‖v‖) ^ 2)))
  · intro n x hx
    rw [truncate_deriv]
    refine (double_sq _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      dsimp
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_norm n x)
    rw [norm_smul]
    have h := mul_le_mul_of_nonneg_right (hb n x hx v) (norm_nonneg (f x))
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
    ring
  intro x hx
  filter_upwards [cutoff_limit hx] with n hn
  rw [truncate_deriv, hn.eq_of_nhds, hn.fderiv_eq, fderiv_const_apply]
  simp

end QM.Schrodinger.Dirac
end
