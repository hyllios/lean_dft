/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Cutoff
import ForMathlib.Analysis.Fourier.Wirtinger

/-! # Spinors along circular orbits -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real ComplexConjugate

namespace QM.Schrodinger.Dirac

open intervalIntegral

private lemma wirtinger {f g : ℝ → S} (h : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) (hp : f (2 * π) = f 0) (hm : ∫ t in (0 : ℝ)..2 * π, f t = 0) :
    (∫ t in (0 : ℝ)..2 * π, ‖f t‖ ^ 2) ≤ ∫ t in (0 : ℝ)..2 * π, ‖g t‖ ^ 2 := by
  let L (i : Fin 4) : S →L[ℝ] ℂ := PiLp.proj 2 (fun _ ↦ ℂ) i
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (h t).continuousAt
  have hi {u : ℝ → S} (hu : Continuous u) :
      (∫ t in (0 : ℝ)..2 * π, ‖u t‖ ^ 2) =
        ∑ i, ∫ t in (0 : ℝ)..2 * π, ‖L i (u t)‖ ^ 2 := by
    rw [← intervalIntegral.integral_finsetSum (f := fun i t ↦ ‖L i (u t)‖ ^ 2)
      (fun i _ ↦ (((L i).continuous.comp hu).norm.pow 2).intervalIntegrable _ _)]
    simp_rw [EuclideanSpace.norm_sq_eq]
    rfl
  rw [hi hf, hi hg]
  refine Finset.sum_le_sum fun i _ ↦ Interval.wirtinger
    (f := fun t ↦ L i (f t)) (g := fun t ↦ L i (g t))
    (fun t ↦ (L i).hasFDerivAt.comp_hasDerivAt t (h t)) ((L i).continuous.comp hg)
    (by rw [hp]) ?_
  rw [(L i).intervalIntegral_comp_comm (hf.intervalIntegrable _ _), hm, map_zero]

theorem circle_bound (A : S →L[ℂ] S) (ha : ∀ v, ‖A v‖ = ‖v‖)
    {f g : ℝ → S} (h : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) (hp : f (2 * π) = f 0) :
    (∫ t in (0 : ℝ)..2 * π, ⟪A (f t), g t⟫_ℝ) ≤
      ∫ t in (0 : ℝ)..2 * π, ‖g t‖ ^ 2 := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (h t).continuousAt
  let m := (2 * π)⁻¹ • ∫ t in (0 : ℝ)..2 * π, f t
  have hm : (∫ t in (0 : ℝ)..2 * π, f t - m) = 0 := by
    rw [integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero]
    unfold m
    rw [smul_inv_smul₀ (by positivity), sub_self]
  have hw := wirtinger (fun t ↦ (h t).sub_const m) hg (by rw [hp]) hm
  have hz : (∫ t in (0 : ℝ)..2 * π, ⟪A m, g t⟫_ℝ) = 0 := by
    change (∫ t in (0 : ℝ)..2 * π, innerSL ℝ (A m) (g t)) = 0
    rw [(innerSL ℝ (A m)).intervalIntegral_comp_comm (hg.intervalIntegrable _ _),
      integral_eq_sub_of_hasDerivAt (fun t _ ↦ h t) (hg.intervalIntegrable _ _),
      hp, sub_self, map_zero]
  have hu : Continuous (fun t ↦ ‖f t - m‖ ^ 2) := (hf.sub (continuous_const (y := m))).norm.pow 2
  have hv : Continuous (fun t ↦ ‖g t‖ ^ 2) := hg.norm.pow 2
  have hi : Continuous (fun t ↦ ⟪A (f t), g t⟫_ℝ - ⟪A m, g t⟫_ℝ) :=
    ((A.continuous.comp hf).inner hg).sub (continuous_const.inner hg)
  have he := integral_mono_on (a := 0) (b := 2 * π) (μ := volume) (by positivity)
    ((hi.const_mul 2).intervalIntegrable _ _) ((hu.add hv).intervalIntegrable _ _)
    (fun t _ ↦ by
      dsimp
      rw [← inner_sub_left, ← map_sub]
      have hc := real_inner_le_norm (A (f t - m)) (g t)
      rw [ha] at hc
      nlinarith [hc,
        sq_nonneg (‖f t - m‖ - ‖g t‖)])
  simp only [Pi.add_apply] at he
  rw [intervalIntegral.integral_const_mul,
    integral_sub ((A.continuous.comp hf).inner hg |>.intervalIntegrable _ _)
    ((continuous_const.inner hg).intervalIntegrable _ _), hz, sub_zero,
    integral_add (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _)] at he
  linarith

end QM.Schrodinger.Dirac
end
