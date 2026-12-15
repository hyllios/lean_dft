/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Basis.Periodization
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Periodic Fourier tails from a distributional cusp

## Main results

* `WeakCusp.tail` extracts the leading coefficient from a point source in
  the weak bilaplacian and an integrable remainder on the unit cell.
-/

namespace QM.Schrodinger.Basis

open MeasureTheory QM.Schrodinger.Kato Filter Topology
open scoped RealInnerProductSpace
noncomputable section

private def L (n : Index) : R3 →L[ℝ] ℂ :=
  (-Complex.I) • Complex.ofRealCLM.comp (innerSL ℝ (wave n))

private lemma phase_eq (n : Index) : phase n = fun x => Complex.exp (L n x) := by
  funext x
  simp [phase, L, mul_comm]

lemma phase_smooth (n : Index) : ContDiff ℝ ⊤ (phase n) := by
  rw [phase_eq]
  exact (L n).contDiff.cexp

private def partialC (i : Fin 3) (f : R3 → ℂ) (x : R3) :=
  fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ i)

/-- Cartesian Laplacian on smooth complex tests. -/
def lap (f : R3 → ℂ) (x : R3) := ∑ i, partialC i (partialC i f) x

private lemma partial_phase (n : Index) (i : Fin 3) :
    partialC i (phase n) = (-Complex.I * (wave n i : ℂ)) • phase n := by
  funext x
  rw [phase_eq, partialC, (L n).hasFDerivAt.cexp.fderiv]
  simp [L, EuclideanSpace.inner_single_right, mul_comm]

private lemma partial_scale {f : R3 → ℂ} (hf : Differentiable ℝ f) (z : ℂ) (i : Fin 3) :
    partialC i (z • f) = z • partialC i f := by
  funext x
  rw [partialC, fderiv_const_smul (hf x)]
  rfl

private lemma lap_phase (n : Index) : lap (phase n) = (-(‖wave n‖ ^ 2 : ℝ) : ℂ) • phase n := by
  have hh (i : Fin 3) : partialC i (partialC i (phase n)) =
      (-(wave n i ^ 2 : ℝ) : ℂ) • phase n := by
    rw [partial_phase, partial_scale ((phase_smooth n).differentiable (by simp)),
      partial_phase, smul_smul]
    congr 1
    push_cast
    linear_combination (wave n i : ℂ)^2 * Complex.I_sq
  funext x
  unfold lap
  simp_rw [hh, Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul]
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]

private lemma lap_scale {f : R3 → ℂ} (hf : ContDiff ℝ ⊤ f) (z : ℂ) :
    lap (z • f) = z • lap f := by
  funext x
  rw [Pi.smul_apply, lap, lap, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : ContDiff ℝ 1 (partialC i f) :=
    (hf.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  rw [partial_scale (hf.differentiable (by simp)), partial_scale (hi.differentiable one_ne_zero)]
  rfl

lemma bilaplacian_phase (n : Index) :
    lap (lap (phase n)) = ((‖wave n‖ ^ 4 : ℝ) : ℂ) • phase n := by
  rw [lap_phase, lap_scale (phase_smooth n), lap_phase, smul_smul]
  congr 1
  push_cast
  ring

/-- Weak bilaplacian on the unit torus with one point source at the origin. -/
structure WeakCusp (ρ g : R3 → ℝ) (c : ℝ) : Prop where
  density : IntegrableOn ρ cell
  remainder : IntegrableOn g cell
  test : ∀ φ : R3 → ℂ, ContDiff ℝ ⊤ φ → (∀ a : Lattice, ∀ x, φ (a.val + x) = φ x) →
    (∫ x in cell, (ρ x : ℂ) * lap (lap φ) x) =
      (c : ℂ) * φ 0 + ∫ x in cell, (g x : ℂ) * φ x

variable {ρ g : R3 → ℝ} {c : ℝ}

lemma WeakCusp.coefficient_eq (h : WeakCusp ρ g c) (n : Index) :
    ‖wave n‖ ^ 4 • coefficient ρ n = (c : ℂ) + coefficient g n := by
  have hh := h.test _ (phase_smooth n) (phase_add n)
  have he (x : R3) : (ρ x : ℂ) * lap (lap (phase n)) x =
      ((‖wave n‖ ^ 4 : ℝ) : ℂ) * ((ρ x : ℂ) * phase n x) := by
    rw [bilaplacian_phase, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  have h₀ : phase n 0 = 1 := by simp [phase]
  simp_rw [he, integral_const_mul, h₀, mul_one] at hh
  rw [Complex.real_smul]
  exact hh

private lemma char_phase (n : Index) (x : R3) :
    (Real.fourierChar (-⟪x, frequency n⟫) : ℂ) = phase n x := by
  rw [Real.fourierChar_apply, phase, wave, real_inner_smul_left, real_inner_comm x,
    mul_neg, Complex.ofReal_neg]

variable {α : Type*} {l : Filter α} {n : α → Index}

theorem coefficient_zero (g : R3 → ℝ)
    (hn : Tendsto (fun j => ‖frequency (n j)‖) l atTop) :
    Tendsto (fun j => coefficient g (n j)) l (𝓝 0) := by
  have ht := tendsto_norm_atTop_iff_cobounded.mp hn
  rw [Metric.cobounded_eq_cocompact] at ht
  let G := cell.indicator (fun x => (g x : ℂ))
  apply ((tendsto_integral_exp_inner_smul_cocompact G).comp ht).congr
  intro j
  change (∫ x, Real.fourierChar (-⟪x, frequency (n j)⟫) • G x) = _
  have hm : MeasurableSet cell := ZSpan.fundamentalDomain_measurableSet _
  rw [coefficient, ← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards with x
  rw [Circle.smul_def, char_phase, smul_eq_mul, Set.indicator_mul_left]
  exact mul_comm _ _

/-- The integrable part vanishes at high frequency. Only the point-source
coefficient survives after multiplication by the fourth power. -/
theorem WeakCusp.tail (h : WeakCusp ρ g c)
    (hn : Tendsto (fun j => ‖frequency (n j)‖) l atTop) :
    Tendsto (fun j => ‖wave (n j)‖ ^ 4 • coefficient ρ (n j)) l (𝓝 (c : ℂ)) := by
  simp_rw [h.coefficient_eq]
  simpa using (coefficient_zero g hn).const_add (c : ℂ)

end

end QM.Schrodinger.Basis
