/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.CoordinateScaling
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Spin-unpolarized PBE exchange

The reduced gradient uses the Euclidean length of the three Cartesian
derivatives. The exchange energy density is zero at vacuum.

## Main results

* `enhancement_bounds` bounds the original PBE enhancement at every finite gradient.
* `energyDensity_integrable` proves absolute convergence for nonnegative C¹
  densities with integrable four-thirds power.
* `exchange_scale` proves linear scaling of the integrated exchange energy.
-/

noncomputable section

namespace DFT.Continuum.General.PBEExchange

open MeasureTheory QM.ManyBody.CoordinateScaling Real

/-- PBE upper enhancement increment. -/
def kappa : ℝ := 0.804

/-- PBE gradient coefficient at the precision of the authors' reference code. -/
def mu : ℝ := 0.2195149727645171

/-- Exchange enhancement at reduced gradient `s`. -/
def enhancement (s : ℝ) : ℝ := 1 + kappa - kappa / (1 + mu * s ^ 2 / kappa)

@[simp] theorem enhancement_zero : enhancement 0 = 1 := by simp [enhancement]

theorem enhancement_bounds (s : ℝ) : 1 ≤ enhancement s ∧ enhancement s < 1 + kappa := by
  have hk : 0 < kappa := by norm_num [kappa]
  have hm : 0 < mu := by norm_num [mu]
  have h : 0 ≤ mu * s ^ 2 / kappa := by positivity
  have hd : 0 < 1 + mu * s ^ 2 / kappa := by positivity
  unfold enhancement
  constructor
  · have := (div_le_iff₀ hd).2 (show kappa ≤ kappa * (1 + mu * s ^ 2 / kappa) by
      nlinarith [mul_nonneg hk.le h])
    linarith
  · linarith [div_pos hk hd]

/-- The positive Dirac coefficient for spin-unpolarized densities. -/
def dirac : ℝ := (3 / 4) * (3 / π) ^ (1 / 3 : ℝ)

/-- Euclidean length of the Cartesian gradient on the coordinate space `Site 3`. -/
def gradientLength (ρ : Site 3 → ℝ) (x : Site 3) : ℝ :=
  √(∑ i : Fin 3, (fderiv ℝ ρ x (Pi.single i 1)) ^ 2)

/-- Reduced gradient `|∇ρ|/(2 (3π²)^(1/3) ρ^(4/3))` on positive density. -/
def reducedGradient (ρ : Site 3 → ℝ) (x : Site 3) : ℝ :=
  gradientLength ρ x / (2 * (3 * π ^ 2) ^ (1 / 3 : ℝ) * (ρ x) ^ (4 / 3 : ℝ))

/-- Local exchange energy per volume, with value zero at a vacuum point. -/
def energyDensity (ρ : Site 3 → ℝ) (x : Site 3) : ℝ :=
  if 0 < ρ x then -dirac * (ρ x) ^ (4 / 3 : ℝ) * enhancement (reducedGradient ρ x) else 0

@[simp] theorem energyDensity_vacuum {ρ : Site 3 → ℝ} {x : Site 3} (hx : ρ x = 0) :
    energyDensity ρ x = 0 := by simp [energyDensity, hx]

/-- Integrated spin-unpolarized PBE exchange energy. -/
def exchange (ρ : Site 3 → ℝ) : ℝ := ∫ x, energyDensity ρ x

private lemma scaled_power {γ n : ℝ} (hγ : 0 < γ) (hn : 0 ≤ n) :
    (γ ^ 3 * n) ^ (4 / 3 : ℝ) = γ ^ 4 * n ^ (4 / 3 : ℝ) := by
  rw [mul_rpow (by positivity) hn, ← rpow_natCast γ 3, ← rpow_mul hγ.le]
  norm_num

private lemma gradientLength_scale (ρ : Site 3 → ℝ) (hρ : Differentiable ℝ ρ)
    {γ : ℝ} (hγ : 0 < γ) (x : Site 3) :
    gradientLength (scaleDensity γ ρ) x = γ ^ 4 * gradientLength ρ (γ • x) := by
  have hd := (((hρ (γ • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul γ)).const_smul
    (γ ^ 3)).fderiv
  have hcoord (i : Fin 3) : fderiv ℝ (scaleDensity γ ρ) x (Pi.single i 1) =
      γ ^ 4 * fderiv ℝ ρ (γ • x) (Pi.single i 1) := by
    change fderiv ℝ (γ ^ 3 • (ρ ∘ HSMul.hSMul γ)) x _ = _
    rw [hd]
    simp
    ring
  unfold gradientLength
  simp_rw [hcoord, mul_pow]
  rw [← Finset.mul_sum, sqrt_mul (by positivity), sqrt_sq (by positivity)]

private lemma energyDensity_scale (ρ : Site 3 → ℝ) (hρ : Differentiable ℝ ρ)
    (hn : ∀ x, 0 ≤ ρ x) {γ : ℝ} (hγ : 0 < γ) (x : Site 3) :
    energyDensity (scaleDensity γ ρ) x = γ ^ 4 * energyDensity ρ (γ • x) := by
  unfold energyDensity
  simp only [scaleDensity, mul_pos_iff_of_pos_left (pow_pos hγ 3)]
  split_ifs with hp
  · rw [scaled_power hγ (hn _)]
    have hs : reducedGradient (scaleDensity γ ρ) x = reducedGradient ρ (γ • x) := by
      unfold reducedGradient
      rw [gradientLength_scale ρ hρ hγ, scaleDensity, scaled_power hγ (hn _)]
      field_simp
    rw [hs]
    ring
  · simp

theorem energyDensity_integrable (ρ : Site 3 → ℝ) (hc : ContDiff ℝ 1 ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hi : Integrable fun x => (ρ x) ^ (4 / 3 : ℝ)) :
    Integrable (energyDensity ρ) := by
  have hg : Continuous (gradientLength ρ) := by
    have H := hc.continuous_fderiv (by norm_num)
    unfold gradientLength
    fun_prop
  have hd : 0 < dirac := by unfold dirac; positivity
  apply (hi.const_mul (dirac * (1 + kappa))).mono'
  · apply Measurable.aestronglyMeasurable
    unfold energyDensity reducedGradient enhancement
    have hmeas := hc.continuous.measurable
    have hgrad := hg.measurable
    apply Measurable.ite (measurableSet_lt measurable_const hmeas) _ measurable_const
    fun_prop
  · filter_upwards with x
    have hb := enhancement_bounds (reducedGradient ρ x)
    have hp := rpow_nonneg (hn x) (4 / 3 : ℝ)
    unfold energyDensity
    split_ifs
    · have hF : 0 ≤ enhancement (reducedGradient ρ x) := le_trans zero_le_one hb.1
      rw [Real.norm_eq_abs, neg_mul, neg_mul, abs_neg,
        abs_of_nonneg (mul_nonneg (mul_nonneg hd.le hp) hF)]
      calc _ ≤ (dirac * (ρ x) ^ (4 / 3 : ℝ)) * (1 + kappa) :=
              mul_le_mul_of_nonneg_left hb.2.le (mul_nonneg hd.le hp)
           _ = _ := by ring
    · simp only [norm_zero]
      exact mul_nonneg (mul_nonneg hd.le (by norm_num [kappa])) hp

theorem exchange_scale (ρ : Site 3 → ℝ) (hc : ContDiff ℝ 1 ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hi : Integrable fun x => (ρ x) ^ (4 / 3 : ℝ)) {γ : ℝ} (hγ : 0 < γ) :
    Integrable (energyDensity (scaleDensity γ ρ)) ∧
      exchange (scaleDensity γ ρ) = γ * exchange ρ := by
  have he := energyDensity_scale ρ (hc.differentiable (by norm_num)) hn hγ
  constructor
  · simpa only [funext he] using ((energyDensity_integrable ρ hc hn hi).comp_smul hγ.ne').const_mul
      (γ ^ 4)
  · unfold exchange
    simp_rw [he]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (energyDensity ρ)
      γ (hR := hγ.le)]
    simp [Site, smul_eq_mul]
    field_simp

end DFT.Continuum.General.PBEExchange
