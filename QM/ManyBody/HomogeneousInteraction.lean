/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.CoordinateScaling

/-!
# Degree minus one pair interactions

## Main results

* `PairKernel.coulomb` is the Euclidean inverse-distance kernel.
* `FormState.interaction_scale` gives the scaling of the interaction expectation.
-/

noncomputable section

namespace QM.ManyBody.CoordinateScaling

open MeasureTheory

/-- Symmetric homogeneous pair interaction in spatial dimension `d`. -/
structure PairKernel (d : ℕ) where
  value : Site d → Site d → ℝ
  symmetric : ∀ x y, value x y = value y x
  homogeneous : ∀ {γ : ℝ}, 0 < γ → ∀ x y, value (γ • x) (γ • y) = γ⁻¹ * value x y

variable {d N : ℕ}

/-- Euclidean Coulomb interaction, with the value zero on the diagonal. -/
def PairKernel.coulomb (d : ℕ) : PairKernel d where
  value x y := ‖(WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖⁻¹
  symmetric x y := by
    have h : y - x = -(x - y) := by abel
    rw [h]
    congr 1
    exact (norm_neg _).symm
  homogeneous {γ} hγ x y := by
    rw [← smul_sub]
    change ‖γ • (WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖⁻¹ = _
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hγ, mul_comm]

/-- Sum of the potential over unordered pairs of distinct particles. -/
def PairKernel.potential (w : PairKernel d) (x : Config d N) : ℝ :=
  ∑ j, ∑ i ∈ Finset.Iio j, w.value (x i) (x j)

lemma PairKernel.potential_smul (w : PairKernel d) (x : Config d N) {γ : ℝ} (hγ : 0 < γ) :
    w.potential (γ • x) = γ⁻¹ * w.potential x := by
  simp only [PairKernel.potential, Pi.smul_apply, w.homogeneous hγ, Finset.mul_sum]

lemma PairKernel.potential_one (w : PairKernel d) (x : Config d 1) : w.potential x = 0 := by
  have h : Finset.Iio (0 : Fin 1) = ∅ := by decide
  simp [PairKernel.potential, h]

namespace FormState

/-- The diagonal interaction form integrand. -/
def interactionIntegrand (s : FormState d N) (w : PairKernel d) (x : Config d N) :=
  w.potential x * ‖s.wave x‖ ^ 2

/-- Interaction expectation for a state in the finite-energy form domain. -/
def interaction (s : FormState d N) (w : PairKernel d) := ∫ x, s.interactionIntegrand w x

private lemma scaled_integrand (s : FormState d N) (w : PairKernel d) {γ : ℝ} (hγ : 0 < γ) :
    (s.scale hγ).interactionIntegrand w =ᵐ[volume]
      (fun x => (γ * γ ^ (N * d)) * s.interactionIntegrand w (γ • x)) := by
  filter_upwards [Lp.dilate_ae hγ (amplitude d N γ) s.wave] with x hx
  change w.potential x * ‖Lp.dilate hγ _ _ x‖ ^ 2 = _
  rw [hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, amplitude_sq _ _ hγ]
  simp only [interactionIntegrand, w.potential_smul _ hγ]
  field_simp

lemma integrable_scale (s : FormState d N) (w : PairKernel d) {γ : ℝ} (hγ : 0 < γ)
    (hs : Integrable (s.interactionIntegrand w)) :
    Integrable ((s.scale hγ).interactionIntegrand w) :=
  ((hs.comp_smul hγ.ne').const_mul _).congr (scaled_integrand s w hγ).symm

theorem interaction_scale (s : FormState d N) (w : PairKernel d) {γ : ℝ} (hγ : 0 < γ) :
    (s.scale hγ).interaction w = γ * s.interaction w := by
  rw [interaction, integral_congr_ae (scaled_integrand s w hγ), integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (s.interactionIntegrand w) γ (hR := hγ.le)]
  rw [config_finrank, smul_eq_mul]
  change _ = γ * ∫ x, s.interactionIntegrand w x
  field_simp

lemma interaction_one (s : FormState d 1) (w : PairKernel d) : s.interaction w = 0 := by
  simp [interaction, interactionIntegrand, w.potential_one]

end FormState

end QM.ManyBody.CoordinateScaling
