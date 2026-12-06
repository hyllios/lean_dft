/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.HomogeneousInteraction
import Mathlib.Basic.Real.Pointwise

/-!
# Uniform coordinate scaling of continuum density functionals

## Main results

* `uniformCoordinateScaling` gives the kinetic, exchange and coupling-constant identities
  and the two Levy–Perdew correlation inequalities for a degree minus one pair interaction.
* `correlation_one` shows why the inequalities allow equality even away from unit scale.

Statement approved by Miguel on 2026-12-06.
-/

noncomputable section

namespace DFT.Continuum.General.Scaling

open MeasureTheory QM.ManyBody.CoordinateScaling

variable {d n : ℕ}

/-- The fixed-density constrained search is over finite-interaction-energy H¹ states. -/
def Trial (n : ℕ) (w : PairKernel d) (ρ : Site d → ℝ) :=
  {s : FormState d (n + 1) // s.density =ᵐ[volume] ρ ∧ Integrable (s.interactionIntegrand w)}

variable (n) (w : PairKernel d) (ρ : Site d → ℝ)

/-- Dilation and inverse dilation identify the two constrained-search domains. -/
def trialEquiv {γ : ℝ} (hγ : 0 < γ) : Trial n w ρ ≃ Trial n w (scaleDensity γ ρ) where
  toFun s := ⟨s.val.scale hγ, (s.val.density_scale hγ).trans (scaleDensity_congr hγ s.2.1),
    s.val.integrable_scale w hγ s.2.2⟩
  invFun s := ⟨s.val.scale (inv_pos.mpr hγ), by
    have h := (s.val.density_scale (inv_pos.mpr hγ)).trans
      (scaleDensity_congr (inv_pos.mpr hγ) s.2.1)
    rwa [scaleDensity_inv hγ] at h, s.val.integrable_scale w (inv_pos.mpr hγ) s.2.2⟩
  left_inv s := Subtype.ext (s.val.scale_inv hγ)
  right_inv s := Subtype.ext (by simpa using s.val.scale_inv (inv_pos.mpr hγ))

/-- The state energy at coupling `lam`. -/
def cost (lam : ℝ) (s : Trial n w ρ) := s.val.kinetic + lam * s.val.interaction w

/-- Levy constrained-search functional at coupling `lam`. -/
def functional (lam : ℝ) : ℝ := ⨅ s : Trial n w ρ, cost n w ρ lam s

/-- Noninteracting kinetic energy. -/
def kineticEnergy := functional n w ρ 0

private lemma kinetic_eq : kineticEnergy n w ρ = ⨅ s : Trial n w ρ, s.val.kinetic := by
  simp [kineticEnergy, functional, cost]

/-- Kinetic minimizers at a prescribed density. -/
abbrev KineticMin := {s : Trial n w ρ // s.val.kinetic = kineticEnergy n w ρ}

/-- Infimum of the interaction on the whole set of kinetic minimizers. -/
def hartreeExchange := ⨅ s : KineticMin n w ρ, s.val.val.interaction w

/-- Coulomb or homogeneous Hartree integral over two independent spatial variables. -/
def hartreeIntegrand (x : Config d 2) := w.value (x 0) (x 1) * ρ (x 0) * ρ (x 1)

/-- Classical direct energy, with the factor one half for double counting. -/
def hartree := (∫ x, hartreeIntegrand w ρ x) / 2

/-- Exchange after subtracting the direct energy. -/
def exchange := hartreeExchange n w ρ - hartree w ρ

/-- Correlation energy relative to the zero-coupling kinetic and Hartree–exchange energies. -/
def correlation := functional n w ρ 1 - kineticEnergy n w ρ - hartreeExchange n w ρ

private lemma cost_scale {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) (s : Trial n w ρ) :
    cost n w (scaleDensity γ ρ) lam (trialEquiv n w ρ hγ s) =
      γ ^ 2 * s.val.kinetic + lam * γ * s.val.interaction w := by
  change (s.val.scale hγ).kinetic + lam * (s.val.scale hγ).interaction w = _
  rw [s.val.kinetic_scale, s.val.interaction_scale]
  ring

private lemma scaled_cost_eq {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) (s : Trial n w ρ) :
    cost n w (scaleDensity γ ρ) lam (trialEquiv n w ρ hγ s) =
      γ ^ 2 * cost n w ρ (lam / γ) s := by
  rw [cost_scale]
  unfold cost
  field_simp

/-- Coordinate and coupling-constant scaling, including zero coupling. -/
theorem functional_scale {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) :
    functional n w (scaleDensity γ ρ) lam = γ ^ 2 * functional n w ρ (lam / γ) := by
  unfold functional
  rw [← (trialEquiv n w ρ hγ).iInf_comp, Real.mul_iInf_of_nonneg (sq_nonneg γ)]
  exact iInf_congr (scaled_cost_eq n w ρ hγ lam)

theorem kinetic_scale {γ : ℝ} (hγ : 0 < γ) :
    kineticEnergy n w (scaleDensity γ ρ) = γ ^ 2 * kineticEnergy n w ρ := by
  simpa [kineticEnergy] using functional_scale n w ρ hγ 0

/-- The kinetic-minimizer correspondence includes degeneracies. -/
private def minEquiv {γ : ℝ} (hγ : 0 < γ) :
    KineticMin n w ρ ≃ KineticMin n w (scaleDensity γ ρ) := by
  let e := trialEquiv n w ρ hγ
  apply e.subtypeEquiv
  intro s
  change s.val.kinetic = _ ↔ (s.val.scale hγ).kinetic = _
  rw [s.val.kinetic_scale, kinetic_scale n w ρ hγ, mul_right_inj' (pow_ne_zero _ hγ.ne')]

theorem hartreeExchange_scale {γ : ℝ} (hγ : 0 < γ) :
    hartreeExchange n w (scaleDensity γ ρ) = γ * hartreeExchange n w ρ := by
  unfold hartreeExchange
  rw [← (minEquiv n w ρ hγ).iInf_comp, Real.mul_iInf_of_nonneg hγ.le]
  exact iInf_congr fun s => s.val.val.interaction_scale w hγ

private lemma hartreeIntegrand_scale {γ : ℝ} (hγ : 0 < γ) (x : Config d 2) :
    hartreeIntegrand w (scaleDensity γ ρ) x =
      (γ * γ ^ (2 * d)) * hartreeIntegrand w ρ (γ • x) := by
  simp only [hartreeIntegrand, scaleDensity, Pi.smul_apply, w.homogeneous hγ, two_mul, pow_add]
  field_simp

lemma integrable_hartree_scale {γ : ℝ} (hγ : 0 < γ) (hH : Integrable (hartreeIntegrand w ρ)) :
    Integrable (hartreeIntegrand w (scaleDensity γ ρ)) := by
  simpa only [funext (hartreeIntegrand_scale w ρ hγ)] using
    (hH.comp_smul hγ.ne').const_mul (γ * γ ^ (2 * d))

theorem hartree_scale {γ : ℝ} (hγ : 0 < γ) :
    hartree w (scaleDensity γ ρ) = γ * hartree w ρ := by
  unfold hartree
  simp_rw [hartreeIntegrand_scale w ρ hγ]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (hartreeIntegrand w ρ)
    γ (hR := hγ.le)]
  rw [config_finrank, smul_eq_mul]
  field_simp

theorem exchange_scale {γ : ℝ} (hγ : 0 < γ) :
    exchange n w (scaleDensity γ ρ) = γ * exchange n w ρ := by
  rw [exchange, hartreeExchange_scale n w ρ hγ, hartree_scale w ρ hγ, exchange, mul_sub]

/-- Finiteness of the coupled search means a lower bound on its set of trial energies. -/
def BoundedSearch (lam : ℝ) := BddBelow (Set.range (cost n w ρ lam))

lemma boundedSearch_scale {γ : ℝ} (hγ : 0 < γ) (lam : ℝ)
    (hb : BoundedSearch n w ρ (lam / γ)) : BoundedSearch n w (scaleDensity γ ρ) lam := by
  obtain ⟨L, hL⟩ := hb
  refine ⟨γ ^ 2 * L, ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨s, rfl⟩ := (trialEquiv n w ρ hγ).surjective t
  rw [scaled_cost_eq]
  exact mul_le_mul_of_nonneg_left (hL ⟨s, rfl⟩) (sq_nonneg _)

private lemma kinetic_le (s : Trial n w ρ) : kineticEnergy n w ρ ≤ s.val.kinetic := by
  rw [kinetic_eq]
  apply ciInf_le _ s
  refine ⟨0, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

private lemma compression {γ : ℝ} (hγ : 0 < γ) (hc : 1 ≤ γ)
    [Nonempty (Trial n w ρ)] (hb : BoundedSearch n w ρ 1) :
    γ * functional n w ρ 1 + (γ ^ 2 - γ) * kineticEnergy n w ρ ≤
      functional n w (scaleDensity γ ρ) 1 := by
  unfold functional
  rw [← (trialEquiv n w ρ hγ).iInf_comp]
  apply le_ciInf
  intro s
  rw [cost_scale]
  have hF := ciInf_le hb s
  change functional n w ρ 1 ≤ s.val.kinetic + 1 * s.val.interaction w at hF
  have hT := kinetic_le n w ρ s
  have hpos : 0 ≤ γ ^ 2 - γ := by nlinarith
  change γ * functional n w ρ 1 + _ ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hF hγ.le, mul_le_mul_of_nonneg_left hT hpos]

private lemma expansion {γ : ℝ} (hγ : 0 < γ) (hc : γ ≤ 1)
    [Nonempty (Trial n w ρ)] (hb : BoundedSearch n w (scaleDensity γ ρ) 1) :
    functional n w (scaleDensity γ ρ) 1 ≤
      γ * functional n w ρ 1 + (γ ^ 2 - γ) * kineticEnergy n w ρ := by
  suffices (functional n w (scaleDensity γ ρ) 1 - (γ ^ 2 - γ) * kineticEnergy n w ρ) / γ
      ≤ functional n w ρ 1 by linarith [(div_le_iff₀ hγ).mp this]
  apply le_ciInf
  intro s
  apply (div_le_iff₀ hγ).2
  have hF := ciInf_le hb (trialEquiv n w ρ hγ s)
  change functional n w (scaleDensity γ ρ) 1 ≤ cost _ _ _ _ _ at hF
  rw [cost_scale] at hF
  have hpos : 0 ≤ γ - γ ^ 2 := by nlinarith [mul_nonneg hγ.le (sub_nonneg.mpr hc)]
  unfold cost
  nlinarith only [hF, mul_le_mul_of_nonneg_left (kinetic_le n w ρ s) hpos]

/-- Uniform scaling of the spinless Euclidean constrained search. The inequalities include
one-electron systems and require no interacting minimizers. -/
theorem uniformCoordinateScaling {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (hmin : Nonempty (KineticMin n w ρ))
    (hb : BoundedSearch n w ρ 1) (hbs : BoundedSearch n w (scaleDensity γ ρ) 1)
    (hH : Integrable (hartreeIntegrand w ρ)) (hF : BoundedSearch n w ρ lam) :
    kineticEnergy n w (scaleDensity γ ρ) = γ ^ 2 * kineticEnergy n w ρ ∧
    exchange n w (scaleDensity γ ρ) = γ * exchange n w ρ ∧
    functional n w ρ lam = lam ^ 2 * functional n w (scaleDensity lam⁻¹ ρ) 1 ∧
    (1 ≤ γ → γ * correlation n w ρ ≤ correlation n w (scaleDensity γ ρ)) ∧
    (γ ≤ 1 → correlation n w (scaleDensity γ ρ) ≤ γ * correlation n w ρ) ∧
    Integrable (hartreeIntegrand w (scaleDensity γ ρ)) ∧
    BoundedSearch n w (scaleDensity lam⁻¹ ρ) 1 := by
  have : Nonempty (Trial n w ρ) := hmin.map Subtype.val
  refine ⟨kinetic_scale n w ρ hγ, exchange_scale n w ρ hγ, ?_, ?_⟩
  · rw [functional_scale n w ρ (inv_pos.mpr hlam)]
    simp [hlam.ne', inv_pow]
  · refine ⟨?_, ?_, integrable_hartree_scale w ρ hγ hH,
      boundedSearch_scale n w ρ (inv_pos.mpr hlam) 1 (by simpa using hF)⟩ <;>
      unfold correlation <;>
      rw [kinetic_scale n w ρ hγ, hartreeExchange_scale n w ρ hγ]
    · intro hc
      linarith [compression n w ρ hγ hc hb]
    · intro hc
      linarith [expansion n w ρ hγ hc hbs]

/-- With one particle the pair sum is empty at every density, so correlation vanishes. -/
theorem correlation_one (hmin : Nonempty (KineticMin 0 w ρ)) : correlation 0 w ρ = 0 := by
  have := hmin
  simp [correlation, functional, kineticEnergy, cost, hartreeExchange, FormState.interaction_one]

end DFT.Continuum.General.Scaling
