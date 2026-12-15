/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Recovery.Wave

/-! # Exact density and normalization in configuration space -/

open QM.ManyBody.Marginal
open MeasureTheory QM.ManyBody.CoordinateScaling
open Set Filter Finset
open scoped Topology

namespace DFT.Continuum.General.Scaling.Recovery
noncomputable section

variable {d : ℕ} {ρ φ : Site d → ℝ}

namespace Localized
variable (L : Localized φ)

variable {w : Wave d 2}

lemma half_mass (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hw : ⇑w =ᵐ[volume] L.psi) (i : Fin 2) :
    coordMarginal (μ := volume) i (fun z ↦ ‖w z‖ ^ 2) =ᵐ[volume] fun x ↦ φ x ^ 2 := by
  have he : (fun z ↦ ‖w z‖ ^ 2) =ᵐ[volume] fun z ↦ L.amp (z 0) (z 1) ^ 2 := by
    filter_upwards [hw] with z hz
    rw [hz, L.psi_sq]
  refine (coordMarginal_congr (μ := volume) i he).trans (Eventually.of_forall ?_)
  intro x
  dsimp only
  rw [← L.amp_marginal hc hk x]
  have h := (measurePreserving_piUnique (fun _ : Fin 1 ↦ (volume : Measure (Site d)))).integral_comp
    (MeasurableEquiv.piUnique _).measurableEmbedding (fun y ↦ L.amp x y ^ 2)
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with z
  fin_cases i
  · rfl
  exact congrArg (· ^ 2) (L.amp_symm (z 0) x)

lemma density (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hρ : ∀ x, ρ x = 2 * φ x ^ 2) {s : FormState d 2} (hw : ⇑s.wave =ᵐ[volume] L.psi) :
    s.density =ᵐ[volume] ρ := by
  filter_upwards [L.half_mass hc hk hw 0, L.half_mass hc hk hw 1] with x h₀ h₁
  simp only [FormState.density, totalDensity, Fintype.sum_prod_type, Fintype.sum_unique]
  change ∑ j : Fin 2, coordMarginal (μ := volume) j (fun z ↦ ‖s.wave z‖ ^ 2) x = ρ x
  rw [Fin.sum_univ_two]
  exact (congrArg₂ (· + ·) h₀ h₁).trans (by rw [hρ, two_mul])

lemma normalized [IsProbabilityMeasure (marginal φ)] (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hρ : ∀ x, ρ x = 2 * φ x ^ 2) (hw : ⇑w =ᵐ[volume] L.psi) : ‖w‖ = 1 := by
  have hi : Integrable (fun z ↦ ‖w z‖ ^ 2) := by
    apply MemLp.integrable_norm_pow (p := 2) _ (by decide)
    simpa using Lp.memLp w
  have he : ∫ x, φ x ^ 2 = 1 := by
    have hm := marginal_apply hc hk hρ Set.univ MeasurableSet.univ
    simp [hρ] at hm
    simpa [ENNReal.toReal_ofReal (integral_nonneg (fun _ ↦ sq_nonneg _))] using
      (congrArg ENNReal.toReal hm).symm
  have ht : ‖w‖ ^ 2 = 1 := calc
    _ = ∫ z, ‖w z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (x := w), L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    _ = _ := ((coord_int (μ := volume) 0 hi).2.symm.trans
      (integral_congr_ae (L.half_mass hc hk hw 0))).trans he
  nlinarith [norm_nonneg w]

lemma energy (hl : LocallyLipschitz φ) (hk : HasCompactSupport φ)
    {s : FormState d 2} (hw : ⇑s.wave =ᵐ[volume] L.psi) :
    Integrable (s.interactionIntegrand (PairKernel.coulomb d)) ∧
    s.interaction (PairKernel.coulomb d) ≤ bill L.C L.B := by
  have he : (fun z ↦ repulsion z * ‖L.psi z‖ ^ 2) =ᵐ[volume]
      s.interactionIntegrand (PairKernel.coulomb d) := by
    have h0 : Finset.Iio (0 : Fin 2) = ∅ := by decide
    have h1 : Finset.Iio (1 : Fin 2) = {0} := by decide
    filter_upwards [hw] with z hz
    simp [repulsion, FormState.interactionIntegrand, PairKernel.potential, Fin.sum_univ_two,
      h0, h1, hz, mul_comm]
  obtain ⟨hi, hb⟩ := L.interaction hl hk
  exact ⟨hi.congr he, (integral_congr_ae he.symm).trans_le hb⟩

end Localized

end
end DFT.Continuum.General.Scaling.Recovery
