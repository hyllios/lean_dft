/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.TimeControl

/-!
# Lower semicontinuity of the time-integrated Sobolev bound

## Main results

* `spectral_H2_fatou` passes a uniform squared H² integral bound to the coefficientwise
  limit and proves genuine H² summability at almost every time. (statement pending approval)
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Filter Set MeasureTheory Topology
open scoped ENNReal

/-- A uniform time-integrated H² estimate supplies a.e. summability of the weighted Fourier
series of the limit, as well as its squared norm bound. -/
theorem spectral_H2_fatou {D : ℕ} {τ C : ℝ} (hτ : 0 ≤ τ)
    {W : ℝ → Fn D} {A : ℕ → ℝ → Fn D}
    (hm : ∀ n t, t ∈ Icc 0 τ → MemHs 2 (A n t))
    (hc : ∀ t ∈ Icc 0 τ, ∀ q, Tendsto (fun n => A n t q) atTop (𝓝 (W t q)))
    (hw : ∀ q, AEStronglyMeasurable (fun t => W t q) (volume.restrict (Icc 0 τ)))
    (hi : ∀ n, IntervalIntegrable (fun t => normHsSq 2 (A n t)) volume 0 τ)
    (hb : ∀ n, (∫ t in (0 : ℝ)..τ, normHsSq 2 (A n t)) ≤ C) :
    (∀ᵐ t ∂volume.restrict (Icc 0 τ), MemHs 2 (W t)) ∧
      IntervalIntegrable (fun t => normHsSq 2 (W t)) volume 0 τ ∧
      (∫ t in (0 : ℝ)..τ, normHsSq 2 (W t)) ≤ C := by
  let μ := volume.restrict (Icc (0 : ℝ) τ)
  let term (f : Fn D) (q : Mom D) := (1 + kSq q ^ 2) * ‖f q‖ ^ 2
  let energy (t : ℝ) := ∑' q, ENNReal.ofReal (term (W t) q)
  let energyN (n : ℕ) (t : ℝ) := ENNReal.ofReal (normHsSq 2 (A n t))
  have hpos (f : Fn D) (q : Mom D) : 0 ≤ term f q := by dsimp [term]; positivity
  have hI (n : ℕ) : Integrable (fun t => normHsSq 2 (A n t)) μ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ).1 (hi n)
  have hM (n : ℕ) : AEMeasurable (energyN n) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hI n).aemeasurable
  have hE : AEMeasurable energy μ := by
    apply AEMeasurable.tsum
    intro q
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (aemeasurable_const.mul ((hw q).aemeasurable.norm.pow_const 2))
  have hfat (t : ℝ) (ht : t ∈ Icc 0 τ) : energy t ≤ liminf (fun n => energyN n t) atTop := by
    dsimp only [energy]
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => hpos _ q]
    have hconv := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_finsetSum s fun q _ => ((hc t ht q).norm.pow 2).const_mul (1 + kSq q ^ 2))
    change ENNReal.ofReal (∑ q ∈ s, term (W t) q) ≤ _
    rw [← hconv.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n =>
      ENNReal.ofReal_le_ofReal ((hm n t ht).sum_le_tsum s fun q _ => hpos _ q))
  have hbound (n : ℕ) : ∫⁻ t, energyN n t ∂μ ≤ ENNReal.ofReal C := by
    change (∫⁻ t, ENNReal.ofReal (normHsSq 2 (A n t)) ∂μ) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hI n)
      (Eventually.of_forall fun _ => nx_normHsSq_nonneg _ _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [μ, intervalIntegral.integral_of_le hτ, integral_Icc_eq_integral_Ioc] using hb n
  have hle : ∫⁻ t, energy t ∂μ ≤ ENNReal.ofReal C := calc
    _ ≤ ∫⁻ t, liminf (fun n => energyN n t) atTop ∂μ :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono hfat)
    _ ≤ _ := lintegral_liminf_le' hM
    _ ≤ _ := liminf_le_of_frequently_le (Eventually.of_forall hbound).frequently
  have hfin := (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hfinite := ae_lt_top' hE hfin
  have hmem : ∀ᵐ t ∂μ, MemHs 2 (W t) := by
    filter_upwards [hfinite] with t ht
    exact (ENNReal.summable_toReal ht.ne).congr fun q => ENNReal.toReal_ofReal (hpos _ q)
  have heq : (fun t => (energy t).toReal) =ᵐ[μ] fun t => normHsSq 2 (W t) := by
    filter_upwards [hmem] with t ht
    dsimp only [energy]
    rw [← ENNReal.ofReal_tsum_of_nonneg (hpos _) ht, ENNReal.toReal_ofReal]
    · rfl
    · exact nx_normHsSq_nonneg 2 _
  refine ⟨hmem, (intervalIntegrable_iff_integrableOn_Icc_of_le hτ).2
    ((integrable_toReal_of_lintegral_ne_top hE hfin).congr heq), ?_⟩
  rw [intervalIntegral.integral_of_le hτ, ← integral_Icc_eq_integral_Ioc]
  change (∫ t, normHsSq 2 (W t) ∂μ) ≤ C
  rw [← integral_congr_ae heq, integral_toReal hE hfinite]
  exact ENNReal.toReal_le_of_le_ofReal
    ((intervalIntegral.integral_nonneg hτ fun _ _ => nx_normHsSq_nonneg _ _).trans (hb 0)) hle

end DFT.Continuum.Torus.TimeDependent.Density
