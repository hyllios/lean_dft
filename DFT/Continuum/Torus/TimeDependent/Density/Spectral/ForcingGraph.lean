/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.DuhamelDomain

/-!
# Integrability of the Hamiltonian image of a forcing term

## Main results

An integrable majorant on the spatial H² norm gives an integrable graph representative
for a continuous L² forcing. The statement is (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set Filter MeasureTheory Topology

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)

local notation3 "S" => ↥(exchangeSector N D fermionic)

set_option maxHeartbeats 800000 in -- Compose continuous and measurable maps on the sector.
include he in
/-- Spectral approximations make the Hamiltonian image of an almost-everywhere H² forcing
strongly measurable. An integrable majorant for its H² norm then makes the image integrable. -/
theorem spectral_forcing_graph_integrable (hv : VeeAssumption Vee) {T : ℝ} (hT : 0 ≤ T)
    (F : ℝ → S) (hF : ContinuousOn F (Icc 0 T)) (M : ℝ → ℝ)
    (hm : IntervalIntegrable M volume 0 T)
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 T), MemHsN 2 (F t).val ∧
      √(normHsSqN 2 (F t).val) ≤ M t) :
    ∃ H : ℝ → S, IntervalIntegrable H volume 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), MemHsN 2 (F t).val ∧
        hamAct Vee 0 (F t).val = (H t).val := by
  classical
  let H (t : ℝ) : S := if ht : MemHsN 2 (F t).val then
    (spectral_hamiltonian_image hv (F t) ht).choose else 0
  have hgraph t (ht : MemHsN 2 (F t).val) : hamAct Vee 0 (F t).val = (H t).val := by
    simpa only [H, dite_eq_left ht] using (spectral_hamiltonian_image hv (F t) ht).choose_spec
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (by dsimp [δ]; positivity : 0 < δ n).ne'⟩
  let approx (n : ℕ) (t : ℝ) :=
    I • slope (fun s => b.spectralEvolution E s (F t)) 0 (δ n)
  have hcont (n : ℕ) : ContinuousOn (approx n) (Icc 0 T) := by
    have ha : ContinuousOn (fun t => b.spectralEvolution E (δ n) (F t)) (Icc 0 T) :=
      (b.spectralEvolution E (δ n)).continuous.comp_continuousOn hF
    have hb : ContinuousOn (fun t => b.spectralEvolution E 0 (F t)) (Icc 0 T) :=
      (b.spectralEvolution E 0).continuous.comp_continuousOn hF
    exact ((ha.sub hb).const_smul ((δ n - 0)⁻¹ : ℝ)).const_smul I
  have hmH : AEStronglyMeasurable H (volume.restrict (Icc 0 T)) := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hcont n).aestronglyMeasurable measurableSet_Icc)
    filter_upwards [h] with t ht
    have hg := spectralEvolution_hasDerivAt b E he hv 0 _ _ ht.1 (hgraph t ht.1)
    have hl := tendsto_const_nhds (x := I) |>.smul (hg.tendsto_slope.comp hδ)
    simpa only [approx, Function.comp_def, b.spectralEvolution_zero, smul_smul, mul_neg,
      I_mul_I, neg_neg, one_smul] using hl
  obtain ⟨C, hC, hbound⟩ := ne_ham0_bound (N := N) hv
  refine ⟨H, (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 ?_, ?_⟩
  · have hm' := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hm
    apply (hm'.const_mul (√C)).mono' hmH
    filter_upwards [h] with t ht
    have hb := (hbound _ ht.1).2
    rw [hgraph t ht.1] at hb
    have hn : ‖H t‖ ^ 2 = normL2SqN (H t).val := by
      simpa [normL2SqN] using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (H t).val)
    rw [← hn] at hb
    have hs := Real.sqrt_le_sqrt hb
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left ht.2 (Real.sqrt_nonneg _))
  · filter_upwards [h] with t ht
    exact ⟨ht.1, hgraph t ht.1⟩

end DFT.Continuum.Torus.TimeDependent.Density
