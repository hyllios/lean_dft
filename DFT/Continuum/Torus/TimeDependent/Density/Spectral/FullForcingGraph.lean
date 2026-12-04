/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.FullHamiltonian

/-!
# Integrability of the full Hamiltonian graph

Difference quotients of the full unitary group give measurability of the shifted Hamiltonian image.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set Filter Topology MeasureTheory
open scoped lp

variable {N D : ℕ} [NeZero N]
local notation3 "X" => ℓ²(Fin N → Mom D, ℂ)

/-- If an L²-continuous forcing belongs to H² almost everywhere with an
integrable norm majorant, it has an integrable representative in the shifted graph. -/
theorem full_forcing_inverse_integrable {v : Fn D} (hv : VeeAssumption v)
    {a : ℝ} {R : X →L[ℂ] X} {U : ℝ → X ≃ₗᵢ[ℂ] X} (d : FullHamiltonianData v a R U)
    {τ : ℝ} (hτ : 0 ≤ τ) (F : ℝ → X) (hF : ContinuousOn F (Icc 0 τ)) (M : ℝ → ℝ)
    (hi : IntervalIntegrable M volume 0 τ)
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 τ), MemHsN 2 (F t) ∧ √(normHsSqN 2 (F t)) ≤ M t) :
    ∃ J : ℝ → X, IntervalIntegrable J volume 0 τ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 τ), R (J t) = F t := by
  classical
  obtain ⟨C,hC,hbnd⟩ := rg_hamK_bound (N := N) hv a
  let J (t : ℝ) : X := if ht : MemHsN 2 (F t) then
    ⟨hamK v a (F t), (memℓp_gen_iff (by norm_num)).2 (by simpa [MemL2N] using (hbnd _ ht).1)⟩ else 0
  have hgraph (t : ℝ) (ht : MemHsN 2 (F t)) : hamK v a (F t) = (J t : Wf N D) := by
    simp [J, ht]
  have hr (t : ℝ) (ht : MemHsN 2 (F t)) : R (J t) = F t := d.unique _ _ ht (hgraph t ht)
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (by dsimp [δ]; positivity : 0 < δ n).ne'⟩
  let approx (n : ℕ) (t : ℝ) := I • slope (fun s => U s (F t)) 0 (δ n) + (a : ℂ) • F t
  have hcont (n : ℕ) : ContinuousOn (approx n) (Icc 0 τ) := by
    have ha := (U (δ n)).continuous.comp_continuousOn hF
    have hzero := (U 0).continuous.comp_continuousOn hF
    exact (((ha.sub hzero).const_smul ((δ n - 0)⁻¹ : ℝ)).const_smul I).add (hF.const_smul (a : ℂ))
  have hm : AEStronglyMeasurable J (volume.restrict (Icc 0 τ)) := by
    apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hcont n).aestronglyMeasurable measurableSet_Icc)
    filter_upwards [hb] with t ht
    have hd := d.generator (J t) 0
    rw [hr t ht.1,d.zero] at hd
    have hl := ((tendsto_const_nhds (x := I)).smul (hd.tendsto_slope.comp hδ)).add
      (tendsto_const_nhds (x := (a : ℂ) • F t))
    simpa only [approx, Function.comp_def,smul_smul,mul_neg,I_mul_I,neg_neg,one_smul,
      sub_add_cancel] using hl
  refine ⟨J,(intervalIntegrable_iff_integrableOn_Icc_of_le hτ).2 ?_, ?_⟩
  · apply (((intervalIntegrable_iff_integrableOn_Icc_of_le hτ).1 hi).const_mul (√C)).mono' hm
    filter_upwards [hb] with t ht
    have hh := (hbnd _ ht.1).2
    rw [hgraph t ht.1] at hh
    have hn : ‖J t‖ ^ 2 = normL2SqN (J t) := by
      simpa [normL2SqN] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (J t)
    rw [← hn] at hh
    have hs := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul hC] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left ht.2 (Real.sqrt_nonneg _))
  · filter_upwards [hb] with t ht
    exact hr t ht.1

end DFT.Continuum.Torus.TimeDependent.Density
