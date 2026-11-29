/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TDDFT.FullSpacePrimitive
import DFT.Continuum.Torus.TDDFT.FullForcingGraph
import DFT.Continuum.Torus.TDDFT.SpectralMultiplication
import DFT.Continuum.Torus.TDDFT.PositionMain

/-!
# Strong spatial-orbital limits from the full primitive equation

The product of the common feedback and a uniformly H² orbital has an
integrable graph representative. The full-space primitive upgrade
then gives the strong Schrödinger equation on the closed interval.
-/

namespace DFT.Continuum.Torus.TDDFT

open Complex Set Filter Topology MeasureTheory
open scoped lp NNReal

variable {N D : ℕ} [NeZero N] {Vee : Fn D}

local notation3 "X" => ℓ²(Fin N → Mom D, ℂ)

omit [NeZero N] in
private theorem direct_derivative {T : ℝ} (ψ g : ℝ → X)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (g t) (Icc 0 T) t)
    (hc : ContinuousOn g (Icc 0 T)) :
    HasDerivL2N (fun t => ψ t) (fun t => g t) T ∧ ContL2N (fun t => g t) T := by
  have hm (z : X) : MemL2N z := by
    simpa [MemL2N] using (memℓp_gen_iff (by norm_num) |>.mp z.prop)
  have hn (z : X) : normL2SqN z = ‖z‖ ^ 2 := by
    simpa [normL2SqN] using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z).symm
  refine ⟨⟨fun t _ => hm (g t), fun t ht => ?_⟩, ⟨fun t _ => hm (g t), fun t ht => ?_⟩⟩
  · have h := (tendsto_iff_norm_sub_tendsto_zero.mp
      (hasDerivWithinAt_iff_tendsto_slope.mp (hd t ht))).pow 2
    simp only [zero_pow (by decide : 2 ≠ 0)] at h
    exact h.congr fun r => (hn (slope ψ t r - g t)).symm
  · have h := (tendsto_iff_norm_sub_tendsto_zero.mp (hc t ht)).pow 2
    simp only [zero_pow (by decide : 2 ≠ 0)] at h
    exact h.congr fun r => (hn (g r - g t)).symm

/-- The limit for any one spin component has the full strong time and spatial regularity. -/
theorem orbital_strong_of_primitive {v : Fn D} (hD : D ≤ 3) (hv : VeeAssumption v)
    {τ B : ℝ} (hτ : 0 ≤ τ) {W : ℝ → Fn D}
    (hW : ∀ᵐ t ∂volume.restrict (Icc 0 τ), MemHs 2 (W t))
    (hI : IntervalIntegrable (fun t => normHsSq 2 (W t)) volume 0 τ)
    (x : ℝ → Wf N D) (f : Wf N D) (h0 : x 0 = f)
    (h₂ : ∀ t ∈ Icc 0 τ, MemHsN 2 (x t) ∧ normHsSqN 2 (x t) ≤ B)
    (z H F : ℝ → X) (hz : ∀ t ∈ Icc 0 τ, (z t : Wf N D) = x t)
    (hH : ∀ t ∈ Icc 0 τ, hamAct v 0 (x t) = (H t : Wf N D))
    (hF : ∀ t ∈ Icc 0 τ, potAct (W t) (x t) = (F t : Wf N D))
    (hc : ContinuousOn z (Icc 0 τ)) (hcF : ContinuousOn F (Icc 0 τ))
    (hi : IntervalIntegrable H volume 0 τ)
    (hp : ∀ t ∈ Icc 0 τ, z t = z 0 - I • ∫ s in (0 : ℝ)..t, H s + F s) :
    IsSolution v W f τ x := by
  classical
  obtain ⟨a,R,U,d⟩ := exists_fullHamiltonianData (N := N) hv
  obtain ⟨C,hC,hb⟩ := spectral_potAct_h2 (N := N) hD
  let M (t : ℝ) := 1 + (C*B)*normHsSq 2 (W t)
  have hiM : IntervalIntegrable M volume 0 τ := intervalIntegrable_const.add (hI.const_mul (C*B))
  have hfbd : ∀ᵐ t ∂volume.restrict (Icc 0 τ), MemHsN 2 (F t) ∧ √(normHsSqN 2 (F t)) ≤ M t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,hW] with t ht hw
    rw [←hF t ht]
    obtain ⟨hm,hb'⟩ := hb _ _ hw (h₂ t ht).1
    have hh := hb'.trans (mul_le_mul_of_nonneg_left (h₂ t ht).2 (mul_nonneg hC (nx_normHsSq_nonneg _ _)))
    refine ⟨hm,?_⟩
    dsimp only [M]
    nlinarith [sq_nonneg (√(normHsSqN 2 (potAct (W t) (x t)))-1),
      Real.sq_sqrt (ne_normHsSqN_nonneg 2 (potAct (W t) (x t)))]
  obtain ⟨J,hiJ,hJ⟩ := full_forcing_inverse_integrable hv d hτ F hcF M hiM hfbd
  have ht0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl,hτ⟩
  have h₂0 : MemHsN 2 (z 0) := hz 0 ht0 ▸ (h₂ 0 ht0).1
  have h₀J := (rg_hamK_bound (N := N) hv a).choose_spec.2 (z 0) h₂0
  let z₀ : X := ⟨hamK v a (z 0), (memℓp_gen_iff (by norm_num)).2 (by simpa [MemL2N] using h₀J.1)⟩
  have hgraph (t : ℝ) (ht : t ∈ Icc 0 τ) :
      MemHsN 2 (z t) ∧ hamAct v 0 (z t) = (H t : Wf N D) := by
    rw [hz t ht]
    exact ⟨(h₂ t ht).1,hH t ht⟩
  obtain ⟨_,hz2,hcH,hd⟩ := full_strong_of_primitive d hτ (z 0) h₂0 z₀ rfl z H F J hc hcF hgraph hi hiJ hJ hp
  let g (t : ℝ) := -I • (H t + F t)
  obtain ⟨hder,hcont⟩ := direct_derivative z g hd ((hcH.add hcF).const_smul (-I))
  apply IsSolution.congr_Icc hτ (Ψ := fun t => (z t : Wf N D)) (W := W) _ (fun _ _ => rfl)
    (fun t ht => (hz t ht).symm)
  refine ⟨hz2, (hz 0 ht0).trans h0, fun t => (g t : Wf N D),hder,hcont,fun t ht => ?_⟩
  change I • (-I • (((H t : X) : Wf N D) + ((F t : X) : Wf N D))) = hamAct v (W t) (z t)
  rw [smul_smul,mul_neg,I_mul_I,neg_neg,one_smul,←hH t ht,←hF t ht,hz t ht]
  simp only [rg_hamAct_eq v (W t) 0,hamK,ofReal_zero,zero_smul,add_zero,sub_zero]

end DFT.Continuum.Torus.TDDFT
