/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TDDFT.SpectralMildLimit
import DFT.Continuum.Torus.TDDFT.SpectralStrongDuhamel

/-!
# Strong regularity of the spectral limit

## Main results

The limiting Duhamel equation yields continuity in H² and a continuous strong L² time
derivative up to both endpoints. The statement is (statement pending approval).
-/

namespace DFT.Continuum.Torus.TDDFT

open Complex Set Filter MeasureTheory Topology

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} {b : HilbertBasis ι ℂ (exchangeSector N D fermionic)} {E : ι → ℝ}
variable {hf : ∀ L : ℝ, {i | E i ≤ L}.Finite}

local notation3 "S" => ↥(exchangeSector N D fermionic)

omit [NeZero N] in
private theorem strong_continuity {τ : ℝ} (x a z : ℝ → S)
    (ha : ContHsN 2 (fun t => (a t).val) τ) (hz : ContHsN 2 (fun t => (z t).val) τ)
    (hx : ∀ t ∈ Icc 0 τ, MemHsN 2 (x t).val)
    (heq : ∀ t ∈ Icc 0 τ, x t = a t - I • z t) :
    ContHsN 2 (fun t => (x t).val) τ := by
  refine ⟨hx, fun t ht => ?_⟩
  have hlim := ((ha.2 t ht).const_mul 2).add ((hz.2 t ht).const_mul 2)
  simp only [mul_zero, add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => ne_normHsSqN_nonneg _ _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  let p : Wf N D := (a r).val - (a t).val
  let q : Wf N D := (z r).val - (z t).val
  have hp : MemHsN 2 p := ne_memHsN_sub (ha.1 r hr) (ha.1 t ht)
  have hq : MemHsN 2 q := ne_memHsN_sub (hz.1 r hr) (hz.1 t ht)
  have hI : MemHsN 2 (I • q) := by simpa [MemHsN, norm_smul] using hq
  have hnorm : normHsSqN 2 (I • q) = normHsSqN 2 q := by simp [normHsSqN]
  have hdiff : (x r).val - (x t).val = (a r - a t - I • (z r - z t)).val := by
    rw [heq r hr, heq t ht, smul_sub]
    change (a r - I • z r - (a t - I • z t)).val = _
    congr 1
    abel
  change normHsSqN 2 ((x r).val - (x t).val) ≤ _
  rw [hdiff]
  change normHsSqN 2 (p - I • q) ≤ 2 * normHsSqN 2 p + 2 * normHsSqN 2 q
  simpa only [hnorm] using ne_normHsSqN_sub_le hp hI

omit [NeZero N] in
private theorem strong_derivative {τ : ℝ} (x g : ℝ → S)
    (hd : ∀ t ∈ Icc 0 τ, HasDerivWithinAt x (g t) (Icc 0 τ) t)
    (hc : ContinuousOn g (Icc 0 τ)) :
    HasDerivL2N (fun t => (x t).val) (fun t => (g t).val) τ ∧
      ContL2N (fun t => (g t).val) τ := by
  have hm (z : S) : MemL2N z.val := by
    simpa [MemL2N] using (memℓp_gen_iff (by norm_num) |>.mp z.val.prop)
  have hn (z : S) : normL2SqN z.val = ‖z‖ ^ 2 := by
    simpa [normL2SqN] using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z.val).symm
  refine ⟨⟨fun t _ => hm (g t), fun t ht => ?_⟩, ⟨fun t _ => hm (g t), fun t ht => ?_⟩⟩
  · have h := (tendsto_iff_norm_sub_tendsto_zero.mp
      (hasDerivWithinAt_iff_tendsto_slope.mp (hd t ht))).pow 2
    simp only [zero_pow (by decide : 2 ≠ 0)] at h
    exact h.congr fun r => (hn (slope x t r - g t)).symm
  · have h := (tendsto_iff_norm_sub_tendsto_zero.mp (hc t ht)).pow 2
    simp only [zero_pow (by decide : 2 ≠ 0)] at h
    exact h.congr fun r => (hn (g r - g t)).symm

/-- A Duhamel representation of the compact limit yields its strong spatial and time regularity. -/
theorem SpectralLimitData.strong_solution_of_mild
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
    (hD : D ≤ 3) (hv : VeeAssumption Vee) {ρ ρ' ρ'' : ℝ → Fn D} {T τ B c : ℝ}
    (hτ : τ ∈ Ioc 0 T) {x₀ : S} (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c)
    {L : ℕ → ℝ} {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range} {x : ℝ → S}
    (d : SpectralLimitData b E hf Vee ρ ρ' ρ'' T τ B x₀ L ψ x)
    (hW : let Φ := fun t => ((x t).val : Wf N D)
          let W := nlsPot (fun t => nxV Vee ρ ρ'' t (Φ t)) ρ' Φ
          (∀ᵐ t ∂volume.restrict (Icc 0 τ), MemHs 2 (W t)) ∧
            IntervalIntegrable (fun t => normHsSq 2 (W t)) volume 0 τ)
    (hmild : let Φ := fun t => ((x t).val : Wf N D)
             let W := nlsPot (fun t => nxV Vee ρ ρ'' t (Φ t)) ρ' Φ
             ∀ t ∈ Icc 0 τ, x t = b.spectralEvolution E t x₀ -
               I • ∫ s in (0 : ℝ)..t, b.spectralEvolution E (t - s)
                 (sectorPotentialAction (W s) (x s))) :
    let Φ := fun t => ((x t).val : Wf N D)
    let V := fun t => nxV Vee ρ ρ'' t (Φ t)
    IsNLS Vee ρ ρ' ρ'' x₀.val τ Φ V := by
  classical
  let Φ (t : ℝ) : Wf N D := (x t).val
  let V (t : ℝ) := nxV Vee ρ ρ'' t (Φ t)
  let W := nlsPot V ρ' Φ
  let F (t : ℝ) := sectorPotentialAction (W t) (x t)
  let z (t : ℝ) := ∫ s in (0 : ℝ)..t, b.spectralEvolution E (t - s) (F s)
  obtain ⟨hcF, H, hiH, hgraph⟩ := d.forcing_of_H2 he hD hv hτ data hW
  have hc : ContinuousOn F (Icc 0 τ) := hcF
  have hiF : IntervalIntegrable F volume 0 τ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1.le).2
      (hc.integrableOn_compact isCompact_Icc)
  have hz := (spectral_duhamel_contHs b E he hv hτ.1.le F H hiF hiH hgraph).1
  have ha := spectralEvolution_contHs b E he hv x₀ data.mem_H2 τ
  have hΨ := strong_continuity x (fun t => b.spectralEvolution E t x₀) z ha hz
    (fun t ht => (d.limit_h2 t ht).1) hmild
  let A (t : ℝ) : S := if h : MemHsN 2 (x t).val then
    (spectral_hamiltonian_image hv (x t) h).choose else 0
  have hA t (ht : t ∈ Icc 0 τ) : hamAct Vee 0 (x t).val = (A t).val := by
    simpa only [A, dite_eq_left (hΨ.1 t ht)] using
      (spectral_hamiltonian_image hv (x t) (hΨ.1 t ht)).choose_spec
  let g (t : ℝ) := -I • (A t + F t)
  obtain ⟨h0, hd, hgc⟩ := (spectral_strong_duhamel_iff b E he hv hτ.1.le x₀ x A F hc hΨ hA).2
    hmild
  obtain ⟨hder, hcont⟩ := strong_derivative x g hd hgc
  have hp := d.potential he hD hv hτ data
  obtain ⟨_, hbW⟩ := hp.bounded
  refine ⟨⟨hΨ, ⟨B, d.limit_h12⟩, (fun t => (g t).val), hder, hcont⟩, hp.elliptic, hp.spec,
    hΨ, congrArg (fun z : S => (z.val : Wf N D)) h0, (fun t => (g t).val), hder, hcont, ?_⟩
  intro t ht
  have hF := sectorPotentialAction_apply hD (W t) (x t) (hbW t ht).1.memL2 (hΨ.1 t ht)
  change I • (-I • (((A t).val : Wf N D) + ((F t).val : Wf N D))) = hamAct Vee (W t) (x t).val
  rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, ← hA t ht, show ⇑(F t).val = _ from hF]
  simp only [rg_hamAct_eq Vee (W t) 0, hamK, ofReal_zero, zero_smul, add_zero, sub_zero]

/-- The compact limit solves the self-consistent Schrödinger equation in the strong class. -/
theorem SpectralLimitData.strong_solution
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
    (hD : D ≤ 3) (hv : VeeAssumption Vee) {ρ ρ' ρ'' : ℝ → Fn D} {T τ B c : ℝ}
    (hτ : τ ∈ Ioc 0 T) {x₀ : S} (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c)
    {L : ℕ → ℝ} {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range} {x : ℝ → S}
    (d : SpectralLimitData b E hf Vee ρ ρ' ρ'' T τ B x₀ L ψ x) :
    let Φ := fun t => ((x t).val : Wf N D)
    let V := fun t => nxV Vee ρ ρ'' t (Φ t)
    IsNLS Vee ρ ρ' ρ'' x₀.val τ Φ V := by
  have hp := d.potential he hD hv hτ data
  exact d.strong_solution_of_mild he hD hv hτ data ⟨hp.ae_h2, hp.integrable⟩
    (d.mild he hD hv hτ data)

end DFT.Continuum.Torus.TDDFT
