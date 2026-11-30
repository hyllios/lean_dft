/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TDDFT.SpectralGalerkinExistence
import DFT.Continuum.Torus.TDDFT.SpectralEnergyDeriv
import DFT.Continuum.Torus.TDDFT.SpectralGraphEnergy
import DFT.Continuum.Torus.TDDFT.SpectralTimeControl
import ForMathlib.Analysis.ODE.IntegratedEnergy

/-!
# Uniform bounds for the spectral Galerkin solutions

Lemma 3.7 of Lauritsen–Lewin–Oldenburg (arXiv:2611.22942).

## Main results

* `paper_lemma_3_7` gives the five bounds in Lemma 3.7 on a common time interval.
  The statement is (statement pending approval).
-/

namespace DFT.Continuum.Torus.TDDFT

open Set MeasureTheory Filter Topology

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
variable {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

private theorem energy_compare {K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ a : Wf N D, MemHsN 1 a → normHsSqN 1 a / 2 ≤ rgQf Vee K a)
    {a : Wf N D} (ha : MemH12 a) :
    0 ≤ energyTwo Vee K a ∧ normH12Sq a ≤ 2 * energyTwo Vee K a ∧
      energyTwo Vee 0 a ≤ energyTwo Vee K a := by
  obtain ⟨ha1, haP⟩ := (memH12_iff_memHsN_one a).1 ha
  have h1 := hc _ ha1
  have h2 := hc _ haP
  rw [normH12Sq_eq ha, energyTwo, energyTwo]
  refine ⟨by linarith [ne_normHsSqN_nonneg 1 a, ne_normHsSqN_nonneg 1 (pSqAct a)],
    by linarith, ?_⟩
  rw [rgQf_shift (Vee := Vee) ha1 0 K, rgQf_shift (Vee := Vee) haP 0 K]
  nlinarith [mul_nonneg hK (ne_normL2SqN_nonneg a), mul_nonneg hK (ne_normL2SqN_nonneg (pSqAct a))]

set_option maxHeartbeats 2400000 in -- Compose the estimates in the nested spectral subtype.
include he in
/-- Lemma 3.7, equations (3.7)–(3.11). Each eligible spectral truncation admits the
normalized solution of (3.6) with uniform bounds. Its uniqueness is Lemma 3.6. -/
theorem paper_lemma_3_7 (hD : D ≤ 3) (hv : VeeAssumption Vee)
    (Ψ₀ : exchangeSector N D fermionic) (data : DensityData N fermionic Ψ₀.val ρ ρ' ρ'' T c) :
    ∃ T' ∈ Ioc 0 T, ∃ C ≥ 0, ∀ L > (0 : ℝ), 1 / 2 < ‖b.energyProjection E hf L Ψ₀‖ →
      let X := (b.energyProjection E hf L).range
      let p : X := ⟨b.energyProjection E hf L Ψ₀, Ψ₀, rfl⟩
      ∃ ψ : ℝ → X,
        let Φ := fun t => ((ψ t).val.val : Wf N D)
        let W := fun t => nxU Vee ρ ρ' ρ'' T t (Φ t)
        let F := fun t => spectralLin b E hf L Vee (W t) (ψ t)
        ψ 0 = (‖p‖⁻¹ : ℝ) • p ∧ (∀ t ∈ Icc 0 T, ‖ψ t‖ = 1 ∧
          HasDerivWithinAt ψ (F t) (Icc 0 T) t) ∧ ContinuousOn F (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T', energyTwo Vee 0 (Φ t) ≤ C ∧ normH12Sq (Φ t) ≤ C ∧
          √(normHsSqN 2 (Φ t)) ≤ C ∧ ‖F t‖ ≤ C) ∧
        IntervalIntegrable (fun t => normHsSq 2 (divCurrent (Φ t))) volume 0 T' ∧
        (∫ t in (0 : ℝ)..T', normHsSq 2 (divCurrent (Φ t))) ≤ C ∧
        IntervalIntegrable (fun t => normHsSq 2 (W t)) volume 0 T' ∧
        (∫ t in (0 : ℝ)..T', normHsSq 2 (W t)) ≤ C := by
  obtain ⟨K, hK, hform⟩ := rg_Qf_bounds (N := N) hv
  have hf₁ (a : Wf N D) (ha : MemHsN 1 a) := (hform K le_rfl a ha).1
  have hf₀ (a : Wf N D) (ha : MemHsN 1 a) : 0 ≤ rgQf Vee K a := by
    linarith [hf₁ a ha, ne_normHsSqN_nonneg 1 a]
  obtain ⟨A, hA, hrates⟩ := data.spectral_energy_rates hD hv K
  obtain ⟨H, hH, hH2⟩ := spectralGraph_h2_le (N := N) hv K
  obtain ⟨V, hV, hvel⟩ := spectralLin_normSq_le b E hf he hv hD
  obtain ⟨G, hG, hlog⟩ := spectralGraph_log_deriv_le b E hf he hv hD K
  let C := 4 * A + G
  have hC : 1 ≤ C := by dsimp [C]; linarith
  let z := max (4 * energyTwo Vee K Ψ₀.val) (4 * normL2SqN (hamK Vee K Ψ₀.val))
  have hz : 0 ≤ z := (mul_nonneg (by norm_num) (ne_normL2SqN_nonneg _)).trans (le_max_right _ _)
  obtain ⟨τ, hτ, B, hB, hbound⟩ := ForMathlib.integrated_energy_bounds data.T_pos hC hz
  let HB := H * (B + 1)
  let VB := V * (1 + A * (1 + 2*B)^2) * HB
  let Dmax := 2 * B + √HB + √VB
  have hB2 : B ≤ Dmax := by dsimp [Dmax]; linarith [Real.sqrt_nonneg HB, Real.sqrt_nonneg VB]
  refine ⟨τ, hτ, Dmax, hB.trans hB2, ?_⟩
  intro L hL hp
  let X := (b.energyProjection E hf L).range
  let p : X := ⟨b.energyProjection E hf L Ψ₀, Ψ₀, rfl⟩
  obtain ⟨ψ, h0, hn, ⟨v, hsol, hcont⟩, _⟩ :=
    paper_lemma_3_6_PiL b E hf L he hD hv Ψ₀ data hL hp
  let Φ (t : ℝ) := ((ψ t).val.val : Wf N D)
  let W (t : ℝ) := nxU Vee ρ ρ' ρ'' T t (Φ t)
  let F (t : ℝ) := spectralLin b E hf L Vee (W t) (ψ t)
  have hws t (ht : t ∈ Icc 0 T) : nlsPot v ρ' Φ t = W t := by
    have heq := paper_aux_isVPsi_unique hD data ht (hsol t ht).1
      (data.spectralPotential_spec b E hf he hD hv L t ht (ψ t))
    simp only [W, Φ, nxU, nlsPot, nx_clamp_of_mem ht, heq]
  have hfield (t : ℝ) (ht : t ∈ Icc 0 T) :
      spectralLin b E hf L Vee (nlsPot v ρ' Φ t) (ψ t) = F t :=
    congrArg (fun W' => spectralLin b E hf L Vee W' (ψ t)) (hws t ht)
  have hd t (ht : t ∈ Icc 0 T) : HasDerivWithinAt ψ (F t) (Icc 0 T) t :=
    (hfield t ht) ▸ (hsol t ht).2
  have hFc : ContinuousOn F (Icc 0 T) := hcont.congr (fun t ht => (hfield t ht).symm)
  have hψc : ContinuousOn ψ (Icc 0 T) := fun t ht => (hd t ht).continuousWithinAt
  have hwm := (data.spectralPotential_props b E hf he hD hv L).1
  have hwm' (t : ℝ) : MemHs 2 (W t) := hwm t (ψ t)
  obtain ⟨M, hM, hband⟩ := spectral_symbol_cutoff b E hf L he hv
  obtain ⟨_, _, hct⟩ := spectral_current_control b E hf L he hD hv
  let Ef (t : ℝ) := energyTwo Vee K (Φ t)
  let Gf (t : ℝ) := normL2SqN (hamK Vee K (Φ t))
  let J (t : ℝ) := normHsSq 2 (divCurrent (Φ t))
  let U (t : ℝ) := normHsSq 2 (W t)
  let dE (t : ℝ) := rgD Vee K M (W t) (Φ t)
  have hcompare (t : ℝ) := energy_compare hK hf₁ (hct (ψ t)).2.1
  have hE0 : Ef 0 ≤ z := by
    dsimp [Ef, Φ]
    rw [h0]
    exact (spectral_initial_energy_le b E hf L he hv K hf₀ Ψ₀ data.mem_H12 hp).trans
      (le_max_left _ _)
  have hG0 : Gf 0 ≤ z := by
    dsimp [Gf, Φ]
    rw [h0]
    exact (spectralGraph_initial_le b E hf L he hv K Ψ₀ data.mem_H2 hp).trans (le_max_right _ _)
  have hrate t (ht : t ∈ Icc 0 T) := hrates t ht M hM (Φ t) (hct (ψ t)).1
    (hct (ψ t)).2.1 (ψ t).val.prop (hct (ψ t)).2.2.2.1 ((hband _).2)
  have hsquare (t : ℝ) : (1 + normH12Sq (Φ t))^2 ≤ 4 * (1 + Ef t)^2 := by
    have h := (hcompare t).2.1
    have ha : 0 ≤ 1 + normH12Sq (Φ t) := by linarith [normH12Sq_nonneg' (hct (ψ t)).2.1]
    have hb : 1 + normH12Sq (Φ t) ≤ 2 * (1 + Ef t) := by dsimp [Ef, Φ]; linarith
    exact (pow_le_pow_left₀ ha hb 2).trans_eq (by ring)
  obtain ⟨ji, ui⟩ := data.spectral_time_integrable b E hf L he hD hv ψ hψc hn
  obtain ⟨hbg, hbj, hbu⟩ := hbound Ef dE Gf J U hE0 hG0
    (fun t _ => ⟨(hcompare t).1, ne_normL2SqN_nonneg _, nx_normHsSq_nonneg 2 _,
      nx_normHsSq_nonneg 2 _⟩) (fun t ht => by
    have hdE := spectral_energy_deriv b E hf L he hv hD K M (fun x => (hband x).1)
      (hwm' t).memL2 (hd t ht)
    obtain ⟨_, hU, hE⟩ := hrate t ht
    have hs := mul_le_mul_of_nonneg_left (hsquare t) (by linarith : 0 ≤ A)
    have hj := nx_normHsSq_nonneg 2 (divCurrent (Φ t))
    have hG' := mul_nonneg hG (sq_nonneg (1 + Ef t))
    refine ⟨hdE, ?_, ?_, ?_⟩
    · change dE t + J t / 2 ≤ _ at hE
      dsimp [C]
      nlinarith only [hs, hE, hG']
    · change U t ≤ A * ((1 + normH12Sq (Φ t)) ^ 2 + J t) at hU
      change 0 ≤ J t at hj
      dsimp [C]
      nlinarith only [hU, hs, hG', mul_nonneg hG hj, mul_nonneg (by linarith : 0 ≤ A) hj]
    · obtain ⟨d, h1, h2⟩ := hlog L ψ _ t (W t) (hwm' t) (hn t ht) (hd t ht)
      refine ⟨d, h1, h2.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
      · dsimp [C]; linarith
      · linarith [nx_normHsSq_nonneg 2 (W t)]) ji ui
  have hI : uIcc 0 τ ⊆ uIcc 0 T := by
    rw [uIcc_of_le hτ.1.le, uIcc_of_le data.T_pos.le]
    exact Icc_subset_Icc le_rfl hτ.2
  refine ⟨ψ, h0, fun t ht => ⟨hn t ht, hd t ht⟩, hFc, ?_,
    ji.mono_set hI, hbj.trans hB2, ui.mono_set hI, hbu.trans hB2⟩
  intro t ht
  have ht' : t ∈ Icc 0 T := Icc_subset_Icc le_rfl hτ.2 ht
  have heB := (hbg t ht).1
  have hgB := (hbg t ht).2
  have hcmp := hcompare t
  have hmixed : normH12Sq (Φ t) ≤ 2 * B := by linarith [hcmp.2.1]
  have hunit : normL2SqN (Φ t) = 1 := by
    have h : ‖(ψ t).val.val‖ ^ 2 = normL2SqN (Φ t) := by
      simpa [normL2SqN, Φ] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (ψ t).val.val
    change ‖ψ t‖ ^ 2 = _ at h
    simpa only [hn t ht', one_pow] using h.symm
  have hh2 : normHsSqN 2 (Φ t) ≤ HB := by
    have h := hH2 _ (hct (ψ t)).1
    rw [hunit] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hgB le_rfl) hH)
  have hW2 := (hrate t ht').1
  have hw : normL2Sq (W t) ≤ A * (1 + 2*B)^2 := hW2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith [normH12Sq_nonneg' (hct (ψ t)).2.1])
      (add_le_add le_rfl hmixed) 2) (by linarith))
  have hvb : ‖F t‖ ^ 2 ≤ VB := by
    apply (hvel L _ (hwm' t).memL2 (ψ t)).trans
    have hw0 : 0 ≤ 1 + normL2Sq (W t) := by
      have : 0 ≤ normL2Sq (W t) := tsum_nonneg fun _ => sq_nonneg _
      linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) hV) hh2
      (ne_normHsSqN_nonneg _ _) (by positivity)
  have hs := Real.sqrt_le_sqrt hh2
  have hv' := Real.le_sqrt_of_sq_le hvb
  have hx := Real.sqrt_nonneg HB
  have hy := Real.sqrt_nonneg VB
  exact ⟨(hcmp.2.2.trans heB).trans hB2, hmixed.trans (by dsimp [Dmax]; linarith),
    hs.trans (by dsimp [Dmax]; linarith), hv'.trans (by dsimp [Dmax]; linarith)⟩

end DFT.Continuum.Torus.TDDFT
