/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Momentum
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Potential
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Rates

/-!
# Integrability of the potential and current on a fixed spectral subspace

## Main results

* `spectral_current_control` bounds the mixed norm and the current's H² norm on the range.
* `DensityData.spectral_time_integrable` controls measurability and integrability before
  the uniform energy estimate. The statements are (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter MeasureTheory Topology

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite) (L : ℝ)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)

local notation3 "X" => ↥(b.energyProjection E hf L).range

include he in
/-- The cutoff-dependent bounds hold without normalization or assumptions on density data. -/
theorem spectral_current_control (hD : D ≤ 3) (hv : VeeAssumption Vee) :
    ∃ A ≥ 0, ∀ x : X, MemHsN 2 x.val.val ∧ MemH12 x.val.val ∧
      normH12Sq x.val.val ≤ A * ‖x‖ ^ 2 ∧ MemHs 2 (divCurrent x.val.val) ∧
      normHsSq 2 (divCurrent x.val.val) ≤ A * ‖x‖ ^ 4 := by
  obtain ⟨M, hM, hband⟩ := spectral_symbol_cutoff b E hf L he hv
  obtain ⟨B, hB, hb⟩ := spectralCutoff_weighted_range b E hf he hv L 0 le_rfl
  obtain ⟨J, hJ, hj⟩ := du_divCurrent_bound (N := N) hD
  let P := 1 + (M ^ 2) ^ 2
  let Q := P * (2 * B)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨max Q (P * J * Q ^ 2), hQ.trans (le_max_left _ _), fun x => ?_⟩
  let a : Wf N D := x.val.val
  obtain ⟨h2, hb2⟩ : MemHsN 2 a ∧ normHsSqN 2 a ≤ B * ‖x‖ ^ 2 := by
    change MemHsN 2 x.val.val ∧ normHsSqN 2 x.val.val ≤ B * ‖x.val‖ ^ 2
    simpa only [zero_div, Real.rpow_zero, rgMul_one] using hb x.val x.prop
  obtain ⟨h1, hb1⟩ := ne_memHsN_one h2
  have hw (q : Mom D) (hq : rgB M q = kSq q) : 1 + kSq q ^ 2 ≤ P :=
    add_le_add le_rfl (pow_le_pow_left₀ (kSq_nonneg _) (hq ▸ rgB_le_sq M q) 2)
  have hpt (p : Fin N → Mom D) : (1 + kSq (totalMom p) ^ 2) * (1 + kSqN p) * ‖a p‖ ^ 2 ≤
      P * ((1 + kSqN p ^ 1) * ‖a p‖ ^ 2) := by
    by_cases hp : a p = 0
    · simp [hp]
    · rw [pow_one, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw _ ((hband x).1 p hp))
        (by have := kSqN_nonneg p; positivity)
  have hm : MemH12 a := Summable.of_nonneg_of_le (fun p => by have := kSqN_nonneg p; positivity)
    hpt (h1.mul_left P)
  have hc : normH12Sq a ≤ Q * ‖x‖ ^ 2 := by
    have h := hm.tsum_le_tsum hpt (h1.mul_left P)
    rw [tsum_mul_left] at h
    change normH12Sq a ≤ P * normHsSqN 1 a at h
    calc normH12Sq a ≤ P * normHsSqN 1 a := h
      _ ≤ P * (2 * (B * ‖x‖ ^ 2)) := mul_le_mul_of_nonneg_left
          (hb1.trans (mul_le_mul_of_nonneg_left hb2 zero_le_two)) hP
      _ = _ := by dsimp [Q]; ring
  obtain ⟨hd, hdb⟩ := hj a hm
  have hl := hd.memL2
  have hjpt (q : Mom D) : (1 + kSq q ^ 2) * ‖divCurrent a q‖ ^ 2 ≤
      P * ‖divCurrent a q‖ ^ 2 := by
    by_cases hq : divCurrent a q = 0
    · simp [hq]
    · exact mul_le_mul_of_nonneg_right (hw q ((hband x).2 q hq)) (sq_nonneg _)
  have hd2 : MemHs 2 (divCurrent a) :=
    Summable.of_nonneg_of_le (fun q => by positivity) hjpt (hl.mul_left P)
  refine ⟨h2, hm, hc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)), hd2, ?_⟩
  have h := hd2.tsum_le_tsum hjpt (hl.mul_left P)
  rw [tsum_mul_left] at h
  calc normHsSq 2 (divCurrent a) ≤ P * normL2Sq (divCurrent a) := h
    _ ≤ P * (J * (Q * ‖x‖ ^ 2) ^ 2) := mul_le_mul_of_nonneg_left
      ((nx_normL2Sq_le_H1 hd).trans (hdb.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (normH12Sq_nonneg' hm) hc 2) hJ))) hP
    _ = (P * J * Q ^ 2) * ‖x‖ ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- A coefficient field continuous in L² and bounded in H² has integrable squared H² norm. -/
theorem potential_H2_integrable_of_bounded {T : ℝ} (hT : 0 ≤ T) (f : ℝ → Fn D)
    (hf : ∀ t ∈ Icc 0 T, MemL2 (f t))
    (hc : ∀ t ∈ Icc 0 T, Tendsto (fun s => normL2Sq (f s - f t)) (𝓝[Icc 0 T] t) (𝓝 0))
    (B : ℝ) (hB : ∀ t ∈ Icc 0 T, normHsSq 2 (f t) ≤ B) :
    IntervalIntegrable (fun t => normHsSq 2 (f t)) volume 0 T := by
  have hcoord (q : Mom D) : ContinuousOn (fun t => f t q) (Icc 0 T) := by
    intro t ht
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hz := (hc t ht).sqrt
    rw [Real.sqrt_zero] at hz
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsum := qb_memL2_sub (hf s hs) (hf t ht)
    exact Real.le_sqrt_of_sq_le (hsum.le_tsum q fun i _ => sq_nonneg _)
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
  apply IntegrableOn.of_bound (isCompact_Icc.measure_lt_top) _ B
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (nx_normHsSq_nonneg 2 _)] using hB t ht
  · exact AEStronglyMeasurable.tsum (fun q =>
      (continuousOn_const.mul ((hcoord q).norm.pow 2)).aestronglyMeasurable measurableSet_Icc)

set_option maxHeartbeats 800000 in -- L² continuity is transported through the range subtype.
include he in
/-- Both squared H² norms are time-integrable for any continuous normalized cutoff curve. -/
theorem DensityData.spectral_time_integrable {Ψ₀ : Wf N D} {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}
    (hD : D ≤ 3) (hv : VeeAssumption Vee) (data : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c)
    (ψ : ℝ → X) (hc : ContinuousOn ψ (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, ‖ψ t‖ = 1) :
    IntervalIntegrable (fun t => normHsSq 2 (divCurrent (ψ t).val.val)) volume 0 T ∧
      IntervalIntegrable (fun t => normHsSq 2 (nxU Vee ρ ρ' ρ'' T t (ψ t).val.val))
        volume 0 T := by
  obtain ⟨A, hA, ha⟩ := spectral_current_control b E hf L he hD hv
  obtain ⟨M, hM, hband⟩ := spectral_symbol_cutoff b E hf L he hv
  let G (t : ℝ) (x : X) := nxU Vee ρ ρ' ρ'' T t x.val.val
  let j (x : X) := divCurrent x.val.val
  obtain ⟨hm, _, hlip, _, htime⟩ := data.spectralPotential_props b E hf he hD hv L
  obtain ⟨K, hK, hk⟩ := hlip 1
  obtain ⟨B, hB, hr⟩ := data.spectral_energy_rates hD hv 0
  have hA12 (t : ℝ) (ht : t ∈ Icc 0 T) : normH12Sq (ψ t).val.val ≤ A := by
    simpa only [hn t ht, one_pow, mul_one] using (ha (ψ t)).2.2.1
  have hAj (t : ℝ) (ht : t ∈ Icc 0 T) : normHsSq 2 (j (ψ t)) ≤ A := by
    simpa only [hn t ht, one_pow, mul_one] using (ha (ψ t)).2.2.2.2
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 T) :
      Tendsto (fun s => ‖ψ s - ψ t‖ ^ 2) (𝓝[Icc 0 T] t) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_iff_norm_sub_tendsto_zero.mp (hc t ht)).pow 2
  obtain ⟨Cj, hCj, hjs⟩ := nx_dj_lip (N := N) hD
  constructor
  · apply potential_H2_integrable_of_bounded data.T_pos.le _ (fun t _ => (ha (ψ t)).2.2.2.1.memL2) _ A hAj
    intro t ht
    have hl := (hdiff t ht).const_mul (Cj * (2*A) * (4*A))
    rw [mul_zero] at hl
    refine squeeze_zero' (Eventually.of_forall fun _ => tsum_nonneg fun _ => sq_nonneg _) ?_ hl
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h11 (x : X) := nx_H11_le_H12 (ha x).2.1
    have hx := (hjs _ _ (ha (ψ s)).1 (ha (ψ t)).1 (h11 _).1 (h11 _).1).2
    have hy := (h11 (ψ s - ψ t)).2.trans
      (mul_le_mul_of_nonneg_left (ha (ψ s - ψ t)).2.2.1 zero_le_two)
    have hst := add_le_add ((h11 (ψ s)).2.trans
      (mul_le_mul_of_nonneg_left (hA12 s hs) zero_le_two)) ((h11 (ψ t)).2.trans
      (mul_le_mul_of_nonneg_left (hA12 t ht) zero_le_two))
    change normH11Sq (((ψ s).val.val : Wf N D) - ((ψ t).val.val : Wf N D)) ≤ _ at hy
    have hw := add_nonneg (normH11Sq_nonneg' ((ψ s).val.val : Wf N D))
      (normH11Sq_nonneg' ((ψ t).val.val : Wf N D))
    apply hx.trans
    calc Cj * _ * _ ≤ Cj * (2 * (A * ‖ψ s - ψ t‖ ^ 2)) * (2*A+2*A) := by gcongr
      _ = _ := by ring
  · apply potential_H2_integrable_of_bounded data.T_pos.le _ (fun t _ => (hm t (ψ t)).memL2) _
      (B * ((1+A)^2 + A)) ?_
    · intro t ht
      have h1 := ((hdiff t ht).const_mul (2*K)).add
        (((htime (ψ t) t).mono_left nhdsWithin_le_nhds).const_mul 2)
      simp only [mul_zero, add_zero] at h1
      refine squeeze_zero' (Eventually.of_forall fun _ => tsum_nonneg fun _ => sq_nonneg _) ?_ h1
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hv1 := hk s (ψ s) (ψ t) (hn s hs).le (hn t ht).le
      have hv2 := nx_normL2Sq_sub_le
        (qb_memL2_sub (hm s (ψ s)).memL2 (hm s (ψ t)).memL2)
        (qb_memL2_sub (hm s (ψ t)).memL2 (hm t (ψ t)).memL2)
      exact hv2.trans (by linarith)
    · intro t ht
      have hs := ha (ψ t)
      have h := (hr t ht M hM _ hs.1 hs.2.1 (ψ t).val.prop hs.2.2.2.1 ((hband _).2)).2.1
      apply h.trans
      have hR : 0 ≤ 1 + normH12Sq (ψ t).val.val := by linarith [normH12Sq_nonneg' hs.2.1]
      have hh := pow_le_pow_left₀ hR (add_le_add le_rfl (hA12 t ht)) 2
      exact mul_le_mul_of_nonneg_left (add_le_add hh (hAj t ht)) (by linarith)

end DFT.Continuum.Torus.TimeDependent.Density
