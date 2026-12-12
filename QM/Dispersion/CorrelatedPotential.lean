/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.HydrogenInteraction
import QM.Dispersion.CoulombShell

/-!
# Potential energy of the correlated hydrogen trial

## Main results

* `correlated_interatomic_energy` evaluates the interatomic potential energy
  of the localized Galerkin trial through order R⁻⁶.
* `correlated_mass_error_bound` bounds the normalization error by a constant times R⁻¹.
-/

namespace QM.Dispersion

open MeasureTheory Set Real HydrogenPair Filter
open scoped Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "μ" => (Measure.prod (volume : Measure E) volume)

/-- Multiplicative correction to the 1s product in Cartesian coordinates. -/
noncomputable def relativeDipoleTrial (n : E) (P : Poly) (p : E × E) : ℝ :=
  (P.map fun a => (4 * a.coeff / denominator : ℝ) * (2 * ‖p.1‖) ^ (a.left - 1) *
    (2 * ‖p.2‖) ^ (a.right - 1) * hydrogenDipole n p.1 p.2).sum

noncomputable def hydrogenProductDensity (p : E × E) : ℝ := slaterMoment 0 p.1 * slaterMoment 0 p.2

theorem trialInterference_eq_product (n : E) (P : Poly) (p : E × E) :
    trialInterference n P p = hydrogenProductDensity p * relativeDipoleTrial n P p := by
  induction P with
  | nil => simp [trialInterference, relativeDipoleTrial]
  | cons a P ih =>
    simp only [trialInterference, relativeDipoleTrial, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add]
    simp [hydrogenProductDensity, slaterMoment]
    ring

/-- The Cartesian polynomial agrees away from the nuclei with the angular
factor times the radial Galerkin solution. -/
theorem relativeDipoleTrial_eq_amplitude (n x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    relativeDipoleTrial n trial (x, y) =
      hydrogenDipole n x y / (‖x‖ * ‖y‖) * amplitude trial (2 * ‖x‖, 2 * ‖y‖) := by
  have he := trialInterference_eq_amplitude n x y hx hy
  rw [trialInterference_eq_product] at he
  have hm : hydrogenProductDensity (x, y) = exp (-2 * ‖x‖) * exp (-2 * ‖y‖) / π ^ 2 := by
    simp [hydrogenProductDensity, slaterMoment]; ring
  rw [hm, mul_assoc] at he
  exact mul_left_cancel₀ (by positivity) he

private noncomputable def weight (p : E × E) : ℝ := (1 + ‖p.1‖) * (1 + ‖p.2‖)

private theorem weight_bounds (p : E × E) :
    1 ≤ weight p ∧ ‖p.1‖ + ‖p.2‖ ≤ weight p ∧ ‖p.1‖ * ‖p.2‖ ≤ weight p := by
  unfold weight
  have := mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [norm_nonneg p.1, norm_nonneg p.2]

private theorem weighted_product_integrable (k : ℕ) :
    Integrable (fun p => hydrogenProductDensity p * weight p ^ k) μ := by
  apply ((integrable_slaterMoment_one_add_norm 0 k).mul_prod (integrable_slaterMoment_one_add_norm 0 k)).congr
  filter_upwards with p
  dsimp [hydrogenProductDensity, weight]; rw [mul_pow]; ring

private theorem trial_growth {n : E} (hn : ‖n‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |relativeDipoleTrial n trial p| ≤ C * weight p ^ 7 := by
  have aux (P : Poly) (hP : ∀ a ∈ P, a.left ≤ 4 ∧ a.right ≤ 4) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |relativeDipoleTrial n P p| ≤ C * weight p ^ 7 := by
    induction P with
    | nil => exact ⟨0, le_rfl, fun _ => by simp [relativeDipoleTrial]⟩
    | cons a P ih =>
      obtain ⟨C, hC, h⟩ := ih (fun b hb => hP b (List.mem_cons_of_mem _ hb))
      let c : ℝ := 4 * a.coeff / denominator
      refine ⟨256*|c|+C, by positivity, ?_⟩
      intro p
      obtain ⟨ht, hs, hxy⟩ := weight_bounds p
      have hh (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ weight p) (k : ℕ) (hk : k ≤ 3) :
          (2 * r) ^ k ≤ (2 * weight p) ^ 3 :=
        (pow_le_pow_left₀ (by positivity) (by linarith : 2 * r ≤ 2 * weight p) k).trans
          (pow_le_pow_right₀ (by linarith) hk)
      obtain ⟨hl, hr⟩ := hP a (by simp)
      have h1 := hh ‖p.1‖ (norm_nonneg _) (by linarith [norm_nonneg p.2]) (a.left - 1) (by omega)
      have h2 := hh ‖p.2‖ (norm_nonneg _) (by linarith [norm_nonneg p.1]) (a.right - 1) (by omega)
      have h3 := (hydrogenDipole_bound hn p.1 p.2).trans (mul_le_mul_of_nonneg_left hxy (by norm_num))
      have hpos : 0 ≤ weight p := by linarith
      have hp := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (abs_nonneg _) (by positivity)
      have hb := mul_le_mul_of_nonneg_left hp (abs_nonneg c)
      change |c * _ * _ * _ + relativeDipoleTrial n P p| ≤ _
      apply (abs_add_le ..).trans
      simp only [abs_mul, abs_pow, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _))]
      linarith only [hb, h p]
  apply aux
  intro a ha
  simp only [trial, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨i,_, j,_, rfl⟩ := ha
  exact ⟨i.isLt, j.isLt⟩

private theorem scaled_potential_bound {n : E} (hn : ‖n‖ = 1) {R : ℝ} (hR : 1 ≤ R) (p : E × E) :
    |cutoffInteraction R n p| ≤ 44 * weight p ^ 3 / R ^ 3 := by
  obtain ⟨ht, hs, hxy⟩ := weight_bounds p
  have hr : 0 < R := by linarith
  have hD := (hydrogenDipole_bound hn ..).trans (mul_le_mul_of_nonneg_left hxy (by norm_num))
  have hE := cutoffInteraction_dipole_error hr hn p
  have hS := pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hs 3
  have hpow : weight p ≤ weight p ^ 3 := by
    simpa using (pow_le_pow_right₀ ht (by decide : 1 ≤ 3))
  have hb : 40 * (‖p.1‖ + ‖p.2‖) ^ 3 / R ≤ 40 * weight p ^ 3 :=
    (div_le_self (by positivity) hR).trans (by linarith)
  apply (le_div_iff₀ (pow_pos hr 3)).2
  rw [mul_comm, ← abs_of_pos (pow_pos hr 3), ← abs_mul]
  have h := abs_add_le (R ^ 3 * cutoffInteraction R n p - hydrogenDipole n p.1 p.2) (hydrogenDipole n p.1 p.2)
  rw [sub_add_cancel] at h
  linarith only [h, hD, hE, hb, hpow]

private theorem continuous_relative (n : E) (P : Poly) : Continuous (relativeDipoleTrial n P) := by
  induction P with
  | nil => exact continuous_const
  | cons a P ih =>
    change Continuous (fun p => _ + relativeDipoleTrial n P p)
    apply Continuous.add _ ih
    unfold hydrogenDipole; fun_prop

/-- The diagonal interatomic term on the unscaled dipole correction is O(R⁻³). -/
theorem correction_interaction_bound {n : E} (hn : ‖n‖ = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R ≥ 1,
      let H := fun p => hydrogenProductDensity p * relativeDipoleTrial n trial p ^ 2 * cutoffInteraction R n p
      Integrable H μ ∧ |∫ p, H p ∂μ| ≤ K / R ^ 3 := by
  obtain ⟨C, hC, h⟩ := trial_growth hn
  let G := fun p => hydrogenProductDensity p * weight p ^ 17
  have hg : Integrable G μ := weighted_product_integrable 17
  have gpos (p : E × E) : 0 ≤ G p := by
    dsimp [G, hydrogenProductDensity, weight]
    positivity [slaterMoment_nonneg 0 p.1, slaterMoment_nonneg 0 p.2]
  have hmass : 0 ≤ ∫ p, G p ∂μ := integral_nonneg gpos
  refine ⟨44 * C ^ 2 * ∫ p, G p ∂μ, by positivity, ?_⟩
  intro R hR
  have hr : 0 < R := by linarith
  let H := fun p => hydrogenProductDensity p * relativeDipoleTrial n trial p ^ 2 * cutoffInteraction R n p
  have hp (p : E × E) : |H p| ≤ (44 * C ^ 2 / R ^ 3) * G p := by
    have hpos : 0 ≤ hydrogenProductDensity p := mul_nonneg (slaterMoment_nonneg ..) (slaterMoment_nonneg ..)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (h p) 2
    rw [sq_abs] at h2
    have hb := mul_le_mul h2 (scaled_potential_bound hn hR p) (abs_nonneg _) (sq_nonneg _)
    have hh := mul_le_mul_of_nonneg_left hb hpos
    dsimp [H, G]
    rw [abs_mul, abs_of_nonneg (mul_nonneg hpos (sq_nonneg _))]
    calc _ = hydrogenProductDensity p * (relativeDipoleTrial n trial p ^ 2 * |cutoffInteraction R n p|) := by ring
         _ ≤ _ := hh
         _ = _ := by ring
  have hi : Integrable H μ := by
    apply (hg.const_mul (44 * C ^ 2 / R ^ 3)).mono' (by
      have := measurable_cutoffInteraction R n
      have := (continuous_relative n trial).measurable
      apply Measurable.aestronglyMeasurable
      dsimp [H, hydrogenProductDensity, slaterMoment]; fun_prop)
    exact ae_of_all _ hp
  refine ⟨hi, ?_⟩
  have hh := (abs_integral_le_integral_abs (f := H)).trans
    (integral_mono_ae hi.abs (hg.const_mul (44 * C ^ 2 / R ^ 3)) (ae_of_all _ hp))
  rw [integral_const_mul] at hh
  exact hh.trans_eq (by ring)

/-- Interatomic energy density of the localized correlated trial. -/
noncomputable def correlatedPotentialDensity (R : ℝ) (n : E) (p : E × E) : ℝ :=
  hydrogenProductDensity p * (1 - relativeDipoleTrial n trial p / R ^ 3) ^ 2 * cutoffInteraction R n p

/-- The full interatomic potential contributes minus twice the trial pairing
at order R⁻⁶, with a uniform order R⁻⁷ error. -/
theorem correlated_interatomic_energy {n : E} (hn : ‖n‖ = 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ R ≥ 1, Integrable (correlatedPotentialDensity R n) μ ∧
      |(∫ p, correlatedPotentialDensity R n p ∂μ) + (2 * (6313807 / 971504 : ℝ)) / R ^ 6| ≤ A / R ^ 7 := by
  obtain ⟨K, hK, hcross⟩ := hydrogen_trial_cross_term hn
  obtain ⟨B, hB, hdiag⟩ := correction_interaction_bound hn
  refine ⟨2 * K + B, by positivity, ?_⟩
  intro R hR
  have hr : 0 < R := by linarith
  let W := cutoffInteraction R n
  let cross := fun p => trialInterference n trial p * W p
  let diag := fun p => hydrogenProductDensity p * relativeDipoleTrial n trial p ^ 2 * W p
  let direct := fun p => hydrogenProductDensity p * W p
  have hz : ‖R • n‖ = R := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn, mul_one]
  have h0 := hydrogen_direct_energy_zero (by simp : Module.finrank ℝ E = 3) (R • n)
    (norm_pos_iff.mp (hz.trans_gt hr)) (hydrogenCutoff R) (contDiff_hydrogenCutoff R).continuous
    (fun t ht => hydrogenCutoff_zero hr (by simpa [hz] using ht.le))
  let density := fun p : E × E => (hydrogenCutoff R ‖p.1‖ ^ 2 * exp (-2 * ‖p.1‖) / π) *
    (hydrogenCutoff R ‖p.2‖ ^ 2 * exp (-2 * ‖p.2‖) / π) *
    (‖R • n‖⁻¹ + ‖R • n - p.1 + p.2‖⁻¹ - ‖R • n - p.1‖⁻¹ - ‖R • n + p.2‖⁻¹)
  change Integrable density μ ∧ (∫ p, density p ∂μ) = 0 at h0
  have he : density = direct := by
    funext p
    dsimp [density, direct, hydrogenProductDensity, slaterMoment, W, cutoffInteraction, interatomicCoulomb]
    rw [hz, show R • n + (p.2 - p.1) = R • n - p.1 + p.2 by abel]
    simp only [pow_zero, one_mul, one_div, mul_pow]; ring
  rw [he] at h0
  obtain ⟨hc, hc'⟩ := hcross R hr
  obtain ⟨hd, hd'⟩ := hdiag R hR
  change |(∫ p, cross p ∂μ) - _| ≤ _ at hc'
  change |∫ p, diag p ∂μ| ≤ _ at hd'
  have split : correlatedPotentialDensity R n =
      fun p => direct p - (2 / R ^ 3) * cross p + (1 / R ^ 6) * diag p := by
    funext p
    dsimp [correlatedPotentialDensity, direct, cross, diag, W]
    rw [trialInterference_eq_product]; ring
  rw [split]
  have hsub : Integrable (fun p => direct p - (2 / R ^ 3) * cross p) μ := h0.1.sub (hc.const_mul _)
  refine ⟨hsub.add (hd.const_mul _), ?_⟩
  rw [integral_add hsub (hd.const_mul _), integral_sub h0.1 (hc.const_mul _),
    integral_const_mul, integral_const_mul, h0.2]
  let I := ∫ p, cross p ∂μ
  let J := ∫ p, diag p ∂μ
  let q : ℝ := 6313807 / 971504
  change |0 - (2 / R ^ 3) * I + (1 / R ^ 6) * J + 2 * q / R ^ 6| ≤ _
  rw [show 0 - (2 / R ^ 3) * I + (1 / R ^ 6) * J + 2 * q / R ^ 6 = J / R ^ 6 - (2 / R ^ 3) * (I - q / R ^ 3) by ring]
  apply (abs_sub ..).trans
  rw [abs_mul, abs_div, abs_of_pos (pow_pos hr 6), abs_of_pos (by positivity : 0 < 2 / R ^ 3)]
  have hh := add_le_add (div_le_div_of_nonneg_right hd' (pow_pos hr 6).le)
    (mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ 2 / R ^ 3))
  apply hh.trans
  have hsq : 1 ≤ R ^ 2 := one_le_pow₀ hR
  field_simp
  nlinarith only [mul_nonneg hB (sub_nonneg.mpr hsq)]

/-- Spatial squared density of the same localized trial used in the potential
energy, before normalizing the two-electron state. -/
noncomputable def correlatedTrialDensity (R : ℝ) (n : E) (p : E × E) : ℝ :=
  hydrogenProductDensity p * (hydrogenCutoff R ‖p.1‖ * hydrogenCutoff R ‖p.2‖) ^ 2 *
    (1 - relativeDipoleTrial n trial p / R ^ 3) ^ 2

theorem correlatedPotentialDensity_eq (R : ℝ) (n : E) (p : E × E) :
    correlatedPotentialDensity R n p = correlatedTrialDensity R n p * interatomicCoulomb R n p := by
  dsimp [correlatedPotentialDensity, correlatedTrialDensity, cutoffInteraction]; ring

private theorem correction_factor_bound {v C t R : ℝ} (hv : |v| ≤ C * t ^ 7)
    (ht : 1 ≤ t) (hR : 1 ≤ R) : (1 - v / R ^ 3) ^ 2 ≤ ((1 + C) * t ^ 7) ^ 2 := by
  have hr : 1 ≤ R ^ 3 := one_le_pow₀ hR
  have hdiv : |v / R ^ 3| ≤ C * t ^ 7 := by
    rw [abs_div, abs_of_nonneg (zero_le_one.trans hr)]
    exact (div_le_self (abs_nonneg _) hr).trans hv
  have hd := abs_sub 1 (v / R ^ 3)
  rw [abs_one] at hd
  have h : |1 - v / R ^ 3| ≤ (1 + C) * t ^ 7 := by linarith [one_le_pow₀ ht (n := 7)]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

/-- The localized correlated trial has asymptotically unit squared norm. -/
theorem tendsto_correlated_trial_mass {n : E} (hn : ‖n‖ = 1) :
    Tendsto (fun R : ℝ => ∫ p, correlatedTrialDensity R n p ∂μ) atTop (𝓝 1) := by
  obtain ⟨C, hC, h⟩ := trial_growth hn
  have hmass : (∫ p, hydrogenProductDensity p ∂μ) = 1 := by
    unfold hydrogenProductDensity
    rw [integral_prod_mul, integral_slaterMoment]
    norm_num
  rw [← hmass]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p => (1 + C) ^ 2 * (hydrogenProductDensity p * weight p ^ 14))
  · apply Eventually.of_forall
    intro R
    apply Continuous.aestronglyMeasurable
    have := (contDiff_hydrogenCutoff R).continuous
    have := continuous_relative n trial
    change Continuous (fun p : E × E => _ * _ * _)
    unfold hydrogenProductDensity slaterMoment
    fun_prop
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    apply ae_of_all
    intro p
    have hcut (r : ℝ) : |hydrogenCutoff R r| ≤ 1 := by
      unfold hydrogenCutoff
      rw [abs_of_nonneg (QM.Schrodinger.Kato.cutoff_nonneg _)]
      exact QM.Schrodinger.Kato.cutoff_le_one _
    have h2 := correction_factor_bound (h p) (weight_bounds p).1 hR
    have h3 : |hydrogenCutoff R ‖p.1‖ * hydrogenCutoff R ‖p.2‖| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (hcut _) (hcut _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs, one_pow] at h4
    have hp : 0 ≤ hydrogenProductDensity p := mul_nonneg (slaterMoment_nonneg ..) (slaterMoment_nonneg ..)
    have hb := mul_le_mul h4 h2 (sq_nonneg _) zero_le_one
    dsimp [correlatedTrialDensity]
    rw [abs_of_nonneg (by positivity)]
    calc _ = hydrogenProductDensity p * (_ * _) := mul_assoc ..
         _ ≤ _ := mul_le_mul_of_nonneg_left hb hp
         _ = _ := by ring
  · exact (weighted_product_integrable 14).const_mul _
  · apply ae_of_all
    intro p
    have ht : Tendsto (fun R : ℝ => relativeDipoleTrial n trial p / R ^ 3) atTop (𝓝 0) :=
      (tendsto_pow_atTop (by decide : 3 ≠ 0)).const_div_atTop _
    have hl := (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).pow 2).const_mul (hydrogenProductDensity p)
    simp only [sub_zero, one_pow, mul_one] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (8 * ‖p.1‖), eventually_ge_atTop (8 * ‖p.2‖)]
      with R hr hx hy
    simp [correlatedTrialDensity, hydrogenCutoff_one hr (show ‖p.1‖ ≤ R / 8 by linarith),
      hydrogenCutoff_one hr (show ‖p.2‖ ≤ R / 8 by linarith)]

/-- Uniform inverse-separation control of the normalization error. The cutoff
loss is supported where one radius exceeds R/8, and the correlation correction
has finite first and second moments in the product density. -/
theorem correlated_mass_error_bound {n : E} (hn : ‖n‖ = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ R : ℝ in atTop,
      R * |(∫ p, correlatedTrialDensity R n p ∂μ) - 1| ≤ B := by
  obtain ⟨C,hC,hv⟩ := trial_growth hn
  let G (p : E × E) := (8 + 2*C + C^2) * (hydrogenProductDensity p * weight p^14)
  have hi : Integrable G μ := (weighted_product_integrable 14).const_mul _
  have hg (p : E × E) : 0 ≤ hydrogenProductDensity p :=
    mul_nonneg (slaterMoment_nonneg ..) (slaterMoment_nonneg ..)
  have hw (p : E × E) := (weight_bounds p).1
  refine ⟨∫ p, G p ∂μ, integral_nonneg (fun p => by dsimp [G]; have := hg p; have := hw p; positivity), ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_correlated_trial_mass hn).eventually_ne one_ne_zero] with R hR hmass
  have hr : 0 < R := by linarith
  let v (p : E × E) := relativeDipoleTrial n trial p
  let a (p : E × E) := (hydrogenCutoff R ‖p.1‖ * hydrogenCutoff R ‖p.2‖)^2
  have hcut (r : ℝ) : |hydrogenCutoff R r| ≤ 1 := by
    unfold hydrogenCutoff
    rw [abs_of_nonneg (QM.Schrodinger.Kato.cutoff_nonneg _)]
    exact QM.Schrodinger.Kato.cutoff_le_one _
  have hbound (p : E × E) : ‖R * (correlatedTrialDensity R n p - hydrogenProductDensity p)‖ ≤ G p := by
    have ha : a p ≤ 1 := by
      have hh := mul_le_mul (hcut ‖p.1‖) (hcut ‖p.2‖) (abs_nonneg _) zero_le_one
      rw [← abs_mul,one_mul] at hh
      simpa only [a,sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hh 2
    have ha0 : 0 ≤ a p := sq_nonneg _
    have hloss : R * |a p-1| ≤ 8*weight p := by
      by_cases small : ‖p.1‖ ≤ R/8 ∧ ‖p.2‖ ≤ R/8
      · simp only [a,hydrogenCutoff_one hr small.1,hydrogenCutoff_one hr small.2,
          one_mul,one_pow,sub_self,abs_zero,mul_zero]
        linarith [hw p]
      · have tail : R ≤ 8*weight p := by
          have hp := (weight_bounds p).2.1
          by_contra! h
          apply small
          constructor <;> linarith [norm_nonneg p.1,norm_nonneg p.2]
        rw [abs_of_nonpos (by linarith : a p - 1 ≤ 0)]
        nlinarith [mul_nonneg hr.le ha0]
    have hdiv (k : ℕ) : 1 ≤ R^k := one_le_pow₀ hR
    have h1 : |v p / R^2| ≤ C * weight p^7 := by
      rw [abs_div,abs_of_nonneg (sq_nonneg R)]
      exact (div_le_self (abs_nonneg _) (hdiv 2)).trans (hv p)
    have h2 : |(v p)^2 / R^5| ≤ C^2 * weight p^14 := by
      rw [abs_of_nonneg (by positivity)]
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hv p) 2
      rw [sq_abs,mul_pow,← pow_mul] at hh
      exact (div_le_self (sq_nonneg _) (hdiv 5)).trans hh
    have hw1 : weight p ≤ weight p^14 := by
      simpa using pow_le_pow_right₀ (hw p) (by decide : 1 ≤ 14)
    have hw7 : weight p^7 ≤ weight p^14 := pow_le_pow_right₀ (hw p) (by decide)
    have e : R * (correlatedTrialDensity R n p - hydrogenProductDensity p) =
        hydrogenProductDensity p * (R*(a p-1) + a p*((v p)^2/R^5 - 2*(v p/R^2))) := by
      change R * (hydrogenProductDensity p * a p * (1-v p/R^3)^2 - _) = _
      field_simp [hr.ne']; ring
    rw [e, Real.norm_eq_abs,abs_mul, abs_of_nonneg (hg p)]
    have hh := abs_add_le (R*(a p-1)) (a p*((v p)^2/R^5-2*(v p/R^2)))
    rw [abs_mul,abs_of_pos hr,abs_mul,abs_of_nonneg ha0] at hh
    have hab := abs_sub ((v p)^2/R^5) (2*(v p/R^2))
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hab
    have smallA := mul_le_mul_of_nonneg_right ha (abs_nonneg ((v p)^2/R^5-2*(v p/R^2)))
    have hh' : |R*(a p-1)+a p*((v p)^2/R^5-2*(v p/R^2))| ≤
        (8+2*C+C^2)*weight p^14 := by
      nlinarith only [hh,hloss,smallA,hab,h1,h2,hw1,mul_le_mul_of_nonneg_left hw7 hC]
    exact (mul_le_mul_of_nonneg_left hh' (hg p)).trans_eq (by dsimp only [G]; ring)
  have hu : (∫ p, hydrogenProductDensity p ∂μ) = 1 := by
    unfold hydrogenProductDensity; rw [integral_prod_mul,integral_slaterMoment]; norm_num
  have hi₀ := Integrable.of_integral_ne_zero (show (∫ p, hydrogenProductDensity p ∂μ) ≠ 0 from hu.trans_ne one_ne_zero)
  have hiR := Integrable.of_integral_ne_zero hmass
  let f (p : E × E) := correlatedTrialDensity R n p - hydrogenProductDensity p
  have hf : Integrable f μ := hiR.sub hi₀
  calc
    R * |(∫ p, correlatedTrialDensity R n p ∂μ) - 1|
        = ‖∫ p, R * f p ∂μ‖ := by
            rw [integral_const_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
            simp only [f, integral_sub hiR hi₀, hu]
    _ ≤ ∫ p, ‖R * f p‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ p, G p ∂μ := integral_mono_ae (hf.const_mul R).norm hi (ae_of_all _ hbound)

/-- The normalized interatomic potential energy has limit −2q on the London
scale. The shifted atomic form supplies the separate kinetic contribution. -/
theorem tendsto_normalized_correlated_potential {n : E} (hn : ‖n‖ = 1) :
    Tendsto (fun R : ℝ => R ^ 6 * (∫ p, correlatedPotentialDensity R n p ∂μ) /
      (∫ p, correlatedTrialDensity R n p ∂μ)) atTop (𝓝 (-(2 * (6313807 / 971504 : ℝ)))) := by
  let I := fun R : ℝ => ∫ p, correlatedPotentialDensity R n p ∂μ
  let q : ℝ := 6313807 / 971504
  have ht : Tendsto (fun R : ℝ => R ^ 6 * I R) atTop (𝓝 (-(2 * q))) := by
    obtain ⟨A,_, hA⟩ := correlated_interatomic_energy hn
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero' (g := fun R : ℝ => A / R) (Eventually.of_forall (fun _ => dist_nonneg)) _
      (tendsto_id.const_div_atTop A)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hr
    have hR : 0 < R := by linarith
    have h := (hA R hr).2
    change |I R + 2 * q / R ^ 6| ≤ A / R ^ 7 at h
    rw [Real.dist_eq, sub_neg_eq_add, show R ^ 6 * I R + 2 * q = R ^ 6 * (I R + 2 * q / R ^ 6) by field_simp, abs_mul,
      abs_of_pos (pow_pos hR 6)]
    exact (mul_le_mul_of_nonneg_left h (pow_pos hR 6).le).trans_eq (by field_simp)
  simpa only [Pi.div_def, div_one] using ht.div (tendsto_correlated_trial_mass hn) one_ne_zero

end QM.Dispersion
