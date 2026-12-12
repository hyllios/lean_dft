/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.HydrogenDipole
import QM.Dispersion.HydrogenLocalization
import QM.Dispersion.CoulombMultipole

/-!
# Off-diagonal Coulomb interaction of the correlated hydrogen trial

## Main results

* `hydrogen_trial_cross_term` gives the coefficient of the product–correction
  matrix element for the full interatomic Coulomb potential.
-/

namespace QM.Dispersion

open MeasureTheory Set Real Filter HydrogenPair
open scoped Topology RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "μ" => (Measure.prod (volume : Measure E) volume)

/-- The four interatomic Coulomb terms in coordinates relative to the nuclei. -/
noncomputable def interatomicCoulomb (R : ℝ) (n : E) (p : E × E) : ℝ :=
  1 / R + 1 / ‖R • n + (p.2 - p.1)‖ - 1 / ‖R • n - p.1‖ - 1 / ‖R • n + p.2‖

/-- Two factors of the cutoff enter a matrix element between localized states. -/
noncomputable def cutoffInteraction (R : ℝ) (n : E) (p : E × E) : ℝ :=
  (hydrogenCutoff R ‖p.1‖ * hydrogenCutoff R ‖p.2‖) ^ 2 * interatomicCoulomb R n p

theorem measurable_cutoffInteraction (R : ℝ) (n : E) : Measurable (cutoffInteraction R n) := by
  change Measurable (fun p : E × E => (hydrogenCutoff R ‖p.1‖ * hydrogenCutoff R ‖p.2‖) ^ 2 * _)
  simp only [interatomicCoulomb]
  have := (contDiff_hydrogenCutoff R).continuous.measurable
  fun_prop

/-- After localization, the dipole estimate extends to all electron positions. -/
theorem cutoffInteraction_dipole_error {R : ℝ} (hR : 0 < R) {n : E} (hn : ‖n‖ = 1) (p : E × E) :
    |R ^ 3 * cutoffInteraction R n p - hydrogenDipole n p.1 p.2| ≤ 40 * (‖p.1‖ + ‖p.2‖) ^ 3 / R := by
  let S := ‖p.1‖ + ‖p.2‖
  let D := hydrogenDipole n p.1 p.2
  let W := interatomicCoulomb R n p
  let c := (hydrogenCutoff R ‖p.1‖ * hydrogenCutoff R ‖p.2‖) ^ 2
  have hc : c ∈ Icc 0 1 := by
    have hi (r : ℝ) : hydrogenCutoff R r ∈ Icc 0 1 :=
      ⟨QM.Schrodinger.Kato.cutoff_nonneg _, QM.Schrodinger.Kato.cutoff_le_one _⟩
    have hb : hydrogenCutoff R ‖p.1‖ * hydrogenCutoff R ‖p.2‖ ∈ Icc 0 1 :=
      ⟨mul_nonneg (hi _).1 (hi _).1, (mul_le_mul (hi _).2 (hi _).2 (hi _).1 zero_le_one).trans_eq (one_mul 1)⟩
    exact ⟨sq_nonneg _, by dsimp [c]; nlinarith [mul_nonneg hb.1 (sub_nonneg.mpr hb.2)]⟩
  have hS : 0 ≤ S := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hlocal : |c * (R ^ 3 * W - D)| ≤ 8 * S ^ 3 / R := by
    by_cases h : 2 * S ≤ R
    · have h0 := neutralCoulomb_dipole_error hR hn p.1 p.2 h
      change |W - D / R ^ 3| ≤ 8 * S ^ 3 / R ^ 4 at h0
      have he : R ^ 3 * W - D = R ^ 3 * (W - D / R ^ 3) := by field_simp
      rw [abs_mul, abs_of_nonneg hc.1, he, abs_mul, abs_of_pos (pow_pos hR _)]
      calc _ ≤ 1 * (R ^ 3 * (8 * S ^ 3 / R ^ 4)) := mul_le_mul hc.2
                  (mul_le_mul_of_nonneg_left h0 (by positivity)) (by positivity) zero_le_one
           _ = _ := by field_simp
    · have hz : c = 0 := by
        rcases le_or_gt (R / 4) ‖p.1‖ with hx | hx
        · simp [c, hydrogenCutoff_zero hR hx]
        · have hy : R / 4 ≤ ‖p.2‖ := by dsimp [S] at h; linarith
          simp [c, hydrogenCutoff_zero hR hy]
      rw [hz, zero_mul, abs_zero]; positivity
  have hcut : |(c - 1) * D| ≤ 32 * S ^ 3 / R := by
    by_cases h : S ≤ R / 8
    · have hx : ‖p.1‖ ≤ R / 8 := by dsimp [S] at h; linarith [norm_nonneg p.2]
      have hy : ‖p.2‖ ≤ R / 8 := by dsimp [S] at h; linarith [norm_nonneg p.1]
      simp only [c, hydrogenCutoff_one hR hx, hydrogenCutoff_one hR hy, one_mul, one_pow,
        sub_self, zero_mul, abs_zero]; positivity
    · have hd : |D| ≤ 4 * S ^ 2 := (hydrogenDipole_bound hn ..).trans (by
        dsimp [S]; nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖, mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)])
      rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hc.2)]
      calc _ ≤ 1 * (4 * S ^ 2) := mul_le_mul (by linarith [hc.1]) hd (abs_nonneg _) zero_le_one
           _ ≤ _ := (le_div_iff₀ hR).mpr (by nlinarith only
                    [mul_le_mul_of_nonneg_right (show R ≤ 8 * S by linarith) (sq_nonneg S)])
  change |R ^ 3 * (c * W) - D| ≤ _
  rw [show R ^ 3 * (c * W) - D = c * (R ^ 3 * W - D) + (c - 1) * D by ring]
  exact (abs_add_le ..).trans ((add_le_add hlocal hcut).trans_eq (by dsimp [S]; ring))

/-- The spatial product of the uncut 1s state and its dipole correction.
Each positive-power trial monomial loses one radial power in each variable
when its unit-vector dipole is written as the Cartesian dipole. -/
noncomputable def trialInterference (n : E) (P : Poly) (p : E × E) : ℝ :=
  (P.map fun a => (4 * a.coeff / denominator : ℝ) *
    (slaterMoment (a.left - 1) p.1 * slaterMoment (a.right - 1) p.2 * hydrogenDipole n p.1 p.2)).sum

theorem continuous_trialInterference (n : E) (P : Poly) : Continuous (trialInterference n P) := by
  induction P with
  | nil => exact continuous_const
  | cons a P ih =>
    change Continuous (fun p => _ + trialInterference n P p)
    apply Continuous.add _ ih
    unfold slaterMoment hydrogenDipole
    fun_prop

private def termValue (a : Term) : ℚ := (4 * a.coeff / denominator : ℚ) *
  (((a.left - 1 + 4).factorial : ℚ) * (a.right - 1 + 4).factorial / 96)

private theorem trial_integrable {n : E} (hn : ‖n‖ = 1) (P : Poly) :
    Integrable (fun p => trialInterference n P p * hydrogenDipole n p.1 p.2) μ ∧
    Integrable (fun p => |trialInterference n P p| * (‖p.1‖ + ‖p.2‖) ^ 3) μ := by
  have bound (i j : ℕ) := (integrable_slaterMoment_one_add_norm i 4).mul_prod
    (integrable_slaterMoment_one_add_norm j 4)
  have hg (i j : ℕ) (p : E × E) :
      let B := slaterMoment i p.1 * slaterMoment j p.2
      let S := ‖p.1‖ + ‖p.2‖
      let D := hydrogenDipole n p.1 p.2
      B * |D| * (|D| + S ^ 3) ≤ 20 * ((slaterMoment i p.1 * (1 + ‖p.1‖) ^ 4) *
        (slaterMoment j p.2 * (1 + ‖p.2‖) ^ 4)) := by
    dsimp only
    let r := ‖p.1‖
    let s := ‖p.2‖
    let t := (1 + r) * (1 + s)
    have hr : 0 ≤ r := norm_nonneg _
    have hs : 0 ≤ s := norm_nonneg _
    have ht : 1 ≤ t := by dsimp [t]; nlinarith [mul_nonneg hr hs]
    have hS : r + s ≤ t := by dsimp [t]; nlinarith [mul_nonneg hr hs]
    have hd : |hydrogenDipole n p.1 p.2| ≤ 4 * t := (hydrogenDipole_bound hn ..).trans (by dsimp [t]; nlinarith)
    have h1 : t ≤ t ^ 3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg t),
        mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t by linarith)]
    have hsum : |hydrogenDipole n p.1 p.2| + (r + s) ^ 3 ≤ 5 * t ^ 3 := by
      linarith [pow_le_pow_left₀ (add_nonneg hr hs) hS 3]
    have hprod := mul_le_mul hd hsum (by positivity) (by linarith : 0 ≤ 4 * t)
    have hw := mul_le_mul_of_nonneg_left hprod (mul_nonneg (slaterMoment_nonneg i p.1) (slaterMoment_nonneg j p.2))
    dsimp [t, r, s] at hw
    linarith only [hw]
  let F := fun (a : Term) (p : E × E) => (4 * a.coeff / denominator : ℝ) *
    (slaterMoment (a.left - 1) p.1 * slaterMoment (a.right - 1) p.2 * hydrogenDipole n p.1 p.2)
  have hmeas (a : Term) : Continuous (F a) := by unfold F slaterMoment hydrogenDipole; fun_prop
  have hi (a : Term) : Integrable (fun p => |F a p| * (|hydrogenDipole n p.1 p.2|+(‖p.1‖ + ‖p.2‖) ^ 3)) μ := by
    apply ((bound (a.left - 1) (a.right - 1)).const_mul (|(4 * a.coeff / denominator : ℝ)| * 20)).mono'
      (by apply Continuous.aestronglyMeasurable; unfold hydrogenDipole; fun_prop)
    filter_upwards with p
    have hw := mul_le_mul_of_nonneg_left (hg (a.left - 1) (a.right - 1) p) (abs_nonneg (4 * a.coeff / denominator : ℝ))
    simp only [Real.norm_eq_abs, abs_mul, abs_abs, F, abs_of_nonneg (slaterMoment_nonneg ..),
      abs_of_nonneg (by positivity : 0 ≤ |hydrogenDipole n p.1 p.2|+(‖p.1‖ + ‖p.2‖) ^ 3)]
    linarith only [hw]
  have hP := continuous_trialInterference n
  have hdom : Integrable (fun p => |trialInterference n P p| *
      (|hydrogenDipole n p.1 p.2|+(‖p.1‖ + ‖p.2‖) ^ 3)) μ := by
    induction P with
    | nil => simp [trialInterference]
    | cons a P ih =>
      apply ((hi a).add ih).mono'
        (by apply Continuous.aestronglyMeasurable; unfold hydrogenDipole; fun_prop)
      filter_upwards with p
      change ‖|F a p + trialInterference n P p| * _‖ ≤ _ + _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_add_le ..) (by positivity)
  constructor
  · apply hdom.mono' (by apply Continuous.aestronglyMeasurable; unfold hydrogenDipole; fun_prop)
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ (‖p.1‖ + ‖p.2‖) ^ 3 by positivity]) (abs_nonneg _)
  · apply hdom.mono' (by apply Continuous.aestronglyMeasurable; fun_prop)
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (hydrogenDipole n p.1 p.2)]) (abs_nonneg _)

private theorem trial_dipole_integral {n : E} (hn : ‖n‖ = 1) (P : Poly) :
    (∫ p, trialInterference n P p * hydrogenDipole n p.1 p.2 ∂μ) =
      (((P.map termValue).sum : ℚ) : ℝ) := by
  induction P with
  | nil => simp [trialInterference]
  | cons a P ih =>
    let f := fun p : E × E => trialInterference n [a] p * hydrogenDipole n p.1 p.2
    have eqn (p : E × E) : trialInterference n (a::P) p * hydrogenDipole n p.1 p.2 =
        f p + trialInterference n P p * hydrogenDipole n p.1 p.2 := by
      simp [trialInterference, f, add_mul]
    simp_rw [eqn]
    rw [integral_add (trial_integrable hn [a]).1 (trial_integrable hn P).1, ih]
    have eqf (p : E × E) : f p = (4 * a.coeff / denominator : ℝ) *
        (slaterMoment (a.left - 1) p.1 * slaterMoment (a.right - 1) p.2 * hydrogenDipole n p.1 p.2 ^ 2) := by
      simp [f, trialInterference]; ring
    change (∫ p, f p ∂μ) + _ = _
    simp_rw [eqf]
    rw [integral_const_mul, dipole_moment_pair hn]
    simp [termValue]

/-- The trial interference is the product density times the same radial
polynomial used in the Galerkin certificate, with its unit-vector dipole. -/
theorem trialInterference_eq_amplitude (n : E) (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    trialInterference n trial (x, y) = exp (-2 * ‖x‖) * exp (-2 * ‖y‖) / π ^ 2 *
      (hydrogenDipole n x y / (‖x‖ * ‖y‖)) * amplitude trial (2 * ‖x‖,2 * ‖y‖) := by
  have lemmaP (P : Poly) (hP : ∀ a ∈ P, 0 < a.left ∧ 0 < a.right) :
      trialInterference n P (x, y) = exp (-2 * ‖x‖) * exp (-2 * ‖y‖) / π ^ 2 *
      (hydrogenDipole n x y / (‖x‖ * ‖y‖)) * amplitude P (2 * ‖x‖,2 * ‖y‖) := by
    induction P with
    | nil => simp [trialInterference, amplitude]
    | cons a P ih =>
      have ht := ih (fun b hb => hP b (List.mem_cons_of_mem _ hb))
      obtain ⟨hl, hr⟩ := hP a (by simp)
      have powL : (2 * ‖x‖) ^ a.left = (2 * ‖x‖) ^ (a.left - 1) * (2 * ‖x‖) := by
        conv_lhs => rw [← Nat.sub_add_cancel hl]; rw [pow_succ]
      have powR : (2 * ‖y‖) ^ a.right = (2 * ‖y‖) ^ (a.right - 1) * (2 * ‖y‖) := by
        conv_lhs => rw [← Nat.sub_add_cancel hr]; rw [pow_succ]
      simp only [trialInterference, List.map_cons, List.sum_cons, amplitude] at ht ⊢
      rw [ht]
      simp only [Term.value, slaterMoment, powL, powR]
      field_simp [norm_ne_zero_iff.mpr hx, norm_ne_zero_iff.mpr hy, Real.pi_ne_zero,
        show (denominator : ℝ) ≠ 0 by norm_num [denominator]]
      ring
  apply lemmaP
  intro a ha
  simp only [trial, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨i,_, j,_, rfl⟩ := ha
  exact ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩

/-- The signed Coulomb matrix element with the 16-term dipole correction is
absolutely integrable. Its error from the exact trial coefficient divided by
R³ is at most a fixed constant divided by R⁴. -/
theorem hydrogen_trial_cross_term {n : E} (hn : ‖n‖ = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R > 0,
      Integrable (fun p => trialInterference n trial p * cutoffInteraction R n p) μ ∧
      |(∫ p, trialInterference n trial p * cutoffInteraction R n p ∂μ) -
        (6313807 / 971504 : ℝ) / R ^ 3| ≤ K / R ^ 4 := by
  let F := trialInterference n trial
  let D := fun p : E × E => hydrogenDipole n p.1 p.2
  let G := fun p : E × E => |F p| * (‖p.1‖ + ‖p.2‖) ^ 3
  obtain ⟨hd, hg⟩ := trial_integrable hn trial
  have hq : (∫ p, F p * D p ∂μ) = (6313807 / 971504 : ℝ) := by
    rw [show (∫ p, F p * D p ∂μ) = _ from trial_dipole_integral hn trial]
    rw [show (trial.map termValue).sum = (6313807 / 971504 : ℚ) by decide +kernel]
    norm_num
  refine ⟨40 * ∫ p, G p ∂μ, mul_nonneg (by norm_num) (integral_nonneg (fun p => by dsimp [G]; positivity)), ?_⟩
  intro R hR
  let W := cutoffInteraction R n
  let e := fun p : E × E => F p * (R ^ 3 * W p - D p)
  have bound (p : E × E) : |e p| ≤ (40 / R) * G p := by
    rw [show |e p| = |F p| * |R ^ 3 * W p - D p| from abs_mul ..]
    calc _ ≤ |F p| * (40 * (‖p.1‖ + ‖p.2‖) ^ 3 / R) :=
                mul_le_mul_of_nonneg_left (cutoffInteraction_dipole_error hR hn p) (abs_nonneg _)
         _ = _ := by dsimp [G]; ring
  have hm : Measurable W := measurable_cutoffInteraction R n
  have herr : Integrable e μ := by
    apply (hg.const_mul (40 / R)).mono' (by
      have := (continuous_trialInterference n trial).measurable
      apply Measurable.aestronglyMeasurable
      dsimp [e, F, D, hydrogenDipole]; fun_prop)
    exact ae_of_all _ bound
  have hw : Integrable (fun p => F p * W p) μ := by
    apply ((herr.add hd).div_const (R ^ 3)).congr
    filter_upwards with p
    change (F p * (R ^ 3 * W p - D p) + F p * D p) / R ^ 3 = _
    field_simp
    ring
  refine ⟨hw, ?_⟩
  have he : (∫ p, e p ∂μ) = R ^ 3 * (∫ p, F p * W p ∂μ) - 6313807 / 971504 := by
    rw [← hq, ← integral_const_mul, ← integral_sub (hw.const_mul _) hd]
    apply integral_congr_ae; filter_upwards with p; dsimp [e]; ring
  have hh := (abs_integral_le_integral_abs (f := e)).trans
    (integral_mono_ae herr.abs (hg.const_mul (40 / R)) (ae_of_all _ bound))
  rw [he, integral_const_mul] at hh
  let I := ∫ p, F p * W p ∂μ
  let q : ℝ := 6313807 / 971504
  change |R ^ 3 * I - q| ≤ 40 / R * ∫ p, G p ∂μ at hh
  change |I - q / R ^ 3| ≤ _
  rw [show I - q / R ^ 3 = (R ^ 3 * I - q) / R ^ 3 by field_simp, abs_div, abs_of_pos (pow_pos hR 3)]
  exact (div_le_div_of_nonneg_right hh (pow_pos hR 3).le).trans_eq (by field_simp)

end QM.Dispersion
