/-
Copyright (c) 2026 Mihály A. Csirik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mihály A. Csirik, lean_dft contributors
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Newton’s radial potential and the loss from smearing a point charge

For reduced radial mass μ(s) ds, the Newton kernel is 1/max(t,s). A neutral shell
has zero exterior potential, and a positive unit mass has exterior potential 1/t.
Angular weights in [0,1] preserve the bound 2πρr² on the integrated deficit.

## Main results

* `neutral_potential_zero_outside` gives exterior cancellation.
* `weightedBackgroundLoss_bound` bounds the integrated deficit for a weighted background.
-/

open MeasureTheory Set

namespace Real.NewtonPotential

noncomputable def potential (μ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s : ℝ, μ s * (1 / max t s)

theorem reciprocal_kernel_bound (r w s t : ℝ)
    (hr : 0 < r) (hw : 0 ≤ w) (hs : s ∈ Icc r (r + w)) :
    |1 / max t s - 1 / max t r| ≤ w / r ^ 2 := by
  have hA : r ≤ max t r := le_max_right _ _
  have hB : r ≤ max t s := le_trans hs.1 (le_max_right _ _)
  have hApos : 0 < max t r := lt_of_lt_of_le hr hA
  have hBpos : 0 < max t s := lt_of_lt_of_le hr hB
  have hAB : max t r ≤ max t s := max_le_max_left t hs.1
  have hwidth : max t s - max t r ≤ w := by
    by_cases htr : t ≤ r
    · rw [max_eq_right htr, max_eq_right (le_trans htr hs.1)]
      linarith [hs.2]
    · rw [max_eq_left (le_of_not_ge htr)]
      by_cases hts : t ≤ s
      · rw [max_eq_right hts]
        linarith [hs.2]
      · rw [max_eq_left (le_of_not_ge hts)]
        simpa using hw
  have hden : r ^ 2 ≤ max t r * max t s := by
    nlinarith [mul_le_mul hA hB (le_of_lt hr) (le_of_lt hApos)]
  have hinv : 1 / max t s ≤ 1 / max t r := one_div_le_one_div_of_le hApos hAB
  have heq : 1 / max t r - 1 / max t s =
      (max t s - max t r) / (max t r * max t s) := by
    field_simp
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hinv), heq]
  exact div_le_div₀ hw hwidth (sq_pos_of_pos hr) hden

theorem potential_integrable (μ : ℝ → ℝ) (r w t : ℝ)
    (hr : 0 < r) (hμ : Integrable μ)
    (hsupport : ∀ s, s ∉ Icc r (r + w) → μ s = 0) :
    Integrable (fun s : ℝ => μ s * (1 / max t s)) := by
  have hdom : Integrable (fun s : ℝ => (1 / r) * |μ s|) := hμ.abs.const_mul (1 / r)
  apply hdom.mono'
  · apply hμ.aestronglyMeasurable.mul
    simp only [one_div]
    exact (measurable_const.max measurable_id).inv.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro s
    by_cases hs : s ∈ Icc r (r + w)
    · have hd : r ≤ max t s := le_trans hs.1 (le_max_right _ _)
      have hi := one_div_le_one_div_of_le hr hd
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
        (one_div_nonneg.mpr (le_trans (le_of_lt hr) hd))]
      nlinarith [mul_le_mul_of_nonneg_left hi (abs_nonneg (μ s))]
    · simp [hsupport s hs]

/-- Neutrality removes the reference reciprocal exactly, before estimating. -/
theorem neutral_potential_representation (μ : ℝ → ℝ) (r w t : ℝ)
    (hr : 0 < r) (hμ : Integrable μ)
    (hsupport : ∀ s, s ∉ Icc r (r + w) → μ s = 0)
    (hneut : ∫ s : ℝ, μ s = 0) :
    potential μ t = ∫ s : ℝ, μ s * (1 / max t s - 1 / max t r) := by
  simp_rw [mul_sub]
  rw [integral_sub (potential_integrable μ r w t hr hμ hsupport)
    (hμ.mul_const (1 / max t r)), integral_mul_const, hneut, zero_mul, sub_zero]
  rfl

/-- The potential of a neutral shell is controlled by its thickness and L1 mass. -/
theorem neutral_potential_bound (μ : ℝ → ℝ) (r w t : ℝ)
    (hr : 0 < r) (hw : 0 ≤ w) (hμ : Integrable μ)
    (hsupport : ∀ s, s ∉ Icc r (r + w) → μ s = 0)
    (hneut : ∫ s : ℝ, μ s = 0) :
    |potential μ t| ≤ (w / r ^ 2) * ∫ s : ℝ, |μ s| := by
  rw [neutral_potential_representation μ r w t hr hμ hsupport hneut]
  have hbound := norm_integral_le_of_norm_le (hμ.abs.const_mul (w / r ^ 2))
    (Filter.Eventually.of_forall (fun s : ℝ => show
      ‖μ s * (1 / max t s - 1 / max t r)‖ ≤ w / r ^ 2 * |μ s| from by
        by_cases hs : s ∈ Icc r (r + w)
        · rw [Real.norm_eq_abs, abs_mul]
          have hk := reciprocal_kernel_bound r w s t hr hw hs
          nlinarith [mul_le_mul_of_nonneg_left hk (abs_nonneg (μ s))]
        · simp [hsupport s hs]))
  simpa only [Real.norm_eq_abs, integral_const_mul] using hbound

/-- The same Newton potential vanishes identically outside the shell. -/
theorem neutral_potential_zero_outside (μ : ℝ → ℝ) (r w t : ℝ)
    (hsupport : ∀ s, s ∉ Icc r (r + w) → μ s = 0)
    (hneut : ∫ s : ℝ, μ s = 0) (ht : r + w ≤ t) :
    potential μ t = 0 := by
  have hf : (fun s : ℝ => μ s * (1 / max t s)) = (fun s => μ s * (1 / t)) := by
    funext s
    by_cases hs : s ∈ Icc r (r + w)
    · rw [max_eq_left (le_trans hs.2 ht)]
    · simp [hsupport s hs]
  unfold potential
  rw [hf, integral_mul_const, hneut, zero_mul]

/-- Newton's radial kernel is positive for a nonnegative radial mass. -/
theorem potential_nonnegative (μ : ℝ → ℝ) (hμ : ∀ s, 0 ≤ μ s)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ potential μ t := by
  apply integral_nonneg
  intro s
  exact mul_nonneg (hμ s) (one_div_nonneg.mpr (le_trans ht (le_max_left _ _)))

theorem potential_measurable (μ : ℝ → ℝ) (hμ : Measurable μ) :
    Measurable (potential μ) := by
  have hm : Measurable (fun p : ℝ × ℝ => μ p.2 * (1 / max p.1 p.2)) :=
    (hμ.comp measurable_snd).mul (measurable_const.div
      (measurable_fst.max measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem integrable_kernel (μ : ℝ → ℝ) (hμ : Integrable μ)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun s => μ s * (1 / max t s)) := by
  apply (hμ.abs.const_mul (1 / t)).mono'
  · apply hμ.aestronglyMeasurable.mul
    exact (measurable_const.div (measurable_const.max measurable_id)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro s
    have hden : 0 < max t s := lt_of_lt_of_le ht (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (one_div_nonneg.mpr hden.le)]
    nlinarith [mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le ht (le_max_left t s)) (abs_nonneg (μ s))]

/-- Smearing a positive unit mass cannot exceed the point-charge potential. -/
theorem potential_le_point (μ : ℝ → ℝ) (hμ : Integrable μ)
    (hpos : ∀ s, 0 ≤ μ s) (hmass : ∫ s, μ s = 1)
    {t : ℝ} (ht : 0 < t) : potential μ t ≤ 1 / t := by
  calc
    _ ≤ ∫ s, μ s * (1 / t) := by
      apply integral_mono (integrable_kernel μ hμ ht) (hμ.mul_const _)
      intro s
      exact mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le ht (le_max_left t s)) (hpos s)
    _ = 1 / t := by rw [integral_mul_const, hmass, one_mul]

theorem potential_eq_point_outside (μ : ℝ → ℝ) {r t : ℝ}
    (hsupport : ∀ s, s ∉ Icc 0 r → μ s = 0)
    (hmass : ∫ s, μ s = 1) (ht : r ≤ t) :
    potential μ t = 1 / t := by
  have heq : (fun s => μ s * (1 / max t s)) = fun s => μ s * (1 / t) := by
    funext s
    by_cases hs : s ∈ Icc 0 r
    · rw [max_eq_left (le_trans hs.2 ht)]
    · simp [hsupport s hs]
  rw [potential, heq, integral_mul_const, hmass, one_mul]

/-- The radial integrand of the point-charge minus smeared potential. -/
noncomputable def defect (μ : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ 2 * (1 / t - potential μ t)

theorem defect_bounds (μ : ℝ → ℝ) (hμ : Integrable μ)
    (hpos : ∀ s, 0 ≤ μ s) (hmass : ∫ s, μ s = 1)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ defect μ t ∧ defect μ t ≤ t := by
  rcases eq_or_lt_of_le ht with ht | ht
  · simp [← ht, defect]
  · have hlo := potential_nonnegative μ hpos ht.le
    have hhi := potential_le_point μ hμ hpos hmass ht
    have hid : t ^ 2 * (1 / t) = t := by field_simp
    constructor
    · exact mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hhi)
    · unfold defect
      nlinarith [mul_nonneg (sq_nonneg t) hlo]

theorem defect_measurable (μ : ℝ → ℝ) (hμ : Measurable μ) :
    Measurable (defect μ) :=
  (measurable_id.pow_const 2).mul
    ((measurable_const.div measurable_id).sub (potential_measurable μ hμ))

theorem defect_integrableOn (μ : ℝ → ℝ) (hμ : Integrable μ)
    (hμmeas : Measurable μ) (hpos : ∀ s, 0 ≤ μ s)
    (hmass : ∫ s, μ s = 1) (r : ℝ) : IntegrableOn (defect μ) (Icc 0 r) := by
  apply continuous_id.integrableOn_Icc.mono' (defect_measurable μ hμmeas).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hd := defect_bounds μ hμ hpos hmass ht.1
  simpa only [Real.norm_eq_abs, abs_of_nonneg hd.1, id_eq] using hd.2

/-- The angular fraction of a bounded background contributes a weight between
zero and one to the same radial Coulomb defect. -/
noncomputable def weightedBackgroundLoss (μ : ℝ → ℝ) (r ρ : ℝ)
    (weight : ℝ → ℝ) : ℝ :=
  4 * Real.pi * ρ * ∫ t in Icc (0 : ℝ) r, weight t * defect μ t

theorem weightedDefect_integrableOn (μ : ℝ → ℝ) (hμ : Integrable μ)
    (hμmeas : Measurable μ) (hpos : ∀ s, 0 ≤ μ s)
    (hmass : ∫ s, μ s = 1) (r : ℝ) (weight : ℝ → ℝ)
    (hwmeas : Measurable weight)
    (hweight : ∀ t ∈ Icc 0 r, 0 ≤ weight t ∧ weight t ≤ 1) :
    IntegrableOn (fun t => weight t * defect μ t) (Icc 0 r) := by
  apply continuous_id.integrableOn_Icc.mono'
    (hwmeas.mul (defect_measurable μ hμmeas)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hd := defect_bounds μ hμ hpos hmass ht.1
  have hw := hweight t ht
  change ‖weight t * defect μ t‖ ≤ t
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw.1 hd.1)]
  calc
    weight t * defect μ t ≤ 1 * defect μ t := mul_le_mul_of_nonneg_right hw.2 hd.1
    _ ≤ t := by simpa using hd.2

theorem weightedBackgroundLoss_bound (μ : ℝ → ℝ) (hμ : Integrable μ)
    (hpos : ∀ s, 0 ≤ μ s) (hmass : ∫ s, μ s = 1)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (weight : ℝ → ℝ)
    (hweight : ∀ t ∈ Icc 0 r, 0 ≤ weight t ∧ weight t ≤ 1) :
    weightedBackgroundLoss μ r ρ weight ≤ 2 * Real.pi * ρ * r ^ 2 := by
  have hi : (∫ t in Icc (0 : ℝ) r, weight t * defect μ t) ≤
      ∫ t in Icc (0 : ℝ) r, t := by
    apply integral_mono_of_nonneg
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact mul_nonneg (hweight t ht).1 (defect_bounds μ hμ hpos hmass ht.1).1
    · exact continuous_id.integrableOn_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hd := defect_bounds μ hμ hpos hmass ht.1
      calc
        weight t * defect μ t ≤ 1 * defect μ t :=
          mul_le_mul_of_nonneg_right (hweight t ht).2 hd.1
        _ ≤ t := by simpa using hd.2
  have hid : (∫ t in Icc (0 : ℝ) r, t) = r ^ 2 / 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr, integral_id]
    simp
  rw [hid] at hi
  unfold weightedBackgroundLoss
  nlinarith [mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ 4 * Real.pi * ρ)]

/-- A uniform background of density `rho` loses at most the Coulomb integral
over the ball, giving `2*pi*rho*r^2` for every normalized positive radial mass. -/
noncomputable def backgroundLoss (μ : ℝ → ℝ) (r ρ : ℝ) : ℝ :=
  4 * Real.pi * ρ * ∫ t in Icc (0 : ℝ) r, defect μ t

theorem backgroundLoss_bound (μ : ℝ → ℝ) (hμ : Integrable μ)
    (hpos : ∀ s, 0 ≤ μ s) (hmass : ∫ s, μ s = 1)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ) :
    backgroundLoss μ r ρ ≤ 2 * Real.pi * ρ * r ^ 2 := by
  simpa [backgroundLoss, weightedBackgroundLoss] using
    weightedBackgroundLoss_bound μ hμ hpos hmass hr hρ (fun _ => 1) (by simp)

end Real.NewtonPotential
