/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar energy inequalities: completing the square, Riccati comparison, Grönwall to zero

Real-variable lemmas behind energy (a priori) estimates for evolution equations with a loss of
derivatives, as in Lemmas 3.7, 3.10 and 3.11 of Lauritsen–Lewin–Oldenburg (arXiv:2611.22942).

* Completing the square: a dissipative term `-x²` absorbs a linear term `b x`.
* Riccati comparison: `E' ≤ a E² + k` with `E(0) ≤ z₀` keeps `E ≤ 2 max z₀ 1` on an explicit
  interval `[0, τ]` (the paper's "bounded on `[0, T*/2]`").
* Integrated dissipation: `E' + g/2 ≤ K` gives `∫₀ᵀ g ≤ 2 (E(0) - E(T) + K T)`.
* Grönwall to zero: `E ≥ 0`, `E(0) = 0`, `E' ≤ C E` gives `E ≡ 0`.

Derivatives are one-sided (`HasDerivWithinAt _ _ (Ici t) t`), matching Mathlib's Grönwall API.

## Main results

* `ForMathlib.neg_sq_add_mul_le`, `ForMathlib.energy_square_bound`,
  `ForMathlib.energy_square_dissipation`
* `ForMathlib.riccati_bound`
* `ForMathlib.integral_le_of_dissipation`
* `ForMathlib.eq_zero_of_deriv_le_mul`
-/

namespace ForMathlib

open Set

/-- Completing the square: `-x² + b x ≤ b² / 4`. -/
lemma neg_sq_add_mul_le (x b : ℝ) : -x ^ 2 + b * x ≤ b ^ 2 / 4 := by
  nlinarith [sq_nonneg (x - b / 2)]

/-- The step from (3.13) to `∂ₜE₂ ≤ C E₂² + C ‖ρ‖²` in Lemma 3.7: for `c ≥ 0`,
`-x² + c (e + r) x + c (e + r)² ≤ C (e² + r²)` with `C` depending only on `c`. -/
theorem energy_square_bound {c : ℝ} (hc : 0 ≤ c) : ∃ C ≥ 0, ∀ x e r : ℝ,
    -x ^ 2 + c * (e + r) * x + c * (e + r) ^ 2 ≤ C * (e ^ 2 + r ^ 2) := by
  refine ⟨c ^ 2 / 2 + 2 * c, by positivity, fun x e r => ?_⟩
  have h1 := neg_sq_add_mul_le x (c * (e + r))
  have h2 : (e + r) ^ 2 ≤ 2 * (e ^ 2 + r ^ 2) := by nlinarith [sq_nonneg (e - r)]
  have h3 : c * (e + r) ^ 2 ≤ c * (2 * (e ^ 2 + r ^ 2)) := mul_le_mul_of_nonneg_left h2 hc
  have h4 : (c * (e + r)) ^ 2 / 4 ≤ c ^ 2 / 4 * (2 * (e ^ 2 + r ^ 2)) := by
    rw [mul_pow, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith

/-- The step to the dissipation bound (3.8): half of the dissipative term survives,
`-x² + c (e + r) x + c (e + r)² ≤ -x² / 2 + C (e + r)²`. -/
theorem energy_square_dissipation {c : ℝ} (hc : 0 ≤ c) : ∃ C ≥ 0, ∀ x e r : ℝ,
    -x ^ 2 + c * (e + r) * x + c * (e + r) ^ 2 ≤ -x ^ 2 / 2 + C * (e + r) ^ 2 := by
  refine ⟨c ^ 2 / 2 + c, by positivity, fun x e r => ?_⟩
  nlinarith [sq_nonneg (x / 2 - c * (e + r) / 2), sq_nonneg (x - c * (e + r))]

/-- The explicit existence time of the Riccati comparison: with `m = max z₀ 1`,
`τ = m / (4 a m² + k + 1)`. -/
noncomputable def riccatiTime (a k z₀ : ℝ) : ℝ :=
  max z₀ 1 / (4 * a * max z₀ 1 ^ 2 + k + 1)

lemma riccatiTime_pos {a k : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (z₀ : ℝ) : 0 < riccatiTime a k z₀ := by
  unfold riccatiTime
  have hm : (1 : ℝ) ≤ max z₀ 1 := le_max_right _ _
  apply div_pos (by linarith)
  have : 0 ≤ 4 * a * max z₀ 1 ^ 2 := by positivity
  linarith

/-- Riccati comparison (Grönwall step of Lemma 3.7): if `E' ≤ a E² + k` on `[0, T)` and
`E(0) ≤ z₀`, then `E(t) ≤ 2 max z₀ 1` for `t ∈ [0, T]` with `t ≤ riccatiTime a k z₀`. -/
theorem riccati_bound {E E' : ℝ → ℝ} {a k z₀ T : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hE : ContinuousOn E (Icc 0 T))
    (hE' : ∀ t ∈ Ico 0 T, HasDerivWithinAt E (E' t) (Ici t) t)
    (hbound : ∀ t ∈ Ico 0 T, E' t ≤ a * E t ^ 2 + k) (h0 : E 0 ≤ z₀) :
    ∀ t ∈ Icc 0 T, t ≤ riccatiTime a k z₀ → E t ≤ 2 * max z₀ 1 := by
  intro t ht htτ
  set m := max z₀ 1 with hm_def
  set L := 4 * a * m ^ 2 + k + 1 with hL_def
  have hm1 : (1 : ℝ) ≤ m := le_max_right _ _
  have ham : 0 ≤ 4 * a * m ^ 2 := by positivity
  have hL : 0 < L := by linarith
  have hτ : riccatiTime a k z₀ = m / L := rfl
  set B : ℝ → ℝ := fun s => m + L * s with hB_def
  have hBd : ∀ s, HasDerivAt B L s := fun s => by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul L).const_add m
  have hBle : ∀ s, 0 ≤ s → s ≤ m / L → 0 ≤ B s ∧ B s ≤ 2 * m := by
    intro s hs0 hsτ
    have : L * s ≤ m := by rwa [le_div_iff₀ hL, mul_comm] at hsτ
    constructor
    · simp only [hB_def]; positivity
    · simp only [hB_def]; linarith
  have key : ∀ ⦃s⦄, s ∈ Icc 0 (min T (m / L)) → E s ≤ B s := by
    refine image_le_of_deriv_right_lt_deriv_boundary (hE.mono (Icc_subset_Icc_right
      (min_le_left _ _))) (fun s hs => hE' s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩)
      (by simpa only [hB_def, mul_zero, add_zero] using h0.trans (le_max_left z₀ 1)) hBd ?_
    intro s hs hEB
    have hs' : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    obtain ⟨hB0, hB2⟩ := hBle s hs.1 (hs.2.le.trans (min_le_right _ _))
    have hsq : B s ^ 2 ≤ (2 * m) ^ 2 := pow_le_pow_left₀ hB0 hB2 2
    have := hbound s hs'
    rw [hEB] at this
    have : a * B s ^ 2 ≤ a * (2 * m) ^ 2 := mul_le_mul_of_nonneg_left hsq ha
    nlinarith
  have hmem : t ∈ Icc 0 (min T (m / L)) := ⟨ht.1, le_min ht.2 (hτ ▸ htτ)⟩
  exact (key hmem).trans (hBle t ht.1 (hτ ▸ htτ)).2

/-- Integrated dissipation (3.8): if `E' + g / 2 ≤ K` on `[0, T]`, with `E'` and `g` continuous,
then `∫₀ᵀ g ≤ 2 (E(0) - E(T) + K T)`. -/
theorem integral_le_of_dissipation {E E' g : ℝ → ℝ} {K T : ℝ} (hT : 0 ≤ T)
    (hE' : ∀ t ∈ Icc 0 T, HasDerivAt E (E' t) t) (hE'c : ContinuousOn E' (Icc 0 T))
    (hg : ContinuousOn g (Icc 0 T)) (hdiss : ∀ t ∈ Icc 0 T, E' t + g t / 2 ≤ K) :
    ∫ t in (0 : ℝ)..T, g t ≤ 2 * (E 0 - E T + K * T) := by
  have hEint : IntervalIntegrable E' MeasureTheory.volume 0 T :=
    (hE'c.mono (by rw [uIcc_of_le hT])).intervalIntegrable
  have hgint : IntervalIntegrable g MeasureTheory.volume 0 T :=
    (hg.mono (by rw [uIcc_of_le hT])).intervalIntegrable
  have hmono : ∫ t in (0 : ℝ)..T, g t ≤ ∫ t in (0 : ℝ)..T, 2 * (K - E' t) := by
    refine intervalIntegral.integral_mono_on hT hgint
      ((intervalIntegrable_const.sub hEint).const_mul 2) fun t ht => ?_
    linarith [hdiss t ht]
  have hFTC : ∫ t in (0 : ℝ)..T, E' t = E T - E 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hE' t (by rwa [uIcc_of_le hT] at ht)) hEint
  have hR : ∫ t in (0 : ℝ)..T, 2 * (K - E' t) = 2 * (K * T - (E T - E 0)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegrable_const hEint, hFTC, intervalIntegral.integral_const]
    simp [smul_eq_mul, mul_comm]
  rw [hR] at hmono
  linarith

/-- Grönwall to zero (Lemmas 3.10, 3.11): a nonnegative `E` with `E(0) = 0` and `E' ≤ C E` on
`[0, T)` vanishes on `[0, T]`. -/
theorem eq_zero_of_deriv_le_mul {E E' : ℝ → ℝ} {C T : ℝ}
    (hE : ContinuousOn E (Icc 0 T))
    (hE' : ∀ t ∈ Ico 0 T, HasDerivWithinAt E (E' t) (Ici t) t)
    (hbound : ∀ t ∈ Ico 0 T, E' t ≤ C * E t) (hnonneg : ∀ t ∈ Icc 0 T, 0 ≤ E t) (h0 : E 0 = 0) :
    ∀ t ∈ Icc 0 T, E t = 0 := by
  intro t ht
  have hle := le_gronwallBound_of_liminf_deriv_right_le (δ := 0) (K := C) (ε := 0) hE
    (fun x hx r hr => (hE' x hx).liminf_right_slope_le hr) h0.le
    (fun x hx => by simpa using hbound x hx) t ht
  rw [gronwallBound_ε0_δ0] at hle
  exact le_antisymm hle (hnonneg t ht)

end ForMathlib
