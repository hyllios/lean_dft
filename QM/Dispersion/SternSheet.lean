/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Dispersion.SheetResponse

/-!
# Metallic-sheet dispersion from the two-dimensional Stern response

In units `kF = vF = 1` and `qTF = 2`, the plasmon amplitude is one.
Use `w = ξ / √q` on the imaginary-frequency axis. The input is Stern's
closed-form zero-temperature free-electron response for a parabolic band.

## Main results

* `sternReflection_le` bounds the screened response by its plasmon limit.
* `tendsto_sternSheetEnergy` identifies the leading RPA energy coefficient.
-/

open Real Set Filter MeasureTheory Topology

namespace QM.Dispersion

/-- With `z=q/2` and `t=ξ/q`, let `H` be the half-sum of distances from
`z+it` to ±1. The quadratic for `H²` gives `qH² = q+w²+sternCorrection q w`. -/
noncomputable def sternCorrection (q w : ℝ) : ℝ :=
  let z := q / 2
  let b := q + w ^ 2 - q * z ^ 2
  (√(b ^ 2 + 4 * w ^ 2 * q * z ^ 2) - b) / 2

/-- Screened Stern reflection factor at frequency `ξ=√q w`. Rationalizing
the polarizability `P = 1 - √(1-H⁻²)` in `2P/(q+2P)` extends it to `q=0`. -/
noncomputable def sternReflection (q w : ℝ) : ℝ :=
  let y := w ^ 2 + sternCorrection q w
  2 / (2 + (q + y) + √(q + y) * √y)

private lemma correction_nonneg {q : ℝ} (hq : 0 ≤ q) (w : ℝ) : 0 ≤ sternCorrection q w := by
  unfold sternCorrection
  dsimp only
  apply div_nonneg _ (by norm_num)
  apply sub_nonneg.mpr
  apply le_sqrt_of_sq_le
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg w) hq) (sq_nonneg (q / 2))]

/-- Half-sum of distances to the two foci in Stern's ellipse coordinates,
multiplied by `√q` for the frequency convention `w = ξ/√q`. -/
noncomputable def sternFocalMean (q w : ℝ) : ℝ :=
  (√(q * (1 + q / 2) ^ 2 + w ^ 2) + √(q * (1 - q / 2) ^ 2 + w ^ 2)) / 2

private lemma focalMean_sq {q : ℝ} (hq : 0 ≤ q) (w : ℝ) :
    sternFocalMean q w ^ 2 = q + (w ^ 2 + sternCorrection q w) := by
  let z := q / 2
  let p := q * (1 + z) ^ 2 + w ^ 2
  let m := q * (1 - z) ^ 2 + w ^ 2
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hprod : (q + w ^ 2 - q * z ^ 2) ^ 2 + 4 * w ^ 2 * q * z ^ 2 = p * m := by
    dsimp [p, m]; ring
  change ((√p + √m) / 2) ^ 2 = q + (w ^ 2 + (√_ - (q + w ^ 2 - q * z ^ 2)) / 2)
  rw [hprod, sqrt_mul hp]
  have hsum : p + m = 2 * (q + w ^ 2 + q * z ^ 2) := by dsimp [p, m]; ring
  nlinarith [sq_sqrt hp, sq_sqrt hm]

/-- At positive momentum this is the usual RPA screening of the normalized
Stern polarizability `P = 1 - √(1 - q/M²)`, with scaled focal mean `M`. -/
theorem sternReflection_eq_screened {q : ℝ} (hq : 0 < q) (w : ℝ) :
    let P := 1 - √(1 - q / sternFocalMean q w ^ 2)
    sternReflection q w = 2 * P / (q + 2 * P) := by
  dsimp only
  rw [focalMean_sq hq.le]
  let y := w ^ 2 + sternCorrection q w
  have hy : 0 ≤ y := add_nonneg (sq_nonneg _) (correction_nonneg hq.le w)
  have hq' : 0 < q + y := by linarith
  change 2 / (2 + (q + y) + √(q + y) * √y) =
    2 * (1 - √(1 - q / (q + y))) / (q + 2 * (1 - √(1 - q / (q + y))))
  rw [show 1 - q / (q + y) = y / (q + y) by field_simp; ring, sqrt_div hy]
  have hlt : √y < √(q + y) := sqrt_lt_sqrt hy (by linarith)
  have hs : 0 < √(q + y) := sqrt_pos.2 hq'
  have hpos : 0 < 1 - √y / √(q + y) := sub_pos.mpr ((div_lt_one hs).2 hlt)
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  field_simp
  nlinarith [sq_sqrt hy, sq_sqrt hq'.le,
    congrArg (fun t : ℝ => t * √y) (sq_sqrt hq'.le),
    congrArg (fun t : ℝ => t * √(q + y)) (sq_sqrt hy)]

theorem sternReflection_le {q : ℝ} (hq : 0 ≤ q) (w : ℝ) :
    0 < sternReflection q w ∧ sternReflection q w ≤ 1 / (1 + w ^ 2) := by
  let y := w ^ 2 + sternCorrection q w
  have hy : w ^ 2 ≤ y := le_add_of_nonneg_right (correction_nonneg hq w)
  have hy' : 0 ≤ y := (sq_nonneg _).trans hy
  have hs : y ≤ √(q + y) * √y := by
    calc y = √y * √y := (mul_self_sqrt hy').symm
         _ ≤ _ := by gcongr; linarith
  change 0 < 2 / (2 + (q + y) + √(q + y) * √y) ∧ _
  refine ⟨by positivity, ?_⟩
  unfold sternReflection
  change 2 / (2 + (q + y) + √(q + y) * √y) ≤ _
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  linarith

private lemma reflection_zero (w : ℝ) : sternReflection 0 w = 1 / (1 + w ^ 2) := by
  simp [sternReflection, sternCorrection, abs_of_nonneg (sq_nonneg w), sqrt_sq_eq_abs,
    ← sq, sq_abs]
  ring_nf
  field_simp

/-- Positive magnitude of the interaction logarithm at scaled momentum `u=Dq`. -/
private noncomputable def sternLog (q u w : ℝ) : ℝ :=
  -log (1 - (exp (-u) * sternReflection q w) ^ 2)

private lemma logArg_pos {q u : ℝ} (hq : 0 ≤ q) (hu : 0 < u) (w : ℝ) :
    0 < 1 - (exp (-u) * sternReflection q w) ^ 2 := by
  obtain ⟨hr, hle⟩ := sternReflection_le hq w
  have h1 : sternReflection q w ≤ 1 :=
    hle.trans ((div_le_one (by positivity)).2 (by nlinarith [sq_nonneg w]))
  have hlt : exp (-u) * sternReflection q w < 1 :=
    lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left h1 (exp_pos (-u)).le)
      (exp_lt_one_iff.mpr (by linarith))
  nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < 1 + exp (-u) * sternReflection q w by positivity)]

private lemma log_bounds {q u : ℝ} (hq : 0 ≤ q) (hu : 0 < u) (w : ℝ) :
    0 ≤ sternLog q u w ∧ sternLog q u w ≤ sternLog 0 u w := by
  obtain ⟨hr, hr'⟩ := sternReflection_le hq w
  rw [← reflection_zero] at hr'
  have hcmp : (exp (-u) * sternReflection q w) ^ 2 ≤ (exp (-u) * sternReflection 0 w) ^ 2 := by
    gcongr
  unfold sternLog
  exact ⟨neg_nonneg.mpr (log_nonpos (logArg_pos hq hu w).le
    (by linarith [sq_nonneg (exp (-u) * sternReflection q w)])),
    neg_le_neg (log_le_log (logArg_pos le_rfl hu w) (by linarith))⟩

private lemma log_zero_eq (u w : ℝ) :
    sternLog 0 u w = -hydrodynamicLogResponse 1 0 u 1 w := by
  simp [sternLog, reflection_zero, hydrodynamicLogResponse, add_comm]

private lemma log_zero_integral {u : ℝ} (hu : 0 < u) :
    IntegrableOn (sternLog 0 u) (Ioi 0) ∧
    ∫ w in Ioi 0, sternLog 0 u w = π * plasmonDeficit (exp (-u)) := by
  obtain ⟨hi, he⟩ := hydrodynamicLogResponse_integral 1 0 hu (q := 1) one_pos
  simp_rw [show sternLog 0 u = fun w => -hydrodynamicLogResponse 1 0 u 1 w from
    funext (log_zero_eq u)]
  refine ⟨hi.neg, ?_⟩
  rw [integral_neg, he]
  simp [hydrodynamicFrequency, plasmonDeficit, sub_eq_add_neg]
  ring

private noncomputable def sternRadial (q u : ℝ) : ℝ :=
  u ^ (3 / 2 : ℝ) * ∫ w in Ioi 0, sternLog q u w

private lemma radial_bounds {q u : ℝ} (hq : 0 ≤ q) (hu : 0 < u) :
    ‖sternRadial q u‖ ≤ π * plasmonWeight u := by
  have hi := (log_zero_integral hu).1
  have hb : ∀ w, ‖sternLog q u w‖ ≤ sternLog 0 u w := by
    intro w
    rw [Real.norm_eq_abs, abs_of_nonneg (log_bounds hq hu w).1]
    exact (log_bounds hq hu w).2
  have h : ‖∫ w in Ioi 0, sternLog q u w‖ ≤ ∫ w in Ioi 0, sternLog 0 u w :=
    norm_integral_le_of_norm_le hi (Eventually.of_forall hb)
  unfold sternRadial plasmonWeight
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hu.le _)]
  rw [(log_zero_integral hu).2] at h
  calc _ ≤ _ := mul_le_mul_of_nonneg_left h (rpow_nonneg hu.le _)
       _ = _ := by ring

private lemma radial_limit {u : ℝ} (hu : 0 < u) :
    Tendsto (fun D => sternRadial (u / D) u) atTop (𝓝 (π * plasmonWeight u)) := by
  have h : Tendsto (fun D : ℝ => ∫ w in Ioi 0, sternLog (u / D) u w)
      atTop (𝓝 (∫ w in Ioi 0, sternLog 0 u w)) := by
    apply tendsto_integral_filter_of_dominated_convergence (sternLog 0 u)
    · apply Eventually.of_forall
      intro D
      apply Measurable.aestronglyMeasurable
      unfold sternLog sternReflection sternCorrection
      fun_prop
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
      apply Eventually.of_forall
      intro w
      obtain ⟨hn, hb⟩ := log_bounds (div_nonneg hu.le hD.le) hu w
      rwa [Real.norm_eq_abs, abs_of_nonneg hn]
    · exact (log_zero_integral hu).1
    · filter_upwards with w
      have hr : ContinuousAt (fun q => sternReflection q w) 0 := by
        have hc : sternCorrection 0 w = 0 := by
          simp [sternCorrection, sqrt_sq_eq_abs, abs_of_nonneg (sq_nonneg w)]
        unfold sternReflection
        dsimp only
        have hcorr : ContinuousAt (fun q => sternCorrection q w) 0 := by
          unfold sternCorrection
          fun_prop
        fun_prop (disch := simp only [hc, add_zero, zero_add]; positivity)
      have ht := hr.tendsto.comp (tendsto_id.const_div_atTop u)
      exact ((tendsto_const_nhds.sub ((ht.const_mul (exp (-u))).pow 2)).log
        (logArg_pos le_rfl hu w).ne').neg
  rw [(log_zero_integral hu).2] at h
  simpa [sternRadial, plasmonWeight, mul_left_comm] using h.const_mul (u ^ (3 / 2 : ℝ))

/-- RPA energy per area integrated over physical momentum and imaginary frequency.
The negative sign restores the sign of the interaction logarithm. -/
noncomputable def sternSheetEnergy (hbar D : ℝ) : ℝ :=
  -(hbar / (4 * π ^ 2)) * ∫ q in Ioi 0, q * ∫ ξ in Ioi 0, sternLog q (D * q) (ξ / √q)

private lemma scaled_energy (hbar : ℝ) {D : ℝ} (hD : 0 < D) :
    D ^ (5 / 2 : ℝ) * sternSheetEnergy hbar D =
      -(hbar / (4 * π ^ 2)) * ∫ u in Ioi 0, sternRadial (u / D) u := by
  unfold sternSheetEnergy
  rw [setIntegral_congr_fun (g := fun q =>
    (D ^ (3 / 2 : ℝ))⁻¹ * sternRadial (D * q / D) (D * q)) measurableSet_Ioi ?_,
    integral_const_mul, integral_comp_mul_left_Ioi (fun u => sternRadial (u / D) u) 0 hD,
    mul_zero, smul_eq_mul]
  · rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, rpow_add hD, rpow_one]
    field_simp [ne_of_gt (rpow_pos_of_pos hD (3 / 2 : ℝ))]
  · intro q hq
    have hq' : 0 < q := hq
    dsimp only
    have hf : (∫ ξ in Ioi 0, sternLog q (D * q) (ξ / √q)) =
        √q * ∫ w in Ioi 0, sternLog q (D * q) w := by
      simpa [div_eq_mul_inv, mul_comm, smul_eq_mul] using
        integral_comp_mul_left_Ioi (sternLog q (D * q)) 0 (inv_pos.mpr (sqrt_pos.2 hq'))
    rw [hf]
    unfold sternRadial
    rw [mul_div_cancel_left₀ q hD.ne', mul_rpow hD.le hq'.le,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hq', rpow_one, ← sqrt_eq_rpow]
    field_simp [ne_of_gt (rpow_pos_of_pos hD (1 + 1 / 2))]

theorem tendsto_sternSheetEnergy (hbar : ℝ) :
    Tendsto (fun D => D ^ (5 / 2 : ℝ) * sternSheetEnergy hbar D) atTop
      (𝓝 (-(hbar * plasmonCoefficient) / (4 * π))) := by
  have h : Tendsto (fun D : ℝ => ∫ u in Ioi 0, sternRadial (u / D) u) atTop
      (𝓝 (∫ u in Ioi 0, π * plasmonWeight u)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => π * plasmonWeight u)
    · apply Eventually.of_forall
      intro D
      unfold sternRadial
      apply AEStronglyMeasurable.mul (f := fun u : ℝ => u ^ (3 / 2 : ℝ))
      · exact (measurable_id.pow_const (3 / 2 : ℝ)).aestronglyMeasurable
      apply StronglyMeasurable.aestronglyMeasurable
      apply StronglyMeasurable.integral_prod_right
      apply Measurable.stronglyMeasurable
      unfold Function.uncurry sternLog sternReflection sternCorrection
      fun_prop
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      exact radial_bounds (div_nonneg (le_of_lt hu) hD.le) hu
    · exact plasmonWeight_integrable.const_mul π
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      exact radial_limit hu
  rw [integral_const_mul, ← plasmonCoefficient] at h
  convert (h.const_mul (-(hbar / (4 * π ^ 2)))).congr' _ using 1
  · field_simp
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
  exact (scaled_energy hbar hD).symm

end QM.Dispersion
