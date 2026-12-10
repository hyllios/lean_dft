/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.SpecialFunctions.LogOneAddSqDivSq
import QM.Dispersion.MetallicSheet

/-!
# Imaginary-frequency response of two hydrodynamic sheets

## Main results

* `hydrodynamicLogResponse_integral` evaluates the absolutely convergent frequency
  integral at fixed positive momentum in terms of the coupled and isolated modes.
* `sheetResponseEnergy_eq` identifies the response energy with the zero-point shift.
* `tendsto_sheetResponseEnergy` gives the metallic-sheet coefficient at large separation.
-/

open Real Set Filter MeasureTheory Topology

namespace QM.Dispersion

/-- Interaction log determinant on the imaginary-frequency axis. The reflected
amplitude includes one propagation factor across the gap. -/
noncomputable def hydrodynamicLogResponse (A v D q ξ : ℝ) : ℝ :=
  log (1 - (exp (-(D * q)) * (A ^ 2 * q / (ξ ^ 2 + A ^ 2 * q + v ^ 2 * q ^ 2))) ^ 2)

/-- Interaction energy per area from the radial momentum and imaginary-frequency integrals. -/
noncomputable def sheetResponseEnergy (hbar A v D : ℝ) : ℝ :=
  hbar / (4 * π ^ 2) * ∫ q in Ioi 0, q * ∫ ξ in Ioi 0, hydrodynamicLogResponse A v D q ξ

private lemma logResponse_split {D q ξ : ℝ} (hD : 0 < D) (hq : 0 < q) (hξ : 0 < ξ)
    (A v : ℝ) :
    hydrodynamicLogResponse A v D q ξ =
      log (1 + (hydrodynamicFrequency A v q (exp (-(D * q)))) ^ 2 / ξ ^ 2) +
      log (1 + (hydrodynamicFrequency A v q (-exp (-(D * q)))) ^ 2 / ξ ^ 2) -
      2 * log (1 + (hydrodynamicFrequency A v q 0) ^ 2 / ξ ^ 2) := by
  let L (w : ℝ) := 1 + w ^ 2 / ξ ^ 2
  have hL (w : ℝ) : 0 < L w := by dsimp [L]; positivity
  let ω := hydrodynamicFrequency A v q
  let t := exp (-(D * q))
  have ht : t ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have ht' : 0 < t := exp_pos _
  change _ = log (L (ω t)) + log (L (ω (-t))) - 2 * log (L (ω 0))
  rw [← log_mul (hL _).ne' (hL _).ne', ← Nat.cast_ofNat (R := ℝ) (n := 2),
    ← log_pow, ← log_div (mul_pos (hL _) (hL _)).ne' (pow_pos (hL _) _).ne']
  apply congrArg log
  change 1 - (t * (A ^ 2 * q / (ξ ^ 2 + A ^ 2 * q + v ^ 2 * q ^ 2))) ^ 2 = _
  have hs (x : ℝ) (hx : 0 ≤ 1 + x) : ω x ^ 2 = A ^ 2 * q * (1 + x) + v ^ 2 * q ^ 2 :=
    sq_sqrt (by positivity)
  dsimp only [L]
  rw [hs t (by linarith), hs (-t) (by linarith), hs 0 (by norm_num)]
  simp only [add_zero, mul_one]
  simp_rw [one_add_div (pow_ne_zero 2 hξ.ne')]
  rw [div_mul_div_comm, div_pow, ← sq (ξ ^ 2),
    div_div_div_cancel_right₀ (by positivity)]
  field_simp
  ring

/-- Absolute convergence and value of the imaginary-frequency integral at fixed momentum. -/
theorem hydrodynamicLogResponse_integral (A v : ℝ) {D q : ℝ} (hD : 0 < D) (hq : 0 < q) :
    IntegrableOn (hydrodynamicLogResponse A v D q) (Ioi 0) ∧
    ∫ ξ in Ioi 0, hydrodynamicLogResponse A v D q ξ =
      π * (hydrodynamicFrequency A v q (exp (-(D * q))) +
        hydrodynamicFrequency A v q (-exp (-(D * q))) - 2 * hydrodynamicFrequency A v q 0) := by
  let ω := hydrodynamicFrequency A v q
  let t := exp (-(D * q))
  let f (x ξ : ℝ) := log (1 + (ω x) ^ 2 / ξ ^ 2)
  have hi (x : ℝ) : IntegrableOn (f x) (Ioi 0) := integrableOn_log_one_add_sq_div_sq _
  have he (x : ℝ) : ∫ ξ in Ioi 0, f x ξ = π * ω x :=
    (integral_log_one_add_sq_div_sq _).trans (by
      rw [abs_of_nonneg (show 0 ≤ ω x from sqrt_nonneg _)])
  have hs : EqOn (hydrodynamicLogResponse A v D q)
      (fun ξ => f t ξ + f (-t) ξ - 2 * f 0 ξ) (Ioi 0) :=
    fun _ hξ => logResponse_split hD hq hξ A v
  constructor
  · exact (((hi t).add (hi (-t))).sub ((hi 0).const_mul 2)).congr_fun hs.symm measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi hs,
      integral_sub (f := fun ξ => f t ξ + f (-t) ξ) ((hi t).add (hi (-t))) ((hi 0).const_mul 2),
      integral_add (hi t) (hi (-t)), integral_const_mul, he, he, he]
    change _ = π * (ω t + ω (-t) - 2 * ω 0)
    ring

theorem sheetResponseEnergy_eq (hbar A v : ℝ) {D : ℝ} (hD : 0 < D) :
    sheetResponseEnergy hbar A v D = hydrodynamicEnergyPerArea hbar A v D := by
  unfold sheetResponseEnergy hydrodynamicEnergyPerArea
  rw [setIntegral_congr_fun (g := fun q => π * (q * (hydrodynamicFrequency A v q (exp (-(D * q))) +
    hydrodynamicFrequency A v q (-exp (-(D * q))) - 2 * hydrodynamicFrequency A v q 0)))
    measurableSet_Ioi ?_, integral_const_mul]
  · field_simp
    simp only [mul_comm D]
  · intro q hq
    dsimp only
    rw [(hydrodynamicLogResponse_integral A v hD hq).2]
    ring

theorem tendsto_sheetResponseEnergy (hbar v : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun D => D ^ (5 / 2 : ℝ) * sheetResponseEnergy hbar A v D)
      atTop (𝓝 (-(hbar * A * plasmonCoefficient) / (4 * π))) := by
  apply (tendsto_hydrodynamicEnergyPerArea hbar v hA).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
  rw [sheetResponseEnergy_eq hbar A v hD]

end QM.Dispersion
