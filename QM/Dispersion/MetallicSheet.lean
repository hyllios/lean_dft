/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Coupled plasmons in two metallic sheets

For two identical sheets with isolated dispersion `A √q`, electrostatic coupling
splits the mode into the two frequencies `A √q √(1 ± exp(-Dq))`.

## Main results

* `plasmonCoefficient_pos`: the dimensionless radial integral is strictly positive.
* `plasmonEnergyPerArea_eq`: the zero-point energy shift scales exactly as
  the inverse five-halves power of separation in this model.
* `tendsto_hydrodynamicEnergyPerArea`: adding a pressure term `v²q²` to the squared
  frequencies preserves the large-separation coefficient.
-/

open Real Set MeasureTheory Filter Topology

namespace QM.Dispersion

/-- Decrease in the sum of the two dimensionless mode frequencies. -/
noncomputable def plasmonDeficit (x : ℝ) : ℝ := 2 - √(1 + x) - √(1 - x)

private lemma deficit_bounds {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    0 < plasmonDeficit x ∧ plasmonDeficit x ≤ x := by
  have ha := sq_sqrt (show 0 ≤ 1 + x by linarith)
  have hb := sq_sqrt (show 0 ≤ 1 - x by linarith)
  have hbig : 1 < √(1 + x) := by
    by_contra! h
    nlinarith [mul_nonneg (sqrt_nonneg (1 + x)) (sub_nonneg.mpr h)]
  have hsmall : √(1 - x) ≤ 1 := (Real.sqrt_le_one).2 (by linarith)
  unfold plasmonDeficit
  constructor
  · nlinarith [sq_pos_of_pos (sub_pos.mpr hbig), sq_nonneg (√(1 - x) - 1)]
  · nlinarith [mul_nonneg (sqrt_nonneg (1 - x)) (sub_nonneg.mpr hsmall)]

/-- Dimensionless radial integral after substituting `u = Dq`. -/
noncomputable def plasmonWeight (u : ℝ) : ℝ :=
  u ^ (3 / 2 : ℝ) * plasmonDeficit (exp (-u))

private lemma weight_bounds {u : ℝ} (hu : 0 < u) :
    0 < plasmonWeight u ∧ plasmonWeight u ≤ u ^ (3 / 2 : ℝ) * exp (-u) := by
  obtain ⟨hl, hh⟩ := deficit_bounds (exp_pos (-u)) (exp_le_one_iff.mpr (by linarith))
  exact ⟨mul_pos (rpow_pos_of_pos hu _) hl, mul_le_mul_of_nonneg_left hh (rpow_nonneg hu.le _)⟩

theorem plasmonWeight_integrable : IntegrableOn plasmonWeight (Ioi 0) := by
  have h : IntegrableOn (fun u : ℝ => u ^ (3 / 2 : ℝ) * exp (-u)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_rpow (s := 3 / 2) (p := 1) (by norm_num) one_pos
  apply h.mono'
  · unfold plasmonWeight plasmonDeficit
    fun_prop
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_pos (weight_bounds hu).1]
    exact (weight_bounds hu).2

/-- Positive coefficient in the radial normalization of the zero-point energy. -/
noncomputable def plasmonCoefficient : ℝ := ∫ u in Ioi 0, plasmonWeight u

theorem plasmonCoefficient_pos : 0 < plasmonCoefficient := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ plasmonWeight_integrable).2
  · have hs : Function.support plasmonWeight ∩ Ioi 0 = Ioi 0 :=
      inter_eq_right.mpr fun _ hu => (weight_bounds hu).1.ne'
    simp [hs, volume_Ioi]
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    exact (weight_bounds hu).1.le

/-- Zero-point energy per area relative to two isolated sheets. Angular integration
gives the radial measure `q dq / (2π)`, and each mode contributes `ℏω/2`. -/
noncomputable def plasmonEnergyPerArea (hbar A D : ℝ) : ℝ :=
  hbar / (4 * π) * ∫ q in Ioi 0, q * (A * √q * √(1 + exp (-(D * q))) +
    A * √q * √(1 - exp (-(D * q))) - 2 * (A * √q))

theorem plasmonEnergyPerArea_eq (hbar A : ℝ) {D : ℝ} (hD : 0 < D) :
    plasmonEnergyPerArea hbar A D =
      -(hbar * A * plasmonCoefficient) / (4 * π * D ^ (5 / 2 : ℝ)) := by
  unfold plasmonEnergyPerArea
  have hpow : D ^ (5 / 2 : ℝ) = D * D ^ (3 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, rpow_add hD, rpow_one]
  rw [setIntegral_congr_fun (g := fun q => (-A / D ^ (3 / 2 : ℝ)) * plasmonWeight (D * q))
    measurableSet_Ioi ?_, integral_const_mul, integral_comp_mul_left_Ioi _ _ hD,
    mul_zero, smul_eq_mul, ← plasmonCoefficient, hpow]
  · ring_nf
  · intro q hq
    have hq' : 0 < q := hq
    unfold plasmonWeight plasmonDeficit
    dsimp only
    rw [mul_rpow hD.le hq'.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      rpow_add hq', rpow_one, ← sqrt_eq_rpow]
    field_simp [ne_of_gt (rpow_pos_of_pos hD (1 + 1 / 2))]
    ring

/-- Coupled or isolated hydrodynamic frequency, with coupling factor `x` equal to
`±exp(-Dq)` or zero. -/
noncomputable def hydrodynamicFrequency (A v q x : ℝ) : ℝ :=
  √(A ^ 2 * q * (1 + x) + v ^ 2 * q ^ 2)

/-- Hydrodynamic zero-point energy shift per area relative to two isolated sheets. -/
noncomputable def hydrodynamicEnergyPerArea (hbar A v D : ℝ) : ℝ :=
  hbar / (4 * π) * ∫ q in Ioi 0, q * (hydrodynamicFrequency A v q (exp (-(D * q))) +
    hydrodynamicFrequency A v q (-exp (-(D * q))) - 2 * hydrodynamicFrequency A v q 0)

private noncomputable def pressureDeficit (s x : ℝ) : ℝ :=
  2 * √(1 + s) - √(1 + s + x) - √(1 + s - x)

private lemma pressureDeficit_bounds {s x : ℝ} (hs : 0 ≤ s) (hx : 0 < x) (hx' : x ≤ 1) :
    0 ≤ pressureDeficit s x ∧ pressureDeficit s x ≤ x := by
  let b := 1 + s
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hb' : 0 < b := by linarith
  have hsplit : pressureDeficit s x = √b * plasmonDeficit (x / b) := by
    change 2 * √b - √(b + x) - √(b - x) = _
    rw [show b + x = b * (1 + x / b) by field_simp,
        show b - x = b * (1 - x / b) by field_simp,
        sqrt_mul hb'.le, sqrt_mul hb'.le]
    unfold plasmonDeficit
    ring
  obtain ⟨hl, hh⟩ := deficit_bounds (div_pos hx hb') ((div_le_one hb').2 (hx'.trans hb))
  rw [hsplit]
  refine ⟨mul_nonneg (sqrt_nonneg _) hl.le, ?_⟩
  calc √b * plasmonDeficit (x / b) ≤ √b * (x / b) := by gcongr
       _ ≤ b * (x / b) := by gcongr; exact sqrt_le_self_iff.mpr (Or.inr hb)
       _ = x := by field_simp

private noncomputable def pressureWeight (k D u : ℝ) : ℝ :=
  u ^ (3 / 2 : ℝ) * pressureDeficit (k * u / D) (exp (-u))

private lemma pressureIntegral_tendsto {k : ℝ} (hk : 0 ≤ k) :
    Tendsto (fun D => ∫ u in Ioi 0, pressureWeight k D u) atTop (𝓝 plasmonCoefficient) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun u : ℝ => u ^ (3 / 2 : ℝ) * exp (-u))
  · apply Eventually.of_forall
    intro D
    unfold pressureWeight pressureDeficit
    fun_prop
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    obtain ⟨hl, hh⟩ := pressureDeficit_bounds (show 0 ≤ k * u / D by positivity)
      (exp_pos (-u)) (exp_le_one_iff.mpr (by linarith))
    unfold pressureWeight
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg hu'.le _) hl)]
    exact mul_le_mul_of_nonneg_left hh (rpow_nonneg hu'.le _)
  · change IntegrableOn _ (Ioi (0 : ℝ))
    simpa using integrableOn_rpow_mul_exp_neg_rpow (s := 3 / 2) (p := 1) (by norm_num) one_pos
  · filter_upwards with u
    have hc : Continuous (fun s => u ^ (3 / 2 : ℝ) * pressureDeficit s (exp (-u))) := by
      unfold pressureDeficit
      fun_prop
    simpa [pressureWeight, pressureDeficit, plasmonWeight, plasmonDeficit, Function.comp_def] using
      (hc.tendsto 0).comp (tendsto_id.const_div_atTop (k * u))

private lemma frequency_factor {A q : ℝ} (hA : 0 < A) (hq : 0 < q) (v x : ℝ) :
    hydrodynamicFrequency A v q x = A * √q * √(1 + (v ^ 2 / A ^ 2) * q + x) := by
  unfold hydrodynamicFrequency
  rw [show A ^ 2 * q * (1 + x) + v ^ 2 * q ^ 2 =
    (A ^ 2 * q) * (1 + (v ^ 2 / A ^ 2) * q + x) by field_simp; ring,
    sqrt_mul (by positivity : 0 ≤ A ^ 2 * q), sqrt_mul (sq_nonneg A), sqrt_sq hA.le]

/-- The pressure term in the squared frequencies preserves the leading metallic-sheet
coefficient in the large-separation limit. -/
theorem tendsto_hydrodynamicEnergyPerArea (hbar v : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun D => D ^ (5 / 2 : ℝ) * hydrodynamicEnergyPerArea hbar A v D)
      atTop (𝓝 (-(hbar * A * plasmonCoefficient) / (4 * π))) := by
  let k := v ^ 2 / A ^ 2
  have h := (pressureIntegral_tendsto (k := k) (by dsimp [k]; positivity)).const_mul
    (-(hbar * A) / (4 * π))
  convert h.congr' _ using 1
  · ring_nf
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
  symm
  unfold hydrodynamicEnergyPerArea
  rw [setIntegral_congr_fun (g := fun q => (-A / D ^ (3 / 2 : ℝ)) * pressureWeight k D (D * q))
    measurableSet_Ioi ?_, integral_const_mul, integral_comp_mul_left_Ioi _ _ hD,
    mul_zero, smul_eq_mul]
  · rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, rpow_add hD, rpow_one]
    field_simp [ne_of_gt (rpow_pos_of_pos hD (3 / 2 : ℝ))]
  · intro q hq
    have hq' : 0 < q := hq
    dsimp only
    simp only [frequency_factor hA hq', add_zero, pressureWeight, pressureDeficit]
    rw [show k * (D * q) / D = k * q by field_simp, mul_rpow hD.le hq'.le,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hq', rpow_one, ← sqrt_eq_rpow]
    dsimp [k]
    simp only [sub_eq_add_neg]
    field_simp [ne_of_gt (rpow_pos_of_pos hD (1 + 1 / 2))]
    ring

end QM.Dispersion
