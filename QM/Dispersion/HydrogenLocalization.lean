/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import QM.Schrodinger.Kato.JastrowCut

/-!
# Localization of hydrogen 1s orbitals

The physical radius is measured in Bohr radii. For a radial orbital
`ψ(r)/√π`, the angular integral supplies the factor four in the radial norm.

## Main results

* `hydrogen_cutoff_form` identifies the shifted Coulomb form of the localized
  1s orbital with a nonnegative derivative cost.
* `tendsto_scaled_hydrogen_cutoff_quotient` gives the normalized energy limit.
* `hydrogen_cutoff_estimates` bounds all polynomial moments of the cutoff
  derivative and the radial probability removed by localization.
-/

namespace QM.Dispersion

open MeasureTheory Set Real Filter QM.Schrodinger.Kato
open scoped Topology

/-- Smooth cutoff equal to one up to R/8 and zero from R/4 onwards. -/
noncomputable def hydrogenCutoff (R r : ℝ) : ℝ := cutoff (8 / R * r)

theorem contDiff_hydrogenCutoff (R : ℝ) : ContDiff ℝ 1 (hydrogenCutoff R) :=
  contDiff_cutoff.comp (contDiff_const.mul contDiff_id)

theorem hydrogenCutoff_one {R r : ℝ} (hR : 0 < R) (hr : r ≤ R / 8) : hydrogenCutoff R r = 1 := by
  apply cutoff_of_le_one
  field_simp
  linarith

theorem hydrogenCutoff_zero {R r : ℝ} (hR : 0 < R) (hr : R / 4 ≤ r) : hydrogenCutoff R r = 0 := by
  apply cutoff_of_two_le
  field_simp
  linarith

private theorem interior_deriv {R r : ℝ} (hR : 0 < R) (hr : r < R / 8) :
    deriv (hydrogenCutoff R) r = 0 := by
  have he : hydrogenCutoff R =ᶠ[𝓝 r] fun _ => 1 :=
    (eventually_lt_nhds hr).mono fun _ ht => hydrogenCutoff_one hR ht.le
  rw [he.deriv_eq, deriv_const]

private theorem exterior_deriv {R r : ℝ} (hR : 0 < R) (hr : R / 4 < r) :
    deriv (hydrogenCutoff R) r = 0 := by
  have he : hydrogenCutoff R =ᶠ[𝓝 r] fun _ => 0 :=
    (eventually_gt_nhds hr).mono fun _ ht => hydrogenCutoff_zero hR ht.le
  rw [he.deriv_eq, deriv_const]

/-- Uniform derivative estimate for the scaled radial cutoff. -/
theorem hydrogenCutoff_slope_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ R > 0, ∀ r,
    |deriv (hydrogenCutoff R) r| ≤ M / R := by
  have hc : ContDiff ℝ 1 cutoff := contDiff_cutoff
  obtain ⟨C, hC⟩ := exists_abs_le_of_continuous (f := deriv cutoff)
    (hc.continuous_deriv le_rfl) (a := 1) (b := 2) (c := 0) (by
      intro t ht
      rcases lt_or_ge t 1 with h | h
      · have he : cutoff =ᶠ[𝓝 t] fun _ => 1 :=
          (eventually_lt_nhds h).mono fun _ hy => cutoff_of_le_one hy.le
        simp [he.deriv_eq]
      · have hh : 2 < t := lt_of_not_ge fun hb => ht ⟨h, hb⟩
        have he : cutoff =ᶠ[𝓝 t] fun _ => 0 :=
          (eventually_gt_nhds hh).mono fun _ hy => cutoff_of_two_le hy.le
        simp [he.deriv_eq])
  refine ⟨8 * C, by linarith [abs_nonneg (deriv cutoff 0), hC 0], ?_⟩
  intro R hR r
  have hd := ((hc.differentiable (by simp) (8 / R * r)).hasDerivAt.comp r
    ((hasDerivAt_id r).const_mul (8 / R))).deriv
  change |deriv (cutoff ∘ fun r : ℝ => 8 / R * r) r| ≤ _
  rw [hd, mul_one, abs_mul, abs_of_pos (by positivity : 0 < 8 / R)]
  calc _ ≤ C * (8 / R) := mul_le_mul_of_nonneg_right (hC _) (by positivity)
       _ = _ := by ring

/-- Radial integrand of the physical hydrogen form shifted by +1/2, for the
spatial orbital `ψ(|x|)/√π` in atomic units. -/
noncomputable def shiftedHydrogenForm (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * r ^ 2 * deriv ψ r ^ 2 + (2 * r ^ 2 - 4 * r) * ψ r ^ 2

/-- Exact cutoff ground-state identity on the positive half-line. -/
theorem hydrogen_cutoff_form {R : ℝ} (hR : 0 < R) :
    (∫ r in Ioi 0, shiftedHydrogenForm (fun t => exp (-t) * hydrogenCutoff R t) r) =
    2 * ∫ r in Ioi 0, r ^ 2 * exp (-2 * r) * deriv (hydrogenCutoff R) r ^ 2 := by
  let c := hydrogenCutoff R
  let ψ := fun t => exp (-t) * c t
  let cost := fun r => r ^ 2 * exp (-2 * r) * deriv c r ^ 2
  let flux := fun r => -2 * r ^ 2 * exp (-2 * r) * c r ^ 2
  have hc := contDiff_hydrogenCutoff R
  have hψ : ContDiff ℝ 1 ψ := by dsimp [ψ, c]; fun_prop
  have dc (r : ℝ) : HasDerivAt c (deriv c r) r := (hc.differentiable (by simp) r).hasDerivAt
  have dψ (r : ℝ) : deriv ψ r = -exp (-r) * c r + exp (-r) * deriv c r := by
    have d := (((hasDerivAt_id r).neg.exp).fun_mul (dc r)).deriv
    change deriv ψ r = exp (-r) * (-1) * c r + exp (-r) * deriv c r at d
    rw [d]; ring
  have ed (r : ℝ) : exp (-2 * r) = exp (-r) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have df (r : ℝ) : HasDerivAt flux (shiftedHydrogenForm ψ r - 2 * cost r) r := by
    have d := (((((hasDerivAt_id r).pow 2).const_mul (-2)).mul
      (((hasDerivAt_id r).const_mul (-2)).exp)).mul ((dc r).pow 2))
    apply d.congr_deriv
    dsimp [shiftedHydrogenForm, cost, id]
    rw [dψ, ed r]
    dsimp [ψ]
    ring
  have hcost : Continuous cost := by
    dsimp [cost]; exact ((continuous_id.pow 2).mul (by fun_prop)).mul ((hc.continuous_deriv le_rfl).pow 2)
  have hform : Continuous (shiftedHydrogenForm ψ) := by
    unfold shiftedHydrogenForm; have := hψ.continuous_deriv le_rfl; have := hψ.continuous; fun_prop
  let b := R / 4
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have trim (f : ℝ → ℝ) (hf : ∀ r, b < r → f r = 0) :
      (∫ r in Ioi 0, f r) = ∫ r in 0..b, f r := by
    rw [intervalIntegral.integral_of_le hb]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (s := Ioc 0 b) (fun _ hx => hx.1)
    exact fun r hr => hf r (lt_of_not_ge fun h => hr.2 ⟨hr.1, h⟩)
  change (∫ r in Ioi 0, shiftedHydrogenForm ψ r) = 2 * ∫ r in Ioi 0, cost r
  rw [trim _ (fun r hr => by simp [shiftedHydrogenForm, dψ, ψ, c, hydrogenCutoff_zero hR hr.le,
    exterior_deriv hR hr]), trim _ (fun r hr => by simp [cost, c, exterior_deriv hR hr])]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => df r)
    ((hform.sub (continuous_const.mul hcost)).intervalIntegrable 0 b)
  rw [intervalIntegral.integral_sub (hform.intervalIntegrable 0 b)
    (show IntervalIntegrable (fun r => 2 * cost r) volume 0 b from
      (continuous_const.mul hcost).intervalIntegrable 0 b), intervalIntegral.integral_const_mul] at h
  simp [flux, c, b, hydrogenCutoff_zero hR le_rfl] at h
  linarith

private theorem gammaMoment (n : ℕ) :
    (∫ r in Ioi (0 : ℝ), r ^ n * exp (-r)) = n.factorial := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := 1)
    (by positivity) (by norm_num)
  simpa only [add_sub_cancel_right, rpow_natCast, one_mul, div_one, one_rpow,
    Gamma_nat_eq_factorial] using h

/-- An exponential tail estimate for functions that vanish below R/8.
The factorial is the full moment of the remaining exponential. -/
private theorem tailMoment {R K : ℝ} (hK : 0 ≤ K) (n : ℕ) {g : ℝ → ℝ}
    (hg : Continuous g) (gpos : ∀ r, 0 ≤ g r) (gub : ∀ r, g r ≤ K)
    (hin : ∀ r < R / 8, g r = 0) :
    (∫ r in Ioi 0, r ^ n * exp (-2 * r) * g r) ≤ (n.factorial : ℝ) * K * exp (-R / 8) := by
  let C := K * exp (-R / 8)
  have hc : 0 ≤ C := mul_nonneg hK (exp_pos _).le
  have hi : IntegrableOn (fun r : ℝ => r ^ n * exp (-r)) (Ioi 0) :=
    .of_integral_ne_zero ((gammaMoment n).trans_ne (by positivity))
  have hj := hi.const_mul C
  have hm (r : ℝ) (hr : 0 < r) : r ^ n * exp (-2 * r) * g r ≤ C * (r ^ n * exp (-r)) := by
    by_cases h : r < R / 8
    · rw [hin r h, mul_zero]; positivity
    have h' : exp (-r) ≤ exp (-R / 8) := exp_le_exp.mpr (by linarith)
    have hE : exp (-2 * r) = exp (-r) * exp (-r) := by rw [← exp_add]; congr 1; ring
    rw [hE]
    calc _ = (r ^ n * exp (-r)) * (g r * exp (-r)) := by ring
         _ ≤ (r ^ n * exp (-r)) * C := mul_le_mul_of_nonneg_left
              (mul_le_mul (gub r) h' (exp_pos _).le hK) (by positivity)
         _ = _ := mul_comm ..
  have hlow : IntegrableOn (fun r : ℝ => r ^ n * exp (-2 * r) * g r) (Ioi 0) := by
    apply hj.mono' (by exact (by fun_prop : Continuous _).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hr.out, gpos r])]
    exact hm r hr
  apply (setIntegral_mono_on hlow hj measurableSet_Ioi (fun r hr => hm r hr)).trans_eq
  rw [integral_const_mul, gammaMoment]; dsimp [C]; ring

/-- The probability loss and every polynomially weighted cost of a cutoff
derivative are exponentially small, uniformly in the separation R. -/
theorem hydrogen_cutoff_estimates : ∃ M : ℝ, 0 ≤ M ∧ ∀ R > 0, ∀ n : ℕ,
    (∫ r in Ioi 0, r ^ n * exp (-2 * r) * (1 - hydrogenCutoff R r ^ 2)) ≤
      n.factorial * exp (-R / 8) ∧
    (∫ r in Ioi 0, r ^ n * exp (-2 * r) * deriv (hydrogenCutoff R) r ^ 2) ≤
      n.factorial * (M / R) ^ 2 * exp (-R / 8) := by
  obtain ⟨M, hM, hbound⟩ := hydrogenCutoff_slope_bound
  refine ⟨M, hM,?_⟩
  intro R hR n
  have hc := contDiff_hydrogenCutoff R
  constructor
  · simpa only [mul_one] using tailMoment (R := R) (K := 1) (g := fun r => 1 - hydrogenCutoff R r ^ 2) zero_le_one n
      (continuous_const.sub (hc.continuous.pow 2))
      (fun r => by have h := cutoff_nonneg (8 / R * r); have h' := cutoff_le_one (8 / R * r)
                   change 0 ≤ 1 - cutoff (8 / R * r) ^ 2
                   nlinarith [mul_nonneg h (sub_nonneg.mpr h')])
      (fun r => by nlinarith [sq_nonneg (hydrogenCutoff R r)])
      (fun r hr => by simp [hydrogenCutoff_one hR hr.le])
  · apply tailMoment (sq_nonneg (M / R)) n ((hc.continuous_deriv le_rfl).pow 2) (fun _ => sq_nonneg _)
    · intro r
      exact sq_le_sq' (abs_le.mp (hbound R hR r)).1 (abs_le.mp (hbound R hR r)).2
    · intro r hr
      simp [interior_deriv hR hr]

/-- The exponentially small cutoff cost remains negligible after multiplication
by any fixed power of the internuclear separation. -/
theorem tendsto_pow_mul_hydrogen_cutoff_form (k : ℕ) :
    Tendsto (fun R : ℝ => R ^ k * ∫ r in Ioi 0,
      shiftedHydrogenForm (fun t => exp (-t) * hydrogenCutoff R t) r) atTop (𝓝 0) := by
  obtain ⟨M, hM, h⟩ := hydrogen_cutoff_estimates
  have decay := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℕ) (1 / 8) (by norm_num)).const_mul
    (4 * M ^ 2)
  simp only [rpow_natCast, mul_zero] at decay
  apply squeeze_zero' (g := fun R : ℝ => (4 * M ^ 2) * (R ^ k * exp (-(1 / 8) * R))) _ _ decay
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [hydrogen_cutoff_form hR]
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hr : 0 < R := by linarith
    have hd : M / R ≤ M := (div_le_iff₀ hr).mpr (by nlinarith [mul_nonneg hM (sub_nonneg.mpr hR)])
    have hs := pow_le_pow_left₀ (div_nonneg hM hr.le) hd 2
    have hu := (h R hr 2).2
    norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one, Nat.cast_mul, mul_one] at hu
    rw [hydrogen_cutoff_form hr]
    have hb := mul_le_mul_of_nonneg_right hs (exp_pos (-R / 8)).le
    have he : -(1 / 8 : ℝ) * R = -R / 8 := by ring
    rw [he]
    calc _ ≤ R ^ k * (2 * (2 * M ^ 2 * exp (-R / 8))) :=
           mul_le_mul_of_nonneg_left (by nlinarith only [hu, hb]) (by positivity)
         _ = _ := by ring

/-- On the London energy scale the shifted energy of the localized 1s orbital
tends to zero. -/
theorem tendsto_scaled_hydrogen_cutoff_form :
    Tendsto (fun R : ℝ => R ^ 6 * ∫ r in Ioi 0,
      shiftedHydrogenForm (fun t => exp (-t) * hydrogenCutoff R t) r) atTop (𝓝 0) :=
  tendsto_pow_mul_hydrogen_cutoff_form 6

/-- The spatial squared norm in radial coordinates for the localized 1s orbital. -/
noncomputable def hydrogenCutoffMass (R : ℝ) : ℝ :=
  4 * ∫ r in Ioi 0, r ^ 2 * exp (-2 * r) * hydrogenCutoff R r ^ 2

/-- Localization removes at most `8 exp(-R/8)` of the unit probability. -/
theorem hydrogen_cutoff_mass_loss {R : ℝ} (hR : 0 < R) :
    0 ≤ 1 - hydrogenCutoffMass R ∧ 1 - hydrogenCutoffMass R ≤ 8 * exp (-R / 8) := by
  let f := fun r : ℝ => r ^ 2 * exp (-2 * r)
  have hg := integral_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℕ) + 1) (r := 2)
    (by norm_num) (by norm_num)
  have hf : (∫ r in Ioi 0, f r) = 1 / 4 := by
    simp only [add_sub_cancel_right, rpow_natCast, Gamma_nat_eq_factorial] at hg
    convert hg using 1 <;> norm_num [f, neg_mul, rpow_natCast, Nat.factorial]
  have hi : IntegrableOn f (Ioi 0) := .of_integral_ne_zero (hf.trans_ne (by norm_num))
  have hs (r : ℝ) : hydrogenCutoff R r ^ 2 ≤ 1 := by
    have hu := cutoff_le_one (8 / R * r)
    have hl := cutoff_nonneg (8 / R * r)
    change cutoff (8 / R * r) ^ 2 ≤ 1
    nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]
  have hj : IntegrableOn (fun r => f r * hydrogenCutoff R r ^ 2) (Ioi 0) := by
    apply hi.mono' (by exact (by have := (contDiff_hydrogenCutoff R).continuous; dsimp [f]; fun_prop : Continuous _).aestronglyMeasurable)
    filter_upwards with r
    have hp : 0 ≤ f r := by dsimp [f]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (sq_nonneg _))]
    exact mul_le_of_le_one_right hp (hs r)
  have hdiff : 1 - hydrogenCutoffMass R =
      4 * ∫ r in Ioi 0, f r * (1 - hydrogenCutoff R r ^ 2) := by
    simp_rw [mul_sub, mul_one]
    rw [integral_sub hi hj, hf]
    unfold hydrogenCutoffMass
    dsimp [f]; ring
  obtain ⟨_, _, h⟩ := hydrogen_cutoff_estimates
  rw [hdiff]
  constructor
  · apply mul_nonneg (by norm_num)
    apply integral_nonneg
    intro r
    exact mul_nonneg (by dsimp [f]; positivity) (sub_nonneg.mpr (hs r))
  · have hh := (h R hR 2).1
    change (∫ r in Ioi 0, f r * (1 - hydrogenCutoff R r ^ 2)) ≤ _ at hh
    norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one, Nat.cast_mul, mul_one] at hh
    linarith

theorem tendsto_hydrogenCutoffMass : Tendsto hydrogenCutoffMass atTop (𝓝 1) := by
  have hex : Tendsto (fun R : ℝ => exp (-R / 8)) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (1 / 8) (by norm_num)
    simpa only [rpow_zero, one_mul, show ∀ x : ℝ, -(1 / 8 : ℝ) * x = -x / 8 from fun x => by ring] using h
  have hl : Tendsto (fun R => 1 - hydrogenCutoffMass R) atTop (𝓝 0) :=
    squeeze_zero' ((eventually_gt_atTop (0 : ℝ)).mono fun R hr => (hydrogen_cutoff_mass_loss hr).1)
      ((eventually_gt_atTop (0 : ℝ)).mono fun R hr => (hydrogen_cutoff_mass_loss hr).2)
      (by simpa using hex.const_mul 8)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hl

/-- The probability in the radial normalization formula is the full spatial
squared norm of the localized 1s orbital. -/
theorem spatial_hydrogen_cutoff_mass (R : ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin 3), (exp (-‖x‖) * hydrogenCutoff R ‖x‖) ^ 2 / π) =
      hydrogenCutoffMass R := by
  let f := fun r : ℝ => (exp (-r) * hydrogenCutoff R r) ^ 2 / π
  change (∫ x : EuclideanSpace ℝ (Fin 3), f ‖x‖) = _
  rw [integral_fun_norm_addHaar]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul, Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one,
    one_pow, one_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  rw [← mul_assoc, ← integral_const_mul, hydrogenCutoffMass, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  have he : exp (-2 * r) = exp (-r) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  dsimp [f]
  rw [he]; field_simp

private theorem sq_gradient_radial (ψ : ℝ → ℝ) (hd : Differentiable ℝ ψ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ‖gradient (fun y => ψ ‖y‖) x‖ ^ 2 = deriv ψ ‖x‖ ^ 2 := by
  have hg := ForMathlib.gradient_comp_norm_clm_sub
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) 0 (x := x) hx
    (g := ψ) (g' := deriv ψ ‖x‖) (by simpa using (hd ‖x‖).hasDerivAt)
  simp only [ContinuousLinearMap.id_apply, sub_zero, ContinuousLinearMap.adjoint_id] at hg
  rw [hg, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg x),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx), sq_abs]

/-- The kinetic and attractive Coulomb terms of the cutoff 1s orbital are
separately integrable, including at the nucleus. -/
theorem integrable_hydrogen_cutoff_terms {R : ℝ} (hR : 0 < R) :
    let ψ := fun t => exp (-t) * hydrogenCutoff R t
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) => ‖gradient (fun y => ψ ‖y‖) x‖ ^ 2) ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖⁻¹ * ψ ‖x‖ ^ 2) := by
  let ψ := fun t => exp (-t) * hydrogenCutoff R t
  have hc : ContDiff ℝ 1 ψ := by dsimp [ψ]; have := contDiff_hydrogenCutoff R; fun_prop
  have hψ {r : ℝ} (hr : R / 4 < r) : ψ r = 0 := by simp [ψ, hydrogenCutoff_zero hR hr.le]
  have hψ' {r : ℝ} (hr : R / 4 < r) : deriv ψ r = 0 := by
    have he : ψ =ᶠ[𝓝 r] fun _ => 0 := (eventually_gt_nhds hr).mono fun _ ht => hψ ht
    rw [he.deriv_eq, deriv_const]
  have finite (f : ℝ → ℝ) (hf : Continuous f) (hout : ∀ r > R / 4, f r = 0) :
      IntegrableOn f (Ioi 0) := by
    apply (hf.integrableOn_Icc (a := 0) (b := R / 4)).of_forall_sdiff_eq_zero measurableSet_Ioi
    intro r hr
    exact hout _ (lt_of_not_ge fun h => hr.2 ⟨hr.1.le, h⟩)
  constructor
  · have hi : Integrable (fun x : EuclideanSpace ℝ (Fin 3) => deriv ψ ‖x‖ ^ 2) := by
      apply (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))
        (f := fun r => deriv ψ r ^ 2)).2
      simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul]
      exact finite _ ((continuous_id.pow 2).mul ((hc.continuous_deriv le_rfl).pow 2))
        (fun r hr => by simp [hψ' hr])
    apply hi.congr
    filter_upwards [Measure.ae_ne (volume : Measure (EuclideanSpace ℝ (Fin 3))) 0] with x hx
    exact (sq_gradient_radial ψ (hc.differentiable (by simp)) hx).symm
  · apply (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (f := fun r => r⁻¹ * ψ r ^ 2)).2
    simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul]
    apply (finite (fun r => r * ψ r ^ 2) (continuous_id.mul (hc.continuous.pow 2))
      (fun r hr => by simp [hψ hr])).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    field_simp [hr.out.ne']

/-- Polar reduction of the three-dimensional shifted hydrogen form for a radial
orbital with density `ψ(r)^2 / π`. The point nucleus is a null set. -/
theorem spatial_hydrogen_form (ψ : ℝ → ℝ) (hd : Differentiable ℝ ψ) :
    (∫ x : EuclideanSpace ℝ (Fin 3), (‖gradient (fun y => ψ ‖y‖) x‖ ^ 2 / 2 +
      (1 / 2 - ‖x‖⁻¹) * ψ ‖x‖ ^ 2) / π) =
      ∫ r in Ioi 0, shiftedHydrogenForm ψ r := by
  let f := fun r : ℝ => (deriv ψ r ^ 2 / 2 + (1 / 2-r⁻¹) * ψ r ^ 2) / π
  have he : (∫ x : EuclideanSpace ℝ (Fin 3), (‖gradient (fun y => ψ ‖y‖) x‖ ^ 2 / 2 +
      (1 / 2 - ‖x‖⁻¹) * ψ ‖x‖ ^ 2) / π) = ∫ x : EuclideanSpace ℝ (Fin 3), f ‖x‖ := by
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure (EuclideanSpace ℝ (Fin 3))) 0] with x hx
    exact congrArg (fun k => (k / 2 + (1 / 2 - ‖x‖⁻¹) * ψ ‖x‖ ^ 2) / π)
      (sq_gradient_radial ψ hd hx)
  rw [he, integral_fun_norm_addHaar]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul, Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one,
    one_pow, one_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  rw [← mul_assoc, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp [f, shiftedHydrogenForm]
  field_simp [Real.pi_ne_zero, hr.out.ne']
  ring

/-- The diagonal localization cost in the full spatial form vanishes on the
London scale. -/
theorem tendsto_scaled_spatial_hydrogen_form :
    Tendsto (fun R : ℝ => R ^ 6 * ∫ x : EuclideanSpace ℝ (Fin 3),
      (‖gradient (fun y => exp (-‖y‖) * hydrogenCutoff R ‖y‖) x‖ ^ 2 / 2 +
      (1 / 2 - ‖x‖⁻¹) * (exp (-‖x‖) * hydrogenCutoff R ‖x‖) ^ 2) / π) atTop (𝓝 0) := by
  apply tendsto_scaled_hydrogen_cutoff_form.congr
  intro R
  rw [← spatial_hydrogen_form _ (by have := (contDiff_hydrogenCutoff R).differentiable (by simp); fun_prop)]

/-- The shifted Rayleigh quotient of the localized 1s orbital, including
normalization, is negligible at the order of the London interaction. -/
theorem tendsto_scaled_hydrogen_cutoff_quotient :
    Tendsto (fun R : ℝ => R ^ 6 * (∫ r in Ioi 0,
      shiftedHydrogenForm (fun t => exp (-t) * hydrogenCutoff R t) r) / hydrogenCutoffMass R)
      atTop (𝓝 0) := by
  simpa only [Pi.div_def, zero_div] using tendsto_scaled_hydrogen_cutoff_form.div tendsto_hydrogenCutoffMass one_ne_zero

end QM.Dispersion
