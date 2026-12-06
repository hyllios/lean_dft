/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Integrals on the unit 2-sphere in `ℝ³`

Surface area of the unit 2-sphere in `EuclideanSpace ℝ (Fin 3)` under `volume.toSphere` and
Gaussian-polar evaluation of the highest-weight sphere integral `∫_{S²} (x² + y²)^l dσ`.

The radial integral formula is shared by the localization and hydrogenic calculations
adapted from Mihály A. Csirik's [jellium_ueg](https://github.com/xyzw/jellium_ueg)
and [pf_ucp](https://github.com/xyzw/pf_ucp).

## Main results

* `ForMathlib.toSphere_univ_euclidean_fin_three`: `σ(S²) = 4π`.
* `ForMathlib.integral_Ioi_pow_mul_exp_neg_sq`: `∫_{0}^∞ r^k e^{-r²} dr = Γ((k + 1)/2) / 2`.
* `ForMathlib.integral_pow_xy_toSphere`:
  `∫_{S²} (ω₀² + ω₁²)^l dσ(ω) = 4π · 4^l (l!)² / (2l + 1)!`.
-/

namespace ForMathlib

open MeasureTheory Metric Set Real
open scoped Nat

/-- The unit 2-sphere in `EuclideanSpace ℝ (Fin 3)` has surface area `4π` under
`volume.toSphere`. -/
theorem toSphere_univ_euclidean_fin_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Set.univ =
      ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
    EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [← ENNReal.ofReal_natCast 3, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The polar integral of a radial weight on three-dimensional Euclidean space. -/
theorem integral_radial_fin_three (f : ℝ → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin 3), f ‖x‖) = 4 * π * ∫ r in Ioi (0 : ℝ), r ^ 2 * f r := by
  rw [integral_fun_norm_addHaar volume f]
  simp only [nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, ← Measure.toSphere_real_apply_univ, Measure.real,
    toSphere_univ_euclidean_fin_three, ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * π)]
  simp

/-- The radial Gaussian moment `∫_{0}^∞ r^k e^{-r²} dr = Γ((k + 1)/2) / 2`. -/
theorem integral_Ioi_pow_mul_exp_neg_sq (k : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-r ^ 2) =
      Real.Gamma (((k : ℝ) + 1) / 2) / 2 := by
  have hpos : (0 : ℝ) < ((k : ℝ) + 1) / 2 := by positivity
  have hgam : Real.Gamma (((k : ℝ) + 1) / 2) =
      ∫ x in Ioi (0 : ℝ), 2 * (x ^ k * Real.exp (-x ^ 2)) := by
    rw [Real.Gamma_eq_integral hpos, ← integral_comp_rpow_Ioi_of_pos zero_lt_two]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have h1 : x ^ (2 : ℝ) = x ^ (2 : ℕ) := rpow_natCast x 2
    have h2 : x ^ ((2 : ℝ) - 1) = x := by norm_num
    have h3 : (x ^ (2 : ℝ)) ^ (((k : ℝ) + 1) / 2 - 1) = x ^ ((k : ℝ) - 1) := by
      rw [← rpow_mul hx0.le]
      congr 1
      ring
    have h4 : x * x ^ ((k : ℝ) - 1) = x ^ k := by
      calc x * x ^ ((k : ℝ) - 1)
          = x ^ (1 : ℝ) * x ^ ((k : ℝ) - 1) := by rw [rpow_one]
        _ = x ^ ((1 : ℝ) + ((k : ℝ) - 1)) := (rpow_add hx0 _ _).symm
        _ = x ^ (k : ℝ) := by congr 1; ring
        _ = x ^ k := rpow_natCast x k
    rw [smul_eq_mul, h2, h3, h1]
    calc 2 * x * (Real.exp (-x ^ 2) * x ^ ((k : ℝ) - 1))
        = 2 * ((x * x ^ ((k : ℝ) - 1)) * Real.exp (-x ^ 2)) := by ring
      _ = 2 * (x ^ k * Real.exp (-x ^ 2)) := by rw [h4]
  rw [hgam, integral_const_mul]
  ring

/-- The radial Gaussian integrand `r^k e^{-r²}` is integrable on `(0, ∞)`. -/
lemma integrableOn_Ioi_pow_mul_exp_neg_sq (k : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-r ^ 2)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) one_pos (s := (k : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp [rpow_natCast]

/-- Positivity of the radial Gaussian moment `∫_{0}^∞ r^k e^{-r²} dr > 0`. -/
lemma integral_Ioi_pow_mul_exp_neg_sq_pos (k : ℕ) :
    0 < ∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-r ^ 2) := by
  rw [integral_Ioi_pow_mul_exp_neg_sq]
  exact div_pos (Real.Gamma_pos_of_pos (by positivity)) zero_lt_two

/-- The 2D Gaussian moment `∫_{ℝ²} (x₀² + x₁²)^l e^{-(x₀² + x₁²)} = π · l!`. -/
private lemma integral_fin_two_pow_norm_sq_exp (l : ℕ) :
    ∫ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ^ (2 * l) * Real.exp (-‖y‖ ^ 2) =
      Real.pi * (l ! : ℝ) := by
  have hpol := integral_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (fun r : ℝ => r ^ (2 * l) * Real.exp (-r ^ 2))
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, pow_one,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at hpol
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (ball 0 1) = Real.pi := by
    simp [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_ofReal Real.pi_nonneg]
  rw [hball] at hpol
  have hpow : (fun y : ℝ => y * (y ^ (2 * l) * Real.exp (-y ^ 2))) =
      fun y : ℝ => y ^ (2 * l + 1) * Real.exp (-y ^ 2) := by
    funext y; ring
  rw [hpol, hpow, integral_Ioi_pow_mul_exp_neg_sq]
  have harg : (((2 * l + 1 : ℕ) : ℝ) + 1) / 2 = (l : ℝ) + 1 := by push_cast; ring
  rw [harg, Real.Gamma_nat_eq_factorial]
  ring

/-- The 3D Cartesian Gaussian integral `∫_{ℝ³} (x₀² + x₁²)^l e^{-‖x‖²} dx = π √π · l!`. -/
private lemma integral_fin_three_xy_pow_exp (l : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        ((x 0) ^ 2 + (x 1) ^ 2) ^ l * Real.exp (-‖x‖ ^ 2) =
      Real.pi * √Real.pi * (l ! : ℝ) := by
  let e3 : EuclideanSpace ℝ (Fin 3) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ (Fin 2 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have mp3 : MeasurePreserving e3 volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have mp2 : MeasurePreserving e2 volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have mpSplit : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)
      volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hcomp : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e2.symm))
      volume (volume.prod volume) :=
    mpSplit.trans ((MeasurePreserving.id volume).prod mp2.symm)
  let Φ : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
    e3.trans ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e2.symm))
  have hmp : MeasurePreserving Φ volume (volume.prod volume) :=
    mp3.trans hcomp
  let f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p =>
    Real.exp (-p.1 ^ 2) * (‖p.2‖ ^ (2 * l) * Real.exp (-‖p.2‖ ^ 2))
  have hpull : ∀ x : EuclideanSpace ℝ (Fin 3),
      ((x 0) ^ 2 + (x 1) ^ 2) ^ l * Real.exp (-‖x‖ ^ 2) = f (Φ x) := by
    intro x
    have hnorm3 : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    have hfst : (Φ x).1 = x 2 := rfl
    have hsnd0 : (Φ x).2 0 = x 0 := rfl
    have hsnd1 : (Φ x).2 1 = x 1 := rfl
    have hnorm2 : ‖(Φ x).2‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [hsnd0, hsnd1, Real.norm_eq_abs, sq_abs]
    have hpow2 : ‖(Φ x).2‖ ^ (2 * l) = ((x 0) ^ 2 + (x 1) ^ 2) ^ l := by
      rw [pow_mul, hnorm2]
    dsimp only [f]
    rw [hfst, hnorm3, hpow2, hnorm2]
    rw [show -((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) = -(x 2) ^ 2 + -((x 0) ^ 2 + (x 1) ^ 2) by ring,
      Real.exp_add]
    ring
  simp_rw [hpull]
  rw [hmp.integral_comp' f]
  dsimp only [f]
  rw [MeasureTheory.integral_prod_mul
    (f := fun t : ℝ => Real.exp (-t ^ 2))
    (g := fun y : EuclideanSpace ℝ (Fin 2) => ‖y‖ ^ (2 * l) * Real.exp (-‖y‖ ^ 2))]
  have h1 : ∫ t : ℝ, Real.exp (-t ^ 2) = √Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  rw [h1, integral_fin_two_pow_norm_sq_exp l]
  ring

/-- Polar-coordinate factorisation of `∫_{ℝ³} (x₀² + x₁²)^l e^{-‖x‖²} dx`. -/
private lemma integral_fin_three_xy_pow_exp_polar (l : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        ((x 0) ^ 2 + (x 1) ^ 2) ^ l * Real.exp (-‖x‖ ^ 2) =
      (∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ((ω.1 0 : ℝ) ^ 2 + (ω.1 1 : ℝ) ^ 2) ^ l
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) *
      (∫ r in Ioi (0 : ℝ), r ^ (2 * l + 2) * Real.exp (-r ^ 2)) := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x => ((x 0) ^ 2 + (x 1) ^ 2) ^ l * Real.exp (-‖x‖ ^ 2)
  have hmp :=
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).measurePreserving_homeomorphUnitSphereProd
  have h1 : ∫ x : EuclideanSpace ℝ (Fin 3), g x =
      ∫ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioi (0 : ℝ), g (p.2.1 • p.1.1)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1))) := by
    rw [← hmp.integral_comp
      (Homeomorph.measurableEmbedding (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))))]
    simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
    let g' : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => g (‖x‖ • ‖x‖⁻¹ • x)
    change ∫ x : EuclideanSpace ℝ (Fin 3), g x =
      ∫ x : ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), g' x.1
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).comap Subtype.val)
    rw [integral_subtype_comap (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 3))).compl]
    rw [MeasureTheory.restrict_compl_singleton]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne (volume : Measure (EuclideanSpace ℝ (Fin 3))) 0] with x hx
    have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    simp only [g', smul_smul, mul_inv_cancel₀ hx0, one_smul]
  rw [h1]
  have hfactor : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioi (0 : ℝ),
      g (p.2.1 • p.1.1) =
        (((p.1.1 0 : ℝ) ^ 2 + (p.1.1 1 : ℝ) ^ 2) ^ l) *
        (p.2.1 ^ (2 * l) * Real.exp (-p.2.1 ^ 2)) := by
    rintro ⟨ω, r⟩
    have hnorm : ‖r.1 • ω.1‖ = r.1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos r.2, norm_eq_of_mem_sphere, mul_one]
    have h0 : (r.1 • ω.1) 0 = r.1 * ω.1 0 := rfl
    have h1' : (r.1 • ω.1) 1 = r.1 * ω.1 1 := rfl
    simp only [g, hnorm, h0, h1']
    have hsq : (r.1 * ω.1 0) ^ 2 + (r.1 * ω.1 1) ^ 2 =
        r.1 ^ 2 * ((ω.1 0) ^ 2 + (ω.1 1) ^ 2) := by ring
    rw [hsq, mul_pow, ← pow_mul]
    ring
  simp_rw [hfactor]
  rw [MeasureTheory.integral_prod_mul
    (f := fun ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      ((ω.1 0 : ℝ) ^ 2 + (ω.1 1 : ℝ) ^ 2) ^ l)
    (g := fun r : Ioi (0 : ℝ) => r.1 ^ (2 * l) * Real.exp (-r.1 ^ 2))]
  congr 1
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, Measure.volumeIoiPow]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcongr : ∫ r : Ioi (0 : ℝ),
      (ENNReal.ofReal (r.1 ^ 2)).toReal • (r.1 ^ (2 * l) * Real.exp (-r.1 ^ 2))
      ∂(Measure.comap Subtype.val volume) =
      ∫ r : Ioi (0 : ℝ), r.1 ^ (2 * l + 2) * Real.exp (-r.1 ^ 2)
      ∂(Measure.comap Subtype.val volume) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (sq_nonneg r.1), smul_eq_mul]
    ring
  rw [hcongr]
  exact integral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => r ^ (2 * l + 2) * Real.exp (-r ^ 2))

/-- **Highest-weight sphere integral**:
`∫_{S²} (x² + y²)^l dσ = 4π · 4^l (l!)² / (2l + 1)!`. -/
theorem integral_pow_xy_toSphere (l : ℕ) :
    ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ((ω.1 0 : ℝ) ^ 2 + (ω.1 1 : ℝ) ^ 2) ^ l
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      4 * Real.pi * (4 : ℝ) ^ l * (Nat.factorial l : ℝ) ^ 2 /
        (Nat.factorial (2 * l + 1) : ℝ) := by
  have hcart := integral_fin_three_xy_pow_exp l
  have hpol := integral_fin_three_xy_pow_exp_polar l
  have hrad : ∫ r in Ioi (0 : ℝ), r ^ (2 * l + 2) * Real.exp (-r ^ 2) =
      (Nat.factorial (2 * l + 1) : ℝ) * √Real.pi / (4 * (4 : ℝ) ^ l * (l ! : ℝ)) := by
    rw [integral_Ioi_pow_mul_exp_neg_sq]
    have harg : (((2 * l + 2 : ℕ) : ℝ) + 1) / 2 = (l : ℝ) + 1 + 1 / 2 := by push_cast; ring
    rw [harg, Real.Gamma_nat_add_one_add_half]
    have hfac : ((2 * l + 1)! : ℝ) = ((2 * l + 1)‼ : ℝ) * ((2 : ℝ) ^ l * (l ! : ℝ)) := by
      have h1 := Nat.factorial_eq_mul_doubleFactorial (2 * l)
      have h2 := Nat.doubleFactorial_two_mul l
      rw [h2] at h1
      exact_mod_cast h1
    rw [hfac]
    have h4 : (4 : ℝ) ^ l = (2 : ℝ) ^ l * (2 : ℝ) ^ l := by
      rw [← mul_pow]; norm_num
    have h2l : (2 : ℝ) ^ l ≠ 0 := by positivity
    have hlf : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    rw [h4, pow_succ]
    field_simp
    ring
  have hrad_pos : 0 < ∫ r in Ioi (0 : ℝ), r ^ (2 * l + 2) * Real.exp (-r ^ 2) :=
    integral_Ioi_pow_mul_exp_neg_sq_pos (2 * l + 2)
  have heq : (∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ((ω.1 0 : ℝ) ^ 2 + (ω.1 1 : ℝ) ^ 2) ^ l
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) *
      (∫ r in Ioi (0 : ℝ), r ^ (2 * l + 2) * Real.exp (-r ^ 2)) =
      Real.pi * √Real.pi * (l ! : ℝ) := by
    rw [← hpol, hcart]
  have hsqrt_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hfac_ne : ((2 * l + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hlf_ne : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have h4_ne : (4 : ℝ) ^ l ≠ 0 := by positivity
  rw [hrad] at heq
  apply mul_right_cancel₀ (show ((2 * l + 1)! : ℝ) * √Real.pi / (4 * (4 : ℝ) ^ l * (l ! : ℝ)) ≠ 0
    by positivity)
  rw [heq]
  field_simp

end ForMathlib
