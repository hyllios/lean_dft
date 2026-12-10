/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Resolvent integral of the semicircle weight

## Main results

For `s = (r + 1/r)/2` with `0 < ‖r‖ < 1`, the integral of
`√(1-x²)/(s-x)` from −1 to 1 is `π r`.
-/

open Complex MeasureTheory Set
open scoped Real

namespace SemicircleResolvent

private noncomputable def kernel (r z : ℂ) : ℂ := r * (1 - z ^ 2) / (1 - r * z)

private lemma denom_ne {r z : ℂ} (hr : ‖r‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - r * z ≠ 0 := by
  intro he
  have hn := congrArg norm (sub_eq_zero.mp he)
  rw [norm_one, norm_mul] at hn
  nlinarith [mul_nonneg (norm_nonneg r) (sub_nonneg.mpr hz)]

private lemma kernel_mean {r : ℂ} (hr : ‖r‖ < 1) :
    (∫ θ in 0..2 * π, kernel r (circleMap 0 1 θ)) = 2 * (π : ℂ) * r := by
  have hd : DifferentiableOn ℂ (kernel r) (Metric.closedBall 0 1) := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    unfold kernel
    fun_prop (disch := exact denom_ne hr hz')
  have h : Real.circleAverage (kernel r) 0 1 = kernel r 0 :=
    DiffContOnCl.circleAverage (by
      rw [abs_one]
      exact hd.diffContOnCl_ball Subset.rfl)
  rw [Real.circleAverage_def, Complex.real_smul] at h
  simp [kernel] at h
  field_simp [Real.pi_ne_zero] at h
  unfold kernel
  linear_combination h

private lemma kernel_pair {r s : ℂ} (hr : ‖r‖ < 1) (hr0 : r ≠ 0)
    (hs : s = (r + r⁻¹) / 2) (θ : ℝ) :
    kernel r (circleMap 0 1 θ) + kernel r (circleMap 0 1 (-θ)) =
      2 * (1 - (Real.cos θ : ℂ) ^ 2) / (s - Real.cos θ) := by
  let z := circleMap 0 1 θ
  have hz : ‖z‖ = 1 := by simp [z]
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hi : circleMap 0 1 (-θ) = z⁻¹ := by simp [z, circleMap_zero_inv]
  have hc : (Real.cos θ : ℂ) = (z + z⁻¹) / 2 := by
    simp [z, circleMap_zero, Complex.ofReal_cos, Complex.cos, Complex.exp_neg]
  have h₁ := denom_ne hr hz.le
  have h₂ := denom_ne hr (z := z⁻¹) (by simp [hz])
  have hd : s - Real.cos θ ≠ 0 := by
    rw [hs, hc]
    intro he
    have hp : (1 - r * z) * (1 - r * z⁻¹) = 0 := by
      field_simp [hr0, hz0] at he ⊢
      linear_combination he
    exact (mul_ne_zero h₁ h₂) hp
  rw [hi]
  change kernel r z + kernel r z⁻¹ = _
  apply (eq_div_iff hd).2
  rw [hs, hc]
  unfold kernel
  have hzr : z - r ≠ 0 := sub_ne_zero.mpr fun e => by rw [← e, hz] at hr; exact lt_irrefl _ hr
  field_simp [h₁, h₂, hr0, hz0, hzr]
  ring

private lemma angle_integral {r s : ℂ} (hr : ‖r‖ < 1) (hr0 : r ≠ 0)
    (hs : s = (r + r⁻¹) / 2) :
    (∫ θ in 0..π, (1 - (Real.cos θ : ℂ) ^ 2) / (s - Real.cos θ)) = π * r := by
  let f := fun θ => kernel r (circleMap 0 1 θ)
  have hf : Continuous f := by
    unfold f kernel
    apply Continuous.div₀ (by fun_prop) (by fun_prop)
    exact fun θ => denom_ne hr (by simp)
  have href : (∫ θ in 0..π, f (-θ)) = ∫ θ in π..2 * π, f θ := by
    have hp (θ : ℝ) : f (-θ) = f (2 * π - θ) := by
      dsimp [f]
      rw [show 2 * π - θ = -θ + 2 * π by ring, periodic_circleMap]
    simp_rw [hp]
    rw [intervalIntegral.integral_comp_sub_left]
    ring_nf
  have hpair := intervalIntegral.integral_congr
    (μ := volume) (a := 0) (b := π) (fun θ _ => kernel_pair hr hr0 hs θ)
  change (∫ θ in 0..π, f θ + f (-θ)) = _ at hpair
  rw [intervalIntegral.integral_add (g := fun θ => f (-θ)) (hf.intervalIntegrable ..)
    ((hf.comp continuous_neg).intervalIntegrable ..), href,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable ..)
      (hf.intervalIntegrable ..), show (∫ θ in 0..2 * π, f θ) = _ from kernel_mean hr] at hpair
  simp_rw [mul_div_assoc] at hpair
  rw [intervalIntegral.integral_const_mul] at hpair
  linear_combination -hpair / 2

/-- Semicircle resolvent in the disk coordinate `r`. -/
theorem integral {r s : ℂ} (hr : ‖r‖ < 1) (hr0 : r ≠ 0) (hs : s = (r + r⁻¹) / 2)
    (hsim : s.im ≠ 0) :
    (∫ x in (-1 : ℝ)..1, (√(1 - x ^ 2) : ℂ) / (s - x)) = π * r := by
  let g := fun x : ℝ => (√(1 - x ^ 2) : ℂ) / (s - x)
  have hn (x : ℝ) : s - x ≠ 0 := fun h => hsim (by rw [sub_eq_zero.mp h]; simp)
  have hg : Continuous g := by unfold g; fun_prop (disch := exact hn _)
  have h := intervalIntegral.integral_deriv_smul_comp
    (a := 0) (b := π) (g := g) (fun θ _ => Real.hasDerivAt_cos θ)
    (by fun_prop) hg
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (a := -1) (b := 1)] at h
  simp only [Function.comp_apply] at h
  have he : ∀ θ ∈ uIcc 0 π, (-Real.sin θ) • g (Real.cos θ) =
      -((1 - (Real.cos θ : ℂ) ^ 2) / (s - Real.cos θ)) := by
    intro θ hθ
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    have hsθ := Real.sin_nonneg_of_mem_Icc hθ
    have htr := Real.sin_sq_add_cos_sq θ
    unfold g
    rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith, Real.sqrt_sq hsθ,
      Complex.real_smul]
    rw [Complex.ofReal_neg]
    have hh : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by exact_mod_cast htr
    linear_combination -hh / (s - Real.cos θ)
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_neg,
    angle_integral hr hr0 hs] at h
  exact neg_injective h.symm

private lemma exists_disk_coordinate {s : ℂ} (hs : s.im ≠ 0) :
    ∃ r : ℂ, ‖r‖ < 1 ∧ r ≠ 0 ∧ s = (r + r⁻¹) / 2 := by
  obtain ⟨a, ha⟩ := Complex.cos_surjective s
  let z := Complex.exp (a * I)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have he : s = (z + z⁻¹) / 2 := by simpa [z, Complex.cos, Complex.exp_neg] using ha.symm
  have hn : ‖z‖ ≠ 1 := by
    intro h
    apply hs
    rw [he]
    simp [Complex.inv_im, Complex.normSq_eq_norm_sq, h]
  rcases lt_or_gt_of_ne hn with hl | hl
  · exact ⟨z, hl, hz, he⟩
  · exact ⟨z⁻¹, by simpa [norm_inv] using inv_lt_one_of_one_lt₀ hl, inv_ne_zero hz,
      by simpa [add_comm] using he⟩

private lemma coordinate_re {s r : ℂ} (hr : ‖r‖ < 1) (hr0 : r ≠ 0)
    (hs : s = (r + r⁻¹) / 2) :
    r.re = s.re * (1 - √(1 - 1 / ((‖s + 1‖ + ‖s - 1‖) / 2) ^ 2)) := by
  let ρ := ‖r‖
  have hρ : 0 < ρ := norm_pos_iff.mpr hr0
  have hp : s + 1 = (r + 1) ^ 2 / (2 * r) := by rw [hs]; field_simp; ring
  have hm : s - 1 = (r - 1) ^ 2 / (2 * r) := by rw [hs]; field_simp; ring
  have hpar : ‖r + 1‖ ^ 2 + ‖r - 1‖ ^ 2 = 2 * (ρ ^ 2 + 1) := by
    simp [ρ, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
    ring
  have hmean : (‖s + 1‖ + ‖s - 1‖) / 2 = (ρ ^ 2 + 1) / (2 * ρ) := by
    rw [hp, hm]
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
    change (‖r + 1‖ ^ 2 / (2 * ρ) + ‖r - 1‖ ^ 2 / (2 * ρ)) / 2 = _
    field_simp
    linear_combination hpar
  have hpos : 0 < ρ ^ 2 + 1 := by positivity
  have hlt : 0 ≤ 1 - ρ ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < 1 + ρ by positivity)]
  have hre : s.re = (r.re + r.re / ρ ^ 2) / 2 := by
    rw [hs]
    simp [Complex.inv_re, ρ, Complex.normSq_eq_norm_sq, div_eq_mul_inv]
  rw [hmean, show 1 - 1 / ((ρ ^ 2 + 1) / (2 * ρ)) ^ 2 = ((1 - ρ ^ 2) / (ρ ^ 2 + 1)) ^ 2 by
    field_simp
    ring, Real.sqrt_sq (div_nonneg hlt hpos.le), hre]
  field_simp
  ring

/-- Real part of the unnormalized semicircle transform in focal coordinates. -/
theorem integral_re_focal {s : ℂ} (hs : s.im ≠ 0) :
    (∫ x in (-1 : ℝ)..1, ((√(1 - x ^ 2) : ℂ) / (s - x)).re) =
      π * s.re * (1 - √(1 - 1 / ((‖s + 1‖ + ‖s - 1‖) / 2) ^ 2)) := by
  obtain ⟨r, hr, hr0, he⟩ := exists_disk_coordinate hs
  have hn (x : ℝ) : s - x ≠ 0 := fun h => hs (by rw [sub_eq_zero.mp h]; simp)
  have hc : Continuous (fun x : ℝ => (√(1 - x ^ 2) : ℂ) / (s - x)) := by
    fun_prop (disch := exact hn _)
  rw [← RCLike.re_eq_complex_re, intervalIntegral.intervalIntegral_re (hc.intervalIntegrable ..),
    integral hr hr0 he hs, RCLike.re_eq_complex_re, Complex.re_ofReal_mul, coordinate_re hr hr0 he]
  ring

end SemicircleResolvent
