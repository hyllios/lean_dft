/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
module

public import QM.ManyBody.ShellOverlap
public import PhyslibAlpha.Mathematics.Geometry.Sphere.Fourier
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Screened interaction of displaced momentum shells

## Main results

* `integral_yukawaWeight_sphere` evaluates the angular integral at nonzero displacement.
* `integral_yukawaWeight_shellConv` identifies the normalized convolution integral with the
  closed shell kernel for every displacement.
-/

@[expose] public section

open MeasureTheory Set Real Metric Filter
open scoped ENNReal Topology

namespace QM.ManyBody

/-- The static occupation quotient for the unit Fermi ball. Lean's real
division sets its value to zero on the perpendicular plane. -/
noncomputable def fermiOccupationQuotient (Q k : Space 3) : ℝ :=
  ((if ‖k - (1/2 : ℝ) • Q‖ < 1 then 1 else 0) -
    (if ‖k + (1/2 : ℝ) • Q‖ < 1 then 1 else 0)) / (2 * inner ℝ k Q)

/-- The difference of occupations has the sign of the energy difference. -/
theorem fermiOccupationQuotient_nonneg (Q k : Space 3) :
    0 ≤ fermiOccupationQuotient Q k := by
  have he : ‖k + (1/2 : ℝ) • Q‖^2 - ‖k - (1/2 : ℝ) • Q‖^2 = 2 * inner ℝ k Q := by
    rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right]
    ring
  unfold fermiOccupationQuotient
  split_ifs with h₁ h₂ h₂
  · simp
  · have hs : ‖k - (1/2 : ℝ) • Q‖^2 < ‖k + (1/2 : ℝ) • Q‖^2 :=
      sq_lt_sq' (by linarith [norm_nonneg (k - (1/2 : ℝ) • Q)]) (by linarith)
    exact div_nonneg (by norm_num) (by linarith)
  · have hs : ‖k + (1/2 : ℝ) • Q‖^2 < ‖k - (1/2 : ℝ) • Q‖^2 :=
      sq_lt_sq' (by linarith [norm_nonneg (k + (1/2 : ℝ) • Q)]) (by linarith)
    exact div_nonneg_of_nonpos (by norm_num) (by linarith)
  · simp

/-- On an axial slice, integrating over the signed difference of the two
transverse disks is equivalent to averaging over interpolated shell heights.
The indicator restricts the squared transverse radius to positive values. -/
theorem yukawa_axial_slice (g : ℝ → ℝ) {q z : ℝ} (hqz : q * z ≠ 0) :
    (∫ y in (1-(z+q/2)^2)..(1-(z-q/2)^2), (Ioi 0).indicator g y) / (2*q*z) =
      ∫ t in (0 : ℝ)..1, (Ioi 0).indicator g
        (1-t*(1-t)*q^2-(z-(t-1/2)*q)^2) := by
  let c := 2*q*z
  let b := 1-(z+q/2)^2
  have hc : c ≠ 0 := by dsimp [c]; rw [mul_assoc]; exact mul_ne_zero (by norm_num) hqz
  have ht (t : ℝ) : 1-t*(1-t)*q^2-(z-(t-1/2)*q)^2 = c*t+b := by dsimp [b,c]; ring
  simp_rw [ht]
  rw [intervalIntegral.integral_comp_mul_add _ hc, mul_zero, zero_add, mul_one,
    show c+b = 1-(z-q/2)^2 by dsimp [c,b]; ring, smul_eq_mul]
  dsimp [b,c]
  ring

/-- Momentum-space Yukawa factor with the coupling and Fourier constants removed. -/
noncomputable def yukawaWeight (a : ℝ) (k : Space 3) := (a^2 + ‖k‖^2)⁻¹

/-- Radial interaction between shells; each surface measure includes its
energy-shell Jacobian `1/(2R)` or `1/(2S)`. -/
noncomputable def yukawaShell (a R S h : ℝ) : ℝ :=
  if h = 0 then π^2 * log ((a^2 + (R+S)^2)/(a^2 + |R-S|^2))
  else π^2/(2*h) * ∫ r in Ioo |R-S| (R+S), log ((a^2+(r+h)^2)/(a^2+(r-h)^2))

theorem yukawaWeight_continuous {a : ℝ} (ha : 0 < a) : Continuous (yukawaWeight a) := by
  unfold yukawaWeight
  exact Continuous.inv₀ (f := fun k : Space 3 => a^2 + ‖k‖^2) (by fun_prop)
    (fun k => (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg ‖k‖)).ne')

theorem yukawaWeight_bounds {a : ℝ} (ha : 0 < a) (k : Space 3) :
    0 ≤ yukawaWeight a k ∧ yukawaWeight a k ≤ (a^2)⁻¹ :=
  ⟨by unfold yukawaWeight; positivity, inv_anti₀ (sq_pos_of_pos ha)
    (le_add_of_nonneg_right (sq_nonneg _))⟩

/-- Angular average of a displaced screened interaction on a positive-radius shell. -/
theorem integral_yukawaWeight_sphere {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {d : Space 3} (hd : d ≠ 0) :
    (∫ n : Sphere3.Sph, yukawaWeight a (r • n.val + d) ∂Sphere3.sphereMeasure) =
      π / (r * ‖d‖) * log ((a^2+(r+‖d‖)^2)/(a^2+(r-‖d‖)^2)) := by
  let h := ‖d‖
  have hh : 0 < h := norm_pos_iff.mpr hd
  let P (z : ℝ) := a^2 + r^2 + h^2 + 2*r*z
  let f (z : ℝ) := (max (a^2) (P z))⁻¹
  have hf : Continuous f := by
    unfold f P
    exact Continuous.inv₀ (f := fun z : ℝ => max (a^2) (a^2+r^2+h^2+2*r*z)) (by fun_prop)
      (fun z => ((sq_pos_of_pos ha).trans_le (le_max_left _ _)).ne')
  have hb (z : ℝ) (hz : -h ≤ z) : a^2 ≤ P z := by
    dsimp [P]; nlinarith [sq_nonneg (r-h), mul_nonneg hr.le (show 0 ≤ z+h by linarith)]
  have he (n : Sphere3.Sph) : yukawaWeight a (r • n.val + d) = f (inner ℝ d n.val) := by
    have hn : ‖n.val‖ = 1 := by simp
    have hi := abs_real_inner_le_norm d n.val
    rw [hn, mul_one] at hi
    dsimp only [yukawaWeight, f]
    rw [max_eq_right (hb _ (abs_le.mp hi).1), norm_add_sq_real, norm_smul, hn,
      Real.norm_eq_abs, abs_of_pos hr, mul_one, real_inner_smul_left, real_inner_comm n.val d]
    dsimp [P,h]; ring_nf
  simp_rw [he]
  rw [Sphere3.sphereIntegral_dir hf hd, smul_eq_mul]
  have hi : (∫ z in (-h)..h, f z) = (log (P h) - log (P (-h))) / (2*r) := by
    have deriv (z : ℝ) (hz : z ∈ Icc (-h) h) :
        HasDerivAt (fun y => log (P y)/(2*r)) (f z) z := by
      have hp : 0 < P z := (sq_pos_of_pos ha).trans_le (hb z hz.1)
      have hd' : HasDerivAt P (2*r) z := by
        simpa [P] using ((hasDerivAt_id z).const_mul (2*r)).const_add (a^2+r^2+h^2)
      convert (hd'.log hp.ne').div_const (2*r) using 1
      dsimp [f]; rw [max_eq_right (hb z hz.1)]; field_simp
    have hh' := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z => log (P z)/(2*r)) (f' := f) (a := -h) (b := h)
      (by rw [uIcc_of_le (by linarith)]; exact deriv) (hf.intervalIntegrable _ _)
    rw [hh']; ring
  change 2*π/h * (∫ z in (-h)..h, f z) = _
  rw [hi, show P h = a^2 + (r+h)^2 by dsimp [P]; ring,
    show P (-h) = a^2 + (r-h)^2 by dsimp [P]; ring,
    ← log_div (by positivity) (by positivity)]
  dsimp [h]; ring

/-- Integrating the relative-radius shell density against the displaced
Yukawa factor gives the logarithmic shell formula, including zero displacement. -/
theorem integral_radial_yukawaShell {a R S : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hS : 0 < S) (d : Space 3) :
    (∫ r in Ioo |R-S| (R+S), π/2 * r *
      ∫ n : Sphere3.Sph, yukawaWeight a (r • n.val + d) ∂Sphere3.sphereMeasure) =
      yukawaShell a R S ‖d‖ := by
  by_cases hd : d = 0
  · subst d
    simp only [norm_zero, yukawaShell, add_zero]
    have hle : |R-S| ≤ R+S := abs_le.mpr ⟨by linarith, by linarith⟩
    have H (r : ℝ) : (∫ n : Sphere3.Sph, yukawaWeight a (r • n.val)
        ∂Sphere3.sphereMeasure) = 4*π*(a^2+r^2)⁻¹ := by
      suffices 3 * (4 / 3 * π) = 4 * π by
        simp [yukawaWeight, norm_smul, smul_eq_mul, Real.norm_eq_abs, sq_abs, this]
      ring
    simp_rw [H]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
    let F (r : ℝ) := π^2 * log (a^2+r^2)
    have hder (r : ℝ) : HasDerivAt F (π/2*r*(4*π*(a^2+r^2)⁻¹)) r := by
      have hp : 0 < a^2+r^2 := by positivity
      have hs := (((hasDerivAt_pow 2 r).const_add (a^2)).log hp.ne').const_mul (π^2)
      convert hs using 1
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hder r)
      (by apply Continuous.intervalIntegrable; fun_prop (disch := intro x; positivity))]
    dsimp [F]
    rw [Real.log_div (by positivity) (by positivity)]
    ring
  · simp only [yukawaShell, norm_ne_zero_iff.mpr hd, ite_false]
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    have hr' := (abs_nonneg (R-S)).trans_lt hr.1
    dsimp only
    rw [integral_yukawaWeight_sphere ha hr' hd]
    field_simp

/-- The interaction integrated against the convolution of the two ordinary
area measures. Dividing by the two energy-shell Jacobian denominators gives
the radial formula. -/
theorem integral_yukawaWeight_shellConv {a R S : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hS : 0 < S) (d : Space 3) :
    (∫ x, yukawaWeight a (x+d) ∂(sphereAreaMeasure (Space 3) R ∗
      sphereAreaMeasure (Space 3) S)) / (4*R*S) = yukawaShell a R S ‖d‖ := by
  let w := shellOverlapWeight R S
  let f (x : Space 3) := yukawaWeight a (x+d)
  have hc : Continuous f := (yukawaWeight_continuous ha).comp (continuous_id.add continuous_const)
  have hw : Measurable (fun x : Space 3 => w ‖x‖) :=
    (measurable_shellOverlapWeight R S).comp measurable_norm
  have hw0 : ∀ r, 0 ≤ w r := shellOverlapWeight_nonneg hR hS
  have hi : Integrable (fun x : Space 3 => w ‖x‖) :=
    integrable_shellOverlapWeight (Space.finrank_eq_dim (d := 3))
  have hg : Integrable (fun x : Space 3 => w ‖x‖ • f x) := by
    apply (hi.mul_const ((a^2)⁻¹)).mono' (hw.aestronglyMeasurable.smul hc.aestronglyMeasurable)
    filter_upwards with x
    change ‖w ‖x‖ * f x‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 _),
      abs_of_nonneg (yukawaWeight_bounds ha (x+d)).1]
    exact mul_le_mul_of_nonneg_left (yukawaWeight_bounds ha (x+d)).2 (hw0 _)
  rw [sphereAreaMeasure_conv hR hS]
  change (∫ x, f x ∂volume.withDensity (fun x : Space 3 => ENNReal.ofReal (w ‖x‖))) / _ = _
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw0 _)]
  rw [integral_polar_three (Space.finrank_eq_dim (d := 3)) hg]
  let A (r : ℝ) := ∫ n : Sphere3.Sph, f (r • n.val) ∂Sphere3.sphereMeasure
  have he (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r^2 • (∫ n : Sphere3.Sph, w ‖r • n.val‖ • f (r • n.val) ∂Sphere3.sphereMeasure) =
      (Ioo |R-S| (R+S)).indicator (fun z => (4*R*S)*(π/2*z*A z)) r := by
    have hr' : 0 < r := hr
    simp only [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one, abs_of_pos hr',
      smul_eq_mul]
    by_cases hm : r ∈ Ioo |R-S| (R+S)
    · simp only [w, shellOverlapWeight, indicator_of_mem hm]
      rw [integral_const_mul]
      change r^2 * (2*π*R*S/r*A r) = _
      field_simp
      ring
    · simp [w, shellOverlapWeight, hm]
  rw [setIntegral_congr_fun measurableSet_Ioi he, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr (show Ioo |R-S| (R+S) ⊆ Ioi 0 from fun r hr =>
      (abs_nonneg _).trans_lt hr.1), integral_const_mul, mul_div_cancel_left₀ _ (by positivity)]
  exact integral_radial_yukawaShell ha hR hS d

end QM.ManyBody
