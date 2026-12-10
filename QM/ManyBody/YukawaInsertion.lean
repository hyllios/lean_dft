/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
module

public import QM.ManyBody.YukawaFock
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Fixed-density screened self-energy insertion

## Main results

The derivative of the positive bubble at zero coupling is the signed insertion.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Metric Filter
open scoped ENNReal Topology

namespace QM.ManyBody

/-- Dispersion shifted by its Fock correction relative to the Fermi energy. -/
def yukawaDispersion (a l E : ℝ) := E + l*(yukawaFockEnergy a E-yukawaFockEnergy a 1)

/-- Fixed-density static occupation integrand at coupling `l`. -/
def yukawaBubbleIntegrand (a l : ℝ) (Q k : Space 3) : ℝ :=
  ((if ‖k-(1/2:ℝ) • Q‖ < 1 then 1 else 0) - (if ‖k+(1/2:ℝ) • Q‖ < 1 then 1 else 0)) /
    (yukawaDispersion a l (‖k+(1/2:ℝ) • Q‖^2) - yukawaDispersion a l (‖k-(1/2:ℝ) • Q‖^2))

private def avg (a x y : ℝ) :=
  ∫ u in (0:ℝ)..1, yukawaFockSlope a (max (x+(y-x)*u) 0)

private lemma avg_cont {a : ℝ} (ha : 0 < a) : Continuous (Function.uncurry (avg a)) := by
  have hc : Continuous (Function.uncurry fun (p : ℝ × ℝ) (u : ℝ) =>
      yukawaFockSlope a (max (p.1+(p.2-p.1)*u) 0)) := by
    exact (continuous_yukawaFockSlope ha).comp (by fun_prop)
  change Continuous (fun p : ℝ × ℝ => ∫ u in (0:ℝ)..1,
    yukawaFockSlope a (max (p.1+(p.2-p.1)*u) 0))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc _ _

private def bound (a : ℝ) := 4*π*(a^4)⁻¹

private lemma avg_bounds {a : ℝ} (ha : 0 < a) (x y : ℝ) : 0 ≤ avg a x y ∧ avg a x y ≤ bound a := by
  have hc : Continuous (fun u : ℝ => yukawaFockSlope a (max (x+(y-x)*u) 0)) :=
    (continuous_yukawaFockSlope ha).comp (by fun_prop)
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one fun u _ =>
      (yukawaFockSlope_bounds ha (le_max_right _ _)).1
  · calc
      _ ≤ ∫ _ in (0:ℝ)..1, bound a := intervalIntegral.integral_mono_on zero_le_one
        (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        (fun u _ => (yukawaFockSlope_bounds ha (le_max_right _ _)).2)
      _ = _ := by simp

private lemma fock_diff {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    yukawaFockEnergy a y - yukawaFockEnergy a x = (y-x)*avg a x y := by
  let A (E : ℝ) := yukawaFockSlope a (max E 0)
  rw [yukawaFockEnergy_eq_primitive ha hy, yukawaFockEnergy_eq_primitive ha hx,
    add_sub_add_left_eq_sub]
  rw [intervalIntegral.integral_interval_sub_left
    ((continuous_yukawaFockSlope ha).intervalIntegrable _ _)
    ((continuous_yukawaFockSlope ha).intervalIntegrable _ _)]
  have H := intervalIntegral.smul_integral_comp_mul_add A (a := 0) (b := 1) (y-x) x
  simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel, A, avg, add_comm x] using
    H.symm

private def D (a : ℝ) (Q k : Space 3) :=
  avg a (‖k-(1/2:ℝ) • Q‖^2) (‖k+(1/2:ℝ) • Q‖^2)

private lemma dcont {a : ℝ} (ha : 0 < a) (Q : Space 3) : Continuous (D a Q) := by
  let f (k : Space 3) := (‖k-(1/2:ℝ) • Q‖^2, ‖k+(1/2:ℝ) • Q‖^2)
  change Continuous ((Function.uncurry (avg a)) ∘ f)
  exact (avg_cont ha).comp (by unfold f; fun_prop)

private lemma bubble_eq {a : ℝ} (ha : 0 < a) (l : ℝ) (Q k : Space 3) :
    yukawaBubbleIntegrand a l Q k = fermiOccupationQuotient Q k / (1+l*D a Q k) := by
  let x := ‖k-(1/2:ℝ) • Q‖^2
  let y := ‖k+(1/2:ℝ) • Q‖^2
  have he : y-x = 2*inner ℝ k Q := by
    dsimp [x,y]; rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right]; ring
  have hd : yukawaDispersion a l y - yukawaDispersion a l x =
      (2*inner ℝ k Q)*(1+l*D a Q k) := by
    unfold yukawaDispersion
    rw [show y+l*(yukawaFockEnergy a y-yukawaFockEnergy a 1)-
      (x+l*(yukawaFockEnergy a x-yukawaFockEnergy a 1)) =
      (y-x)+l*(yukawaFockEnergy a y-yukawaFockEnergy a x) by ring,
      fock_diff ha (sq_nonneg _) (sq_nonneg _), he]
    change _ = _*(1+l*avg a x y)
    ring
  unfold yukawaBubbleIntegrand fermiOccupationQuotient
  rw [← div_mul_eq_div_div, ← hd]

private lemma neighborhood_bound {a : ℝ} (ha : 0 < a) (Q k : Space 3) {l : ℝ}
    (hl : |l| < (2 * (bound a + 1))⁻¹) : 1/2 < 1+l*D a Q k := by
  have h := avg_bounds ha (‖k-(1/2:ℝ) • Q‖^2) (‖k+(1/2:ℝ) • Q‖^2)
  change 0 ≤ D a Q k ∧ D a Q k ≤ bound a at h
  have hb : 0 ≤ bound a := h.1.trans h.2
  have hmul := (lt_div_iff₀ (by linarith : 0 < 2*(bound a+1))).mp
    (show |l| < 1/(2*(bound a+1)) by simpa [one_div] using hl)
  have := mul_le_mul_of_nonneg_left h.2 (abs_nonneg l)
  have := mul_le_mul_of_nonneg_right (neg_abs_le l) h.1
  nlinarith [abs_nonneg l]

private lemma integrand_meas {a : ℝ} (ha : 0 < a) (l : ℝ) (Q : Space 3) :
    Measurable (yukawaBubbleIntegrand a l Q) := by
  simp_rw [funext (bubble_eq ha l Q)]
  exact (measurable_fermiOccupationQuotient Q).div
    (measurable_const.add (measurable_const.mul (dcont ha Q).measurable))

/-- The perturbed positive bubble is absolutely integrable near zero coupling. -/
theorem eventually_integrable_yukawaBubble {a : ℝ} (ha : 0 < a) (Q : Space 3) :
    ∀ᶠ l in 𝓝 (0:ℝ), Integrable (yukawaBubbleIntegrand a l Q) := by
  have hb : 0 < (2*(bound a+1))⁻¹ := by unfold bound; positivity
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hb] with l hl
  have hl' : |l| < (2*(bound a+1))⁻¹ := by simpa [Real.norm_eq_abs] using hl
  apply ((integrable_fermiOccupationQuotient Q).mul_const 2).mono'
    (integrand_meas ha l Q).aestronglyMeasurable
  filter_upwards with k
  have h := neighborhood_bound ha Q k hl'
  have hp := fermiOccupationQuotient_nonneg Q k
  rw [bubble_eq ha, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hp (by linarith)),
    div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h.le hp]

private theorem bubble_deriv {a : ℝ} (ha : 0 < a) (Q : Space 3) :
    HasDerivAt (fun l => ∫ k, yukawaBubbleIntegrand a l Q k)
      (-(∫ k, fermiOccupationQuotient Q k * D a Q k)) 0 := by
  let H := fermiOccupationQuotient Q
  let d := D a Q
  let F' (l : ℝ) (k : Space 3) := -(H k*d k)/(1+l*d k)^2
  let b := (2*(bound a+1))⁻¹
  have hb : 0 < b := by unfold b bound; positivity
  have Hd (k : Space 3) : 0 ≤ d k ∧ d k ≤ bound a := avg_bounds ha _ _
  have H0 := integrable_fermiOccupationQuotient Q
  have Hm := measurable_fermiOccupationQuotient Q
  have dm := (dcont ha Q).measurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun l k => yukawaBubbleIntegrand a l Q k) (F' := F') (x₀ := (0:ℝ))
    (bound := fun k => H k*(4*bound a)) (Metric.ball_mem_nhds 0 hb)
    (Eventually.of_forall fun l => (integrand_meas ha l Q).aestronglyMeasurable)
    ((eventually_integrable_yukawaBubble ha Q).self_of_nhds)
    (by simpa [F',H,d,Pi.neg_def,Pi.mul_def] using (Hm.mul dm).neg.aestronglyMeasurable)
    (ae_of_all _ fun k l hl => by
      have hl' : |l| < b := by simpa [Real.norm_eq_abs] using hl
      have hh := neighborhood_bound ha Q k hl'
      change 1/2 < 1+l*d k at hh
      have hh2 : 1/4 ≤ (1+l*d k)^2 := by nlinarith [sq_nonneg (1+l*d k-1/2)]
      have hk : 0 ≤ H k := fermiOccupationQuotient_nonneg Q k
      have hd := Hd k
      simp only [F', Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (mul_nonneg hk hd.1),
        abs_of_nonneg (sq_nonneg (1+l*d k))]
      rw [div_le_iff₀ (by positivity : 0 < (1+l*d k)^2)]
      nlinarith [mul_le_mul_of_nonneg_left hd.2 hk,
        mul_le_mul_of_nonneg_left hh2 (mul_nonneg hk (show 0 ≤ 4*bound a by linarith [hd.1,hd.2]))])
    (H0.mul_const _) (ae_of_all _ fun k l hl => by
      have hl' : |l| < b := by simpa [Real.norm_eq_abs] using hl
      have hh := neighborhood_bound ha Q k hl'
      change 1/2 < 1+l*d k at hh
      have hp := (hasDerivAt_const l (H k)).div
        (((hasDerivAt_id l).mul_const (d k)).const_add 1) (by dsimp; linarith)
      simp_rw [fun l => bubble_eq ha l Q k]
      simpa [F',H,d,Function.comp_def,Pi.div_def] using hp)
  simpa [F',H,d,integral_neg] using h.2

private lemma shell_insertion {a : ℝ} (ha : 0 < a) {Q : Space 3} (hQ : Q ≠ 0)
    (hq : ‖Q‖ < 2) (t : ℝ) :
    (fermiShellRadius ‖Q‖ t/2) * (∫ n : Sphere3.Sph,
      D a Q ((t-1/2) • Q + fermiShellRadius ‖Q‖ t • n.val) ∂Sphere3.sphereMeasure) =
      π * ∫ z in Ioo ((t-1/2)*‖Q‖-fermiShellRadius ‖Q‖ t)
          ((t-1/2)*‖Q‖+fermiShellRadius ‖Q‖ t), ∫ u in (0:ℝ)..1,
          yukawaFockSlope a (1+2*‖Q‖*z*(u+t-1)) := by
  let q := ‖Q‖
  let R := fermiShellRadius q t
  let c := (t-1/2)*q
  have hq0 : 0 < q := norm_pos_iff.mpr hQ
  have hpos : 0 < 1-t*(1-t)*q^2 := by
    change q < 2 at hq
    nlinarith [mul_nonneg (sq_nonneg (t-1/2)) (sq_nonneg q),
      mul_pos (sub_pos.mpr hq) (show 0 < 2+q by linarith)]
  have hR : 0 < R := sqrt_pos.mpr hpos
  have hsq : R^2 = 1-t*(1-t)*q^2 := sq_sqrt hpos.le
  let f (z : ℝ) := avg a (1+2*q*z*(t-1)) (1+2*q*z*t)
  let g (s : ℝ) := f ((R/q)*s+c)
  have hc : Continuous f := by
    let P (z : ℝ) := (1+2*q*z*(t-1),1+2*q*z*t)
    change Continuous ((Function.uncurry (avg a)) ∘ P)
    exact (avg_cont ha).comp (by unfold P; fun_prop)
  have hg : Continuous g := hc.comp (by fun_prop)
  have point (n : Sphere3.Sph) : D a Q ((t-1/2) • Q+R • n.val) = g (inner ℝ Q n.val) := by
    let z := R/q*inner ℝ Q n.val + c
    have hz : q*z = R*inner ℝ Q n.val+(t-1/2)*q^2 := by dsimp [z,c]; field_simp
    have H (b : ℝ) : ‖b • Q + R • n.val‖^2 = b^2*q^2+2*b*R*inner ℝ Q n.val+R^2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right]
      simp only [norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp [q]; ring
    change avg a _ _ = avg a (1+2*q*z*(t-1)) (1+2*q*z*t)
    congr 1
    · rw [show (t-1/2) • Q+R • n.val-(1/2:ℝ) • Q = (t-1) • Q+R • n.val by module, H, hsq]
      linear_combination -2*(t-1)*hz
    · rw [show (t-1/2) • Q+R • n.val+(1/2:ℝ) • Q = t • Q+R • n.val by module, H, hsq]
      linear_combination -2*t*hz
  change R/2 * (∫ n : Sphere3.Sph, D a Q ((t-1/2) • Q+R • n.val) ∂Sphere3.sphereMeasure) =
    π * ∫ z in Ioo (c-R) (c+R), _
  simp_rw [point]
  rw [Sphere3.sphereIntegral_dir hg hQ, smul_eq_mul]
  change R/2 * (2*π/q * ∫ s in (-q)..q, f ((R/q)*s+c)) = _
  rw [intervalIntegral.integral_comp_mul_add f (div_ne_zero hR.ne' hq0.ne') c, smul_eq_mul,
    show R/q*(-q)+c = c-R by field_simp; ring, show R/q*q+c = c+R by field_simp; ring,
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  have hs : R/2*(2*π/q)*(R/q)⁻¹ = π := by field_simp
  rw [← mul_assoc, ← mul_assoc, hs]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  change (∫ u in (0:ℝ)..1, yukawaFockSlope a (max _ 0)) = _
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  have hy : 0 ≤ R^2-(z-c)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hz.1.le) (sub_nonneg.mpr hz.2.le)
    nlinarith
  have hlo : 0 ≤ 1+2*q*z*(t-1) := by
    dsimp [c] at hy
    rw [hsq] at hy
    nlinarith [sq_nonneg (z-q/2)]
  have hhi : 0 ≤ 1+2*q*z*t := by
    dsimp [c] at hy
    rw [hsq] at hy
    nlinarith [sq_nonneg (z+q/2)]
  have hn := add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) hlo) (mul_nonneg hu.1 hhi)
  dsimp only
  rw [max_eq_left (by nlinarith only [hn])]
  congr 1
  ring

/-- At fixed density the signed self-energy insertion is the coupling derivative
of the positive bubble. All three integrals have finite ranges. -/
theorem yukawaBubble_hasDerivAt {a : ℝ} (ha : 0 < a) {Q : Space 3} (hQ : Q ≠ 0)
    (hq : ‖Q‖ < 2) :
    HasDerivAt (fun l => ∫ k, yukawaBubbleIntegrand a l Q k)
      (-π * ∫ t in Ioc (0:ℝ) 1, ∫ z in Ioo ((t-1/2)*‖Q‖-fermiShellRadius ‖Q‖ t)
        ((t-1/2)*‖Q‖+fermiShellRadius ‖Q‖ t), ∫ u in (0:ℝ)..1,
          yukawaFockSlope a (1+2*‖Q‖*z*(u+t-1))) 0 := by
  let g := BoundedContinuousFunction.ofNormedAddCommGroup (D a Q) (dcont ha Q) (bound a)
    (fun k => by
      have h := avg_bounds ha (‖k-(1/2:ℝ) • Q‖^2) (‖k+(1/2:ℝ) • Q‖^2)
      change |avg a _ _| ≤ _
      rw [abs_of_nonneg h.1]; exact h.2)
  have h := bubble_deriv ha Q
  change HasDerivAt _ (-(∫ k, fermiOccupationQuotient Q k * g k)) 0 at h
  rw [integral_fermiOccupationQuotient_shells hQ hq] at h
  simp only [g,BoundedContinuousFunction.coe_ofNormedAddCommGroup] at h
  simp_rw [shell_insertion ha hQ hq] at h
  simpa only [integral_const_mul, neg_mul] using h

/-- The insertion lowers the positive static bubble for each nonzero momentum
below the Fermi diameter. -/
theorem deriv_yukawaBubble_neg {a : ℝ} (ha : 0 < a) {Q : Space 3} (hQ : Q ≠ 0)
    (hq : ‖Q‖ < 2) : deriv (fun l => ∫ k, yukawaBubbleIntegrand a l Q k) 0 < 0 := by
  rw [(bubble_deriv ha Q).deriv, neg_lt_zero]
  let H := fermiOccupationQuotient Q
  let d := D a Q
  have hd (k : Space 3) : 0 < d k := by
    let x := ‖k-(1/2:ℝ) • Q‖^2
    let y := ‖k+(1/2:ℝ) • Q‖^2
    let f (u : ℝ) := yukawaFockSlope a (max (x+(y-x)*u) 0)
    have hc : Continuous f := (continuous_yukawaFockSlope ha).comp (by fun_prop)
    have hh (u : ℝ) : 0 < f u := yukawaFockSlope_pos ha (le_max_right _ _)
    exact intervalIntegral.integral_pos zero_lt_one hc.continuousOn (fun u _ => (hh u).le)
      ⟨0,⟨le_rfl,zero_le_one⟩,hh 0⟩
  have hm : 0 < ∫ k, H k := by
    change 0 < ∫ k, fermiOccupationQuotient Q k
    rw [integral_fermiOccupationQuotient_eq hQ hq]
    apply mul_pos (by positivity)
    apply intervalIntegral.integral_pos zero_lt_one (by fun_prop) (fun _ _ => sqrt_nonneg _)
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp⟩
  have hi := integrable_fermiOccupationQuotient Q
  have hs := (integral_pos_iff_support_of_nonneg (fermiOccupationQuotient_nonneg Q) hi).mp hm
  have hdi : Integrable (fun k => H k*d k) := hi.mul_bdd (dcont ha Q).aestronglyMeasurable
    (c := bound a) (ae_of_all _ fun k => by
      change |d k| ≤ _
      rw [abs_of_pos (hd k)]; exact (avg_bounds ha _ _).2)
  apply (integral_pos_iff_support_of_nonneg (fun k =>
    mul_nonneg (fermiOccupationQuotient_nonneg Q k) (hd k).le) hdi).2
  exact hs.trans_le (measure_mono (fun k hk => mul_ne_zero hk (hd k).ne'))

/-- The reduced first-order response combines the positive vertex with the
signed fixed-density insertion in the same bare momentum normalization. -/
theorem yukawaVertex_add_insertion_eq {a : ℝ} (ha : 0 < a) {Q : Space 3} (hQ : Q ≠ 0)
    (hq : ‖Q‖ < 2) :
    (∫ p : Space 3 × Space 3, fermiOccupationQuotient Q p.1 *
        fermiOccupationQuotient Q p.2 * yukawaWeight a (p.1-p.2)) +
      deriv (fun l => ∫ k, yukawaBubbleIntegrand a l Q k) 0 =
      (∫ t in Ioc (0:ℝ) 1, ∫ s in Ioc (0:ℝ) 1,
        yukawaShell a (fermiShellRadius ‖Q‖ t) (fermiShellRadius ‖Q‖ s) (‖Q‖ * |t-s|)) -
      π * ∫ t in Ioc (0:ℝ) 1, ∫ z in Ioo ((t-1/2)*‖Q‖-fermiShellRadius ‖Q‖ t)
        ((t-1/2)*‖Q‖+fermiShellRadius ‖Q‖ t), ∫ u in (0:ℝ)..1,
          yukawaFockSlope a (1+2*‖Q‖*z*(u+t-1)) := by
  rw [integral_yukawaVertex_eq ha hQ hq, (yukawaBubble_hasDerivAt ha hQ hq).deriv,
    neg_mul, sub_eq_add_neg]

end QM.ManyBody
