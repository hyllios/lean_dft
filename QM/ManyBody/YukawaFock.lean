/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
module

public import QM.ManyBody.YukawaVertex
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Screened Fock energy of the unit Fermi ball

## Main results

The radial derivative in squared momentum is a positive angular integral.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Metric Filter
open scoped ENNReal Topology

namespace QM.ManyBody

private abbrev axis := Space.basis (0 : Fin 3)
private abbrev splitAxis := Space.slice (0 : Fin 3)

/-- Fock energy at squared momentum `E`, with ordinary Lebesgue measure. -/
def yukawaFockEnergy (a E : ℝ) :=
  -(∫ p in ball (0 : Space 3) 1, yukawaWeight a (sqrt E • Space.basis (0 : Fin 3) - p))

/-- The angular representation of the energy derivative. -/
def yukawaFockSlope (a E : ℝ) :=
  4*π * ∫ v in (0:ℝ)..1, v^2 / ((1+a^2+E)^2 - 4*E*v^2)

/-- The Fock ball integral depends only on the squared norm of the momentum. -/
theorem yukawaFockEnergy_ball (a : ℝ) (k : Space 3) :
    yukawaFockEnergy a (‖k‖^2) = -(∫ p in ball (0 : Space 3) 1, yukawaWeight a (k-p)) := by
  let w := ‖k‖ • axis
  let U := Submodule.reflection (ℝ ∙ (k-w))ᗮ
  have he : U k = w := Submodule.reflection_sub (by simp [w,norm_smul])
  unfold yukawaFockEnergy
  rw [Real.sqrt_sq (norm_nonneg _)]
  congr 1
  have h := U.measurePreserving.integral_comp U.toMeasurableEquiv.measurableEmbedding
    ((ball (0 : Space 3) 1).indicator (fun p => yukawaWeight a (w-p)))
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  change (∫ p, (ball (0 : Space 3) 1).indicator (fun p => yukawaWeight a (w-p)) p) = _
  rw [← h]
  apply integral_congr_ae
  filter_upwards with p
  have hm : U p ∈ ball (0 : Space 3) 1 ↔ p ∈ ball (0 : Space 3) 1 := by simp
  by_cases hp : p ∈ ball (0 : Space 3) 1
  · rw [indicator_of_mem hp, indicator_of_mem (hm.mpr hp)]
    simp only [← he, ← U.map_sub, yukawaWeight, U.norm_map]
  · rw [indicator_of_notMem hp, indicator_of_notMem (hm.not.mpr hp)]

private def chord (a r y : ℝ) :=
  ∫ z in (-sqrt (1-y))..sqrt (1-y), (a^2+(r-z)^2+max y 0)⁻¹

private theorem fock_chord (a r : ℝ) (ha : 0 < a) :
    (∫ p in ball (0 : Space 3) 1, yukawaWeight a (r • axis-p)) =
      π * ∫ y in (0:ℝ)..1, chord a r y := by
  let G (p : Space 3) := (ball (0 : Space 3) 1).indicator (fun p => yukawaWeight a (r • axis-p)) p
  have hi : Integrable G := (((yukawaWeight_continuous ha).comp (continuous_const.sub continuous_id)
    ).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    ).mono_set ball_subset_closedBall |>.integrable_indicator measurableSet_ball
  have hp := (Sphere3.slice_measurePreserving (0 : Fin 3)).symm
    splitAxis.toHomeomorph.toMeasurableEquiv
  have hprod := hp.integrable_comp_of_integrable hi
  rw [Measure.volume_eq_prod] at hprod
  have H := hp.integral_comp (Space.slice_symm_measurableEmbedding _) G
  rw [Measure.volume_eq_prod] at H
  change (∫ p, (G ∘ splitAxis.symm) p ∂volume.prod volume) = _ at H
  change Integrable (G ∘ splitAxis.symm) (volume.prod volume) at hprod
  rw [integral_prod_symm _ hprod] at H
  rw [← integral_indicator measurableSet_ball]
  change (∫ p, G p) = _
  rw [← H]
  have hz (y : Space 2) : (∫ z, (G ∘ splitAxis.symm) (z,y)) = chord a r (‖y‖^2) := by
    let b := sqrt (1-‖y‖^2)
    have hm (z : ℝ) : splitAxis.symm (z,y) ∈ ball (0 : Space 3) 1 ↔ z ∈ Ioo (-b) b := by
      rw [mem_ball_zero_iff, Space.norm_slice_symm_eq, Real.sqrt_lt' zero_lt_one]
      change _ ↔ -b < z ∧ z < b
      rw [← abs_lt, Real.norm_eq_abs, sq_abs]
      change _ ↔ |z| < sqrt _
      rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
      constructor <;> intro h <;> nlinarith
    have hw (z : ℝ) : yukawaWeight a (r • axis - splitAxis.symm (z,y)) =
        (a^2+(r-z)^2+‖y‖^2)⁻¹ := by
      unfold axis splitAxis
      rw [Space.basis_self_eq_slice, ← map_smul, ← map_sub]
      change (a^2+‖splitAxis.symm (r*1-z, r • (0:Space 2)-y)‖^2)⁻¹ = _
      simp [splitAxis,Space.norm_slice_symm_eq,Real.sq_sqrt (by positivity :
        0 ≤ (r-z)^2+‖y‖^2), add_assoc]
    have eq (z : ℝ) : (G ∘ splitAxis.symm) (z,y) = (Ioo (-b) b).indicator
        (fun z => (a^2+(r-z)^2+‖y‖^2)⁻¹) z := by
      by_cases hz : z ∈ Ioo (-b) b
      · simp only [Function.comp_apply,G,indicator_of_mem hz,indicator_of_mem ((hm z).mpr hz),hw]
      · simp only [Function.comp_apply,G,indicator_of_notMem hz,
        indicator_of_notMem ((hm z).not.mpr hz)]
    simp_rw [eq]
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (show -b ≤ b from neg_le_self (sqrt_nonneg _))]
    simp [chord,b]
  simp_rw [hz]
  have hy : Integrable (fun y : Space 2 => chord a r (‖y‖^2)) := by
    have hh := hprod.integral_prod_right
    simpa only [hz] using hh
  rw [Space.integral_volume_eq_spherical_integral _ hy]
  have ray (n : sphere (0 : Space 2) 1) :
      (∫ s : Ioi (0:ℝ), (s.val^(2-1)) • chord a r (‖s.val • n.val‖^2)
        ∂(volume.comap Subtype.val)) = (1/2:ℝ) * ∫ y in (0:ℝ)..1, chord a r y := by
    simp only [Nat.reduceSub, pow_one, smul_eq_mul, norm_smul, norm_eq_of_mem_sphere,
      mul_one, Real.norm_eq_abs, sq_abs]
    rw [integral_subtype_comap measurableSet_Ioi (fun s : ℝ => s * chord a r (s^2))]
    have h := integral_comp_rpow_Ioi_of_pos (g := chord a r) (by norm_num : (0:ℝ) < 2)
    simp only [show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, smul_eq_mul,
      mul_assoc, integral_const_mul] at h
    have hh : (∫ y in Ioi (0:ℝ), chord a r y) = ∫ y in (0:ℝ)..1, chord a r y := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hzero (y : ℝ) (hy : y ∉ Ioc (0:ℝ) 1) (hy' : 0 < y) : chord a r y = 0 := by
        have h1 : 1 < y := lt_of_not_ge (fun h => hy ⟨hy',h⟩)
        simp [chord, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h1.le)]
      have he : ∀ y ∈ Ioi (0:ℝ), chord a r y = (Ioc (0:ℝ) 1).indicator (chord a r) y := by
        intro y hy
        by_cases h : y ∈ Ioc (0:ℝ) 1
        · rw [indicator_of_mem h]
        · rw [indicator_of_notMem h, hzero y h hy]
      rw [setIntegral_congr_fun measurableSet_Ioi he, setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun x hx => hx.1)]
    linarith
  simp_rw [ray]
  rw [integral_const, Measure.real, Measure.toSphere_apply_univ, Space.volume_metricBall_two,
    Space.finrank_eq_dim]
  simp [ENNReal.toReal_mul, Real.pi_pos.le, smul_eq_mul]
  ring

private def lineWeight (a y z : ℝ) := (a^2+z^2+max y 0)⁻¹

private lemma line_cont {a : ℝ} (ha : 0 < a) :
    Continuous (Function.uncurry (lineWeight a)) := by
  apply Continuous.inv₀ (f := fun p : ℝ × ℝ => a^2+p.2^2+max p.1 0) (by fun_prop)
  intro p
  exact ((add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg _)).trans_le
    (le_add_of_nonneg_right (le_max_right _ _))).ne'

private lemma chord_endpoints {a : ℝ} (ha : 0 < a) (r y : ℝ) :
    chord a r y = (∫ z in (0:ℝ)..(r+sqrt (1-y)), lineWeight a y z) -
      ∫ z in (0:ℝ)..(r-sqrt (1-y)), lineWeight a y z := by
  have hi : Continuous (lineWeight a y) :=
    (line_cont ha).comp (continuous_const.prodMk continuous_id)
  rw [intervalIntegral.integral_interval_sub_left (hi.intervalIntegrable _ _)
    (hi.intervalIntegrable _ _)]
  unfold chord
  change (∫ z in (-sqrt (1-y))..sqrt (1-y), lineWeight a y (r-z)) = _
  rw [intervalIntegral.integral_comp_sub_left, sub_neg_eq_add]

private def chordSlope (a r y : ℝ) := lineWeight a y (r+sqrt (1-y)) -
  lineWeight a y (r-sqrt (1-y))

private lemma chord_hasDerivAt {a : ℝ} (ha : 0 < a) (r y : ℝ) :
    HasDerivAt (fun x => chord a x y) (chordSlope a r y) r := by
  have hi : Continuous (lineWeight a y) :=
    (line_cont ha).comp (continuous_const.prodMk continuous_id)
  have hp (x : ℝ) := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := x)
    (hi.intervalIntegrable 0 x) hi.aestronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt
  simp_rw [chord_endpoints ha]
  simpa only [chordSlope, mul_one, Function.comp_def, Pi.sub_def, id_eq] using
    ((hp _).comp r ((hasDerivAt_id r).add_const
    (sqrt (1-y)))).sub ((hp _).comp r ((hasDerivAt_id r).sub_const (sqrt (1-y))))

private theorem ball_radial_deriv {a : ℝ} (ha : 0 < a) (r : ℝ) :
    HasDerivAt (fun x => -(∫ p in ball (0 : Space 3) 1, yukawaWeight a (x • axis-p)))
      (-π * ∫ y in (0:ℝ)..1, chordSlope a r y) r := by
  have hline := line_cont ha
  have hc (x : ℝ) : Continuous (chord a x) := by
    simp_rw [funext (chord_endpoints ha x)]
    apply Continuous.sub <;>
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hline <;> fun_prop
  have hs (x : ℝ) : Continuous (chordSlope a x) := by
    unfold chordSlope
    exact (hline.comp (continuous_id.prodMk (continuous_const.add
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))))).sub
      (hline.comp (continuous_id.prodMk (continuous_const.sub
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))))
  have hb (y z : ℝ) : ‖lineWeight a y z‖ ≤ (a^2)⁻¹ := by
    have H : a^2 ≤ a^2+z^2+max y 0 := by linarith [sq_nonneg z, le_max_right y 0]
    change |(a^2+z^2+max y 0)⁻¹| ≤ _
    rw [abs_of_nonneg (inv_nonneg.mpr ((sq_nonneg a).trans H))]
    exact inv_anti₀ (sq_pos_of_pos ha) H
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := chord a) (F' := chordSlope a) (x₀ := r) (a := (0:ℝ)) (b := 1)
    (bound := fun _ => (a^2)⁻¹+(a^2)⁻¹) (s := univ) (μ := volume) univ_mem
    (Eventually.of_forall fun x => (hc x).aestronglyMeasurable) ((hc r).intervalIntegrable _ _)
    (hs r).aestronglyMeasurable (ae_of_all _ fun y _ x _ =>
      (norm_sub_le _ _).trans (add_le_add (hb y _) (hb y _)))
        (continuous_const.intervalIntegrable _ _)
    (ae_of_all _ fun y _ x _ => chord_hasDerivAt ha x y)
  simp_rw [fun x => fock_chord a x ha]
  simpa only [neg_mul, Pi.neg_def] using (hd.2.const_mul π).neg

private lemma denom_bound (a : ℝ) {E v : ℝ} (hE : 0 ≤ E) (hv : v ∈ Icc 0 1) :
    a^4 ≤ (1+a^2+E)^2-4*E*v^2 := by
  have hv' : 0 ≤ 1-v^2 := by nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hv.2)]
  nlinarith [sq_nonneg (1-E), mul_nonneg hE hv', mul_nonneg (sq_nonneg a) hE, sq_nonneg a]

/-- Globally continuous extension of the physical slope by its endpoint value. -/
theorem continuous_yukawaFockSlope {a : ℝ} (ha : 0 < a) :
    Continuous (fun E => yukawaFockSlope a (max E 0)) := by
  let F (E v : ℝ) := v^2 / max (a^4) ((1+a^2+max E 0)^2-4*max E 0*v^2)
  have hc : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry
    apply Continuous.div₀ (by fun_prop) (by fun_prop)
    intro p; exact ((pow_pos ha 4).trans_le (le_max_left _ _)).ne'
  have he (E : ℝ) : yukawaFockSlope a (max E 0) = 4*π * ∫ v in (0:ℝ)..1, F E v := by
    unfold yukawaFockSlope
    congr 1; apply intervalIntegral.integral_congr
    intro v hv; rw [uIcc_of_le zero_le_one] at hv
    simp [F, max_eq_right (denom_bound a (le_max_right E 0) hv)]
  simp_rw [he]
  exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hc _ _)

/-- Uniform positive-screening bound for the angular slope. -/
theorem yukawaFockSlope_bounds {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E) :
    0 ≤ yukawaFockSlope a E ∧ yukawaFockSlope a E ≤ 4*π*(a^4)⁻¹ := by
  let f (v : ℝ) := v^2 / ((1+a^2+E)^2-4*E*v^2)
  have hp (v : ℝ) (hv : v ∈ Icc 0 1) := (pow_pos ha 4).trans_le (denom_bound a hE hv)
  have hc : ContinuousOn f (Icc 0 1) := by
    unfold f; apply ContinuousOn.div (by fun_prop) (by fun_prop) (fun v hv => (hp v hv).ne')
  constructor
  · apply mul_nonneg (by positivity)
    apply intervalIntegral.integral_nonneg zero_le_one
    exact fun v hv => div_nonneg (sq_nonneg _) (hp v hv).le
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∫ _ in (0:ℝ)..1, (a^4)⁻¹ := by
        apply intervalIntegral.integral_mono_on zero_le_one
          (hc.intervalIntegrable_of_Icc zero_le_one) (continuous_const.intervalIntegrable _ _)
        intro v hv
        unfold f
        rw [div_eq_mul_inv]
        calc
          _ ≤ 1 * ((1+a^2+E)^2-4*E*v^2)⁻¹ := mul_le_mul_of_nonneg_right
            (by nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hv.2)]) (inv_nonneg.mpr (hp v hv).le)
          _ ≤ _ := by rw [one_mul]; exact inv_anti₀ (pow_pos ha 4) (denom_bound a hE hv)
      _ = _ := by simp

/-- The Fock slope is strictly positive even at zero squared momentum. -/
theorem yukawaFockSlope_pos {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E) : 0 < yukawaFockSlope a E := by
  have hp (v : ℝ) (hv : v ∈ Icc 0 1) := (pow_pos ha 4).trans_le (denom_bound a hE hv)
  apply mul_pos (by positivity)
  apply intervalIntegral.integral_pos zero_lt_one
  · exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun v hv => (hp v hv).ne')
  · exact fun v hv => div_nonneg (sq_nonneg v) (hp v ⟨hv.1.le,hv.2⟩).le
  · exact ⟨1, ⟨zero_le_one,le_rfl⟩, div_pos (by norm_num) (hp 1 ⟨zero_le_one,le_rfl⟩)⟩

private theorem radial_deriv {a : ℝ} (ha : 0 < a) (r : ℝ) :
    HasDerivAt (fun x => -(∫ p in ball (0 : Space 3) 1, yukawaWeight a (x • axis-p)))
      (yukawaFockSlope a (r^2)*(2*r)) r := by
  have hline := line_cont ha
  have hc : Continuous (chordSlope a r) := by
    unfold chordSlope
    exact (hline.comp (continuous_id.prodMk (continuous_const.add
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))))).sub
      (hline.comp (continuous_id.prodMk (continuous_const.sub
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))))
  have H := intervalIntegral.integral_comp_mul_deriv (g := chordSlope a r)
    (a := (0:ℝ)) (b := 1) (f := fun v : ℝ => 1-v^2) (f' := fun v => -(2*v))
    (fun v _ => by simpa [Pi.sub_def] using (hasDerivAt_const v (1:ℝ)).sub (hasDerivAt_pow 2 v))
    (by fun_prop) hc
  norm_num only [zero_pow, one_pow, sub_zero, sub_self] at H
  rw [intervalIntegral.integral_symm (0:ℝ) 1] at H
  have he (v : ℝ) (hv : v ∈ uIcc (0:ℝ) 1) :
      ((chordSlope a r) ∘ (fun u : ℝ => 1-u^2)) v * (-(2*v)) =
        (8*r) * (v^2/((1+a^2+r^2)^2-4*r^2*v^2)) := by
    rw [uIcc_of_le zero_le_one] at hv
    have h1 : 0 ≤ 1-v^2 := by nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hv.2)]
    have hp : 0 < a^2+(r+v)^2+(1-v^2) := by positivity
    have hm : 0 < a^2+(r-v)^2+(1-v^2) := by positivity
    simp only [Function.comp_apply, chordSlope, lineWeight, sub_sub_cancel, Real.sqrt_sq hv.1,
      max_eq_left h1]
    rw [show (1+a^2+r^2)^2-4*r^2*v^2 =
      (a^2+(r+v)^2+(1-v^2))*(a^2+(r-v)^2+(1-v^2)) by ring]
    generalize hP : a^2+(r+v)^2+(1-v^2) = P at *
    generalize hM : a^2+(r-v)^2+(1-v^2) = M at *
    have hPM : P-M = 4*r*v := by rw [← hP, ← hM]; ring
    field_simp
    linarith [congrArg (fun x : ℝ => 2*v*x) hPM]
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const_mul] at H
  convert ball_radial_deriv ha r using 1
  unfold yukawaFockSlope
  linear_combination π*H

/-- Relative to zero energy, the Fock integral is the primitive of its angular slope.
This identity also determines the right derivative at the band minimum. -/
theorem yukawaFockEnergy_eq_primitive {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E) :
    yukawaFockEnergy a E = yukawaFockEnergy a 0 +
      ∫ x in (0:ℝ)..E, yukawaFockSlope a (max x 0) := by
  let A (x : ℝ) := yukawaFockSlope a (max x 0)
  have hc := continuous_yukawaFockSlope ha
  have h (r : ℝ) : HasDerivAt (fun x => (∫ y in (0:ℝ)..x^2, A y) -
      (-(∫ p in ball (0 : Space 3) 1, yukawaWeight a (x • axis-p)))) 0 r := by
    have hd := (intervalIntegral.integral_hasDerivAt_right (a := 0)
      (hc.intervalIntegrable 0 (r^2)) hc.aestronglyMeasurable.stronglyMeasurableAtFilter
      hc.continuousAt).comp r (hasDerivAt_pow 2 r)
    simpa only [Function.comp_def, Pi.sub_def, max_eq_left (sq_nonneg r), Nat.cast_ofNat,
      Nat.reduceSub, pow_one, sub_self, A] using hd.sub (radial_deriv ha r)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := sqrt E)
    (fun x _ => h x) (continuous_const.intervalIntegrable _ _)
  simp only [intervalIntegral.integral_zero, zero_pow (by decide : 2 ≠ 0),
    intervalIntegral.integral_same,
    Real.sq_sqrt hE] at H
  unfold yukawaFockEnergy
  simp only [Real.sqrt_zero]
  dsimp [A,axis] at H
  linarith

/-- The energy derivative of the negative Fock ball integral, from the right at zero. -/
theorem yukawaFockEnergy_hasDerivWithinAt {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E) :
    HasDerivWithinAt (yukawaFockEnergy a) (yukawaFockSlope a E) (Ici 0) E := by
  have hc := continuous_yukawaFockSlope ha
  have hd := (intervalIntegral.integral_hasDerivAt_right (a := 0) (hc.intervalIntegrable 0 E)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add
      (yukawaFockEnergy a 0)
  rw [max_eq_left hE] at hd
  exact hd.hasDerivWithinAt.congr (fun x hx => yukawaFockEnergy_eq_primitive ha hx)
    (yukawaFockEnergy_eq_primitive ha hE)

/-- Above the band minimum the Fock energy has an ordinary two-sided derivative. -/
theorem yukawaFockEnergy_hasDerivAt {a E : ℝ} (ha : 0 < a) (hE : 0 < E) :
    HasDerivAt (yukawaFockEnergy a) (yukawaFockSlope a E) E :=
  (yukawaFockEnergy_hasDerivWithinAt ha hE.le).hasDerivAt (Ici_mem_nhds hE)

end QM.ManyBody
