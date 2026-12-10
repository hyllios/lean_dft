/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Prolate spheroidal integration in three dimensions

## Main results

* `MeasureTheory.integral_two_focus_distances` reduces a measurable function of
  the distances to the two foci at axial positions ±1 to an integral over the
  half-strip `u > 1`, `-1 < v < 1`, with volume factor `2π (u² - v²)`.
-/

namespace MeasureTheory

open Real Set

/-- Axial coordinate and squared transverse radius in prolate coordinates with
foci at axial positions ±1. -/
private def cyl (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * p.2, (p.1 ^ 2 - 1) * (1 - p.2 ^ 2))

private def prolateDomain := Ioi (1 : ℝ) ×ˢ Ioo (-1 : ℝ) 1

private noncomputable def cylDeriv (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![p.2, p.1; 2 * p.1 * (1 - p.2^2), -2 * p.2 * (p.1^2 - 1)]).toContinuousLinearMap

private theorem cyl_deriv (p : ℝ × ℝ) : HasFDerivAt cyl (cylDeriv p) p := by
  let f := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  let g := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  unfold cylDeriv
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! (f.mul g).prodMk (((f.pow 2).sub_const 1).mul ((g.pow 2).const_sub 1)) using 1
  ext <;> simp [ContinuousLinearMap.prod_apply] <;> ring

private theorem cyl_distances {u v : ℝ} (hu : 1 < u) (hv : v ∈ Ioo (-1 : ℝ) 1) :
    sqrt (((cyl (u,v)).1 + 1)^2 + (cyl (u,v)).2) = u + v ∧
    sqrt (((cyl (u,v)).1 - 1)^2 + (cyl (u,v)).2) = u - v := by
  constructor
  · rw [show ((cyl (u,v)).1 + 1)^2 + (cyl (u,v)).2 = (u + v)^2 by dsimp [cyl]; ring]
    exact sqrt_sq (by linarith [hv.1])
  · rw [show ((cyl (u,v)).1 - 1)^2 + (cyl (u,v)).2 = (u - v)^2 by dsimp [cyl]; ring]
    exact sqrt_sq (by linarith [hv.2])

private theorem cyl_inj : InjOn cyl prolateDomain := by
  rintro ⟨u,v⟩ ⟨hu,hv⟩ ⟨a,b⟩ ⟨ha,hb⟩ he
  have h := cyl_distances hu hv
  rw [he] at h
  have h' := cyl_distances ha hb
  exact Prod.ext (by dsimp; linarith [h.1,h.2,h'.1,h'.2])
    (by dsimp; linarith [h.1,h.2,h'.1,h'.2])

private theorem cyl_image : cyl '' prolateDomain = univ ×ˢ Ioi (0 : ℝ) := by
  ext ⟨z,w⟩
  constructor
  · rintro ⟨⟨u,v⟩, ⟨hu,hv⟩, he⟩
    rw [← he]
    change True ∧ 0 < (u^2 - 1) * (1 - v^2)
    exact ⟨trivial, mul_pos (by nlinarith [show 1 < u from hu, sq_nonneg (u - 1)])
      (by nlinarith [mul_pos (sub_pos.mpr hv.2) (show 0 < 1 + v by linarith [hv.1])])⟩
  · rintro ⟨_, hw⟩
    change 0 < w at hw
    let a := sqrt ((z + 1)^2 + w)
    let b := sqrt ((z - 1)^2 + w)
    have ha : a^2 = (z + 1)^2 + w := sq_sqrt (by positivity)
    have hb : b^2 = (z - 1)^2 + w := sq_sqrt (by positivity)
    have a₀ : 0 ≤ a := sqrt_nonneg _
    have b₀ : 0 ≤ b := sqrt_nonneg _
    have a₁ : |z + 1| < a := (sq_lt_sq₀ (abs_nonneg _) a₀).mp (by rw [sq_abs, ha]; linarith)
    have b₁ : |z - 1| < b := (sq_lt_sq₀ (abs_nonneg _) b₀).mp (by rw [sq_abs, hb]; linarith)
    have ab : 2 < a + b := by linarith [le_abs_self (z + 1), neg_le_abs (z - 1)]
    have zab : ((a + b) / 2) * ((a - b) / 2) = z := by nlinarith
    have hab : |z| < (a + b) / 2 := by
      rw [abs_lt]
      constructor <;> linarith [le_abs_self (z + 1), le_abs_self (z - 1),
        neg_le_abs (z + 1), neg_le_abs (z - 1)]
    have hv : |(a - b) / 2| < 1 := by
      rw [← zab, abs_mul, abs_of_pos (by linarith : 0 < (a + b) / 2)] at hab
      nlinarith
    refine ⟨((a + b) / 2,(a - b) / 2), ⟨by change 1 < (a + b) / 2; linarith, abs_lt.mp hv⟩, ?_⟩
    apply Prod.ext zab
    change (((a + b) / 2)^2 - 1) * (1 - ((a - b) / 2)^2) = w
    calc
      _ = a^2 - (((a + b) / 2) * ((a - b) / 2) + 1)^2 := by ring
      _ = w := by rw [zab, ha]; ring

/-- Prolate change of variables after azimuthal integration. The second
cylindrical variable is the squared transverse radius. -/
private theorem prolate_meridian_integral (g : ℝ × ℝ → ℝ) :
    (∫ p in univ ×ˢ Ioi (0 : ℝ), g p) =
      ∫ p in Ioi (1 : ℝ) ×ˢ Ioo (-1 : ℝ) 1,
        (2 * (p.1^2 - p.2^2)) * g (p.1 * p.2, (p.1^2 - 1) * (1 - p.2^2)) := by
  rw [← cyl_image, integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_Ioi.prod measurableSet_Ioo) (fun p _ => (cyl_deriv p).hasFDerivWithinAt)
    cyl_inj]
  apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  have hdet : (cylDeriv (u,v)).det = -(2 * (u^2 - v^2)) := by
    simp only [cylDeriv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
      Matrix.det_fin_two_of]
    ring
  dsimp only
  rw [hdet, abs_neg, abs_of_nonneg]
  · rfl
  · have h₁ : 1 < u := hu
    have h₂ : -1 < v := hv.1
    have h₃ : v < 1 := hv.2
    nlinarith [mul_pos (sub_pos.mpr h₃) (show 0 < 1 + v by linarith), sq_nonneg (u - 1)]

private theorem transverse_area :
    MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 2) => ‖y‖^2) volume
      (ENNReal.ofReal π • volume.restrict (Ioi 0)) := by
  let f := fun y : EuclideanSpace ℝ (Fin 2) => ‖y‖^2
  have hf : Measurable f := by dsimp [f]; fun_prop
  let μ := volume.map f
  let ν : Measure ℝ := ENNReal.ofReal π • volume.restrict (Ioi 0)
  have hc (t : ℝ) : μ (Iic t) = ν (Iic t) := by
    simp only [μ, ν, Measure.map_apply hf measurableSet_Iic, smul_apply,
      smul_eq_mul, Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Real.volume_Ioc,
      sub_zero]
    by_cases ht : 0 ≤ t
    · have hset : f ⁻¹' Iic t = Metric.closedBall 0 (sqrt t) := by
        ext y
        simpa [f, Metric.mem_closedBall, dist_zero_right] using
          (Real.le_sqrt (norm_nonneg y) ht).symm
      rw [hset, EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (sqrt_nonneg _),
        sq_sqrt ht, mul_comm]
    · have hset : f ⁻¹' Iic t = ∅ := by
        ext y; simp [f, (lt_of_lt_of_le (lt_of_not_ge ht) (sq_nonneg ‖y‖)).not_ge]
      simp [hset, ENNReal.ofReal_of_nonpos (le_of_not_ge ht)]
  have hn (t : ℝ) : ν (Iic t) ≠ ⊤ := by
    simp [ν, Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi]
    finiteness
  refine ⟨hf, Measure.ext_of_Ioc' μ ν (fun a b _ => ne_top_of_le_ne_top
    ((hc b).trans_ne (hn b)) (measure_mono Ioc_subset_Iic_self)) ?_⟩
  intro a b hab
  rw [← Iic_sdiff_Iic, measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic
    ((hc a).trans_ne (hn a)), measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic
    (hn a), hc a, hc b]

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private def axial (x : R3) : ℝ × ℝ := (x 0, (x 1)^2 + (x 2)^2)

private theorem axial_volume :
    MeasurePreserving axial volume (ENNReal.ofReal π • volume.restrict (univ ×ˢ Ioi 0)) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))
  have he : MeasurePreserving e volume (volume.prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
        ((MeasurePreserving.id volume).prod
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm))
  have h := ((MeasurePreserving.id volume).prod transverse_area).comp he
  rw [Measure.prod_smul_right] at h
  convert h using 1
  · funext x
    refine Prod.ext ?_ ?_
    · rfl
    change (x 1)^2 + (x 2)^2 = ‖(e x).2‖^2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  · rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-- Three-dimensional integration for functions of the distances from the two
foci at axial coordinates ±1. -/
theorem integral_two_focus_distances (F : ℝ → ℝ → ℝ) (hF : Measurable (Function.uncurry F)) :
    (∫ x : R3, F (‖x - EuclideanSpace.single 0 (-1)‖) (‖x - EuclideanSpace.single 0 1‖)) =
      π * ∫ p in Ioi (1 : ℝ) ×ˢ Ioo (-1 : ℝ) 1,
        (2 * (p.1^2 - p.2^2)) * F (p.1 + p.2) (p.1 - p.2) := by
  let g := fun p : ℝ × ℝ => F (sqrt ((p.1 + 1)^2 + p.2)) (sqrt ((p.1 - 1)^2 + p.2))
  have hg : Measurable g := hF.comp (Measurable.prodMk (by fun_prop) (by fun_prop))
  have hdist (x : R3) (a : ℝ) : ‖x - EuclideanSpace.single 0 a‖ =
      sqrt (((axial x).1 - a)^2 + (axial x).2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    congr 1
    simp [axial, EuclideanSpace.single, Real.norm_eq_abs, sq_abs]
    ring
  calc
    _ = ∫ x : R3, g (axial x) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [g, hdist, sub_neg_eq_add]
    _ = _ := by
      rw [← integral_map axial_volume.measurable.aemeasurable
        (hg.aestronglyMeasurable (μ := volume.map axial)), axial_volume.map_eq,
        integral_smul_measure, ENNReal.toReal_ofReal pi_pos.le, smul_eq_mul,
        prolate_meridian_integral]
      congr 1
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      rintro ⟨u,v⟩ ⟨hu,hv⟩
      change _ * F _ _ = _ * F _ _
      exact congrArg (_ * ·) (congrArg₂ F (cyl_distances hu hv).1 (cyl_distances hu hv).2)

end MeasureTheory
