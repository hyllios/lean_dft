/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.DifferenceQuotient

/-!
# Periodic orbitals and their weak Fourier derivatives

## Main results

* `orbital_fourier_derivative` identifies the circle weak derivative of an absolutely
  continuous representative with matching endpoint traces.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open MeasureTheory Set SturmLiouville Filter Topology AddCircle Complex

lemma integral_period_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ t, f t ∂vol01) = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

lemma lifted_ae (f : ℝ → ℂ) :
    (fun t : ℝ => liftIoc 1 0 f (t : UnitAddCircle)) =ᵐ[vol01] f := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  apply liftIoc_coe_apply
  simpa using Ioo_subset_Ioc_self ht

lemma lift_mem {f : ℝ → ℂ} (h : MemLp f 2 vol01) : MemLp (liftIoc 1 0 f) 2 haarAddCircle := by
  rw [← circle_volume]
  apply MemLp.memLp_liftIoc
  simpa [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1))] using h

lemma char_contDiff (k : ℤ) : ContDiff ℝ 1 (fun t : ℝ => fourier k (t : UnitAddCircle)) := by
  simp only [fourier_coe_apply, ofReal_one, div_one]
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

private lemma integral_ac_derivative {f v : ℝ → ℂ} (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hi : Integrable v vol01) (hd : ∀ᵐ t ∂vol01, HasDerivAt f (v t) t) :
    (∫ t, v t ∂vol01) = f 1 - f 0 := by
  have component (L : ℂ →L[ℝ] ℝ) :
      L (∫ t, v t ∂vol01) = L (f 1 - f 0) := by
    rw [← L.integral_comp_comm hi, map_sub]
    refine Eq.trans ?_
      (L.lipschitzWith.comp_absolutelyContinuousOnInterval hf).integral_deriv_eq_sub
    rw [← integral_period_interval]
    apply integral_congr_ae
    filter_upwards [hd] with t ht
    exact (L.hasFDerivAt.comp_hasDerivAt t ht).deriv.symm
  exact Complex.ext (component Complex.reCLM) (component Complex.imCLM)

private lemma coeff_lift (k : ℤ) (g : ℝ → ℂ) :
    fourierCoeff (liftIoc 1 0 g) k = ∫ x, fourier (-k) (x : UnitAddCircle) * g x ∂vol01 := by
  change (∫ x, fourier (-k) x * liftIoc 1 0 g x ∂haarAddCircle) = _
  rw [integral_period_cover]
  exact integral_congr_ae ((lifted_ae g).mono fun x hx =>
    congrArg (fourier (-k) (x : UnitAddCircle) * ·) hx)

lemma orbital_fourier_derivative {f : ℝ → ℂ} (hf : PeriodicH1 f) (k : ℤ) :
    fourierCoeff (liftIoc 1 0 (deriv f)) k =
      2 * Real.pi * I * k * fourierCoeff (liftIoc 1 0 f) k := by
  let e (x : ℝ) := fourier (-k) (x : UnitAddCircle)
  let a : ℂ := 2 * Real.pi * I * k
  have hc := (char_contDiff (-k)).continuous
  have hn (x : ℝ) : ‖e x‖ = 1 := Circle.norm_coe _
  have hfcont := hf.ac.continuousOn
  have hfi : Integrable f vol01 := hfcont.integrableOn_Icc.mono_set (by
    simpa only [min_eq_left zero_le_one, max_eq_right zero_le_one] using
      (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1)))
  have hdi : Integrable (deriv f) vol01 :=
    ((memLp_two_iff_integrable_sq_norm (measurable_deriv _).aestronglyMeasurable).2
      (kinetic_integrable hf)).integrable one_le_two
  have prodI {g : ℝ → ℂ} (hg : Integrable g vol01) : Integrable (fun x => e x * g x) vol01 :=
    hg.bdd_mul hc.aestronglyMeasurable (ae_of_all _ fun x => (hn x).le)
  have hac : AbsolutelyContinuousOnInterval (fun x => e x * f x) 0 1 :=
    (char_contDiff (-k)).contDiffOn.absolutelyContinuousOnInterval.smul hf.ac
  have hd : ∀ᵐ t ∂vol01, HasDerivAt (fun x => e x * f x)
      (e t * deriv f t - a * (e t * f t)) t := by
    filter_upwards [ae_restrict_of_ae (ac_ae_deriv hf.ac), ae_restrict_mem measurableSet_Ioo]
      with t hdt ht
    have mem : t ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht
    have hh := (hasDerivAt_fourier_neg 1 k t).fun_mul (hdt mem)
    apply hh.congr_deriv
    dsimp only [e, a]
    simp only [ofReal_one, div_one]
    ring
  have hi : Integrable (fun t => e t * deriv f t - a * (e t * f t)) vol01 :=
    (prodI hdi).sub ((prodI hfi).const_mul a)
  have h := integral_ac_derivative hac hi hd
  rw [coeff_lift, coeff_lift]
  rw [integral_sub (prodI hdi) ((prodI hfi).const_mul a), integral_const_mul] at h
  have hend : (fun x : ℝ => e x * f x) 1 - (fun x : ℝ => e x * f x) 0 = 0 := by
    simp only [e, AddCircle.coe_period, AddCircle.coe_zero, hf.trace_eq, sub_self]
  apply sub_eq_zero.mp
  exact h.trans hend

end DFT.Continuum.Torus.GroundState
