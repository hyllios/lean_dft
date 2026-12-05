/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.OrbitalFourier

/-!
# Periodic Harriman orbitals

## Main results

* `harriman_regular` bounds the kinetic energy of each complex orbital linearly in the
  kinetic energy of the normalized square root.
* `harriman_inner` computes the orbital overlaps by a cumulative-density substitution.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open MeasureTheory Set SturmLiouville Filter AddCircle Complex DFT.Continuum.Line.GroundState

def harrimanOrbital (g : ℝ → ℝ) (k : ℤ) (x : ℝ) : ℂ :=
  (g x : ℂ) * fourier k ((cumF g x : ℝ) : UnitAddCircle)

def phaseSpeed (k : ℤ) := ‖2 * (Real.pi : ℂ) * I * k‖

variable {g : ℝ → ℝ}

private lemma fourth_bound (hg : H1N g) (hm : ∫ t, g t ^ 2 ∂vol01 = 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : g t ^ 4 ≤ 8 * (1 + kinM g) := by
  have hK : 0 ≤ kinM g := integral_nonneg fun _ => sq_nonneg _
  let r := √(kinM g)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = kinM g := Real.sq_sqrt hK
  have ha : 0 < 1 + r := by positivity
  have hd : kinM g / (1 + r) ≤ r := (div_le_iff₀ ha).2 (by nlinarith)
  have hs := sq_le_H1N hg ha ht
  rw [hm, mul_one] at hs
  have hsq : g t ^ 2 ≤ 2 + 2 * r := by linarith
  have h4 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
  nlinarith [sq_nonneg (1 - r)]

private lemma derivative_bound (hg : H1N g) (hc : Continuous g) (hm : ∫ t, g t ^ 2 ∂vol01 = 1)
    (k : ℤ) : ∀ᵐ t ∂vol01, ‖deriv (harrimanOrbital g k) t‖ ^ 2 ≤
      2 * deriv g t ^ 2 + (16 * phaseSpeed k ^ 2 * (1 + kinM g)) * g t ^ 2 := by
  filter_upwards [ae_real_deriv hg, ae_restrict_mem measurableSet_Ioo] with t hd ht
  let e := fourier k ((cumF g t : ℝ) : UnitAddCircle)
  have he : ‖e‖ = 1 := Circle.norm_coe _
  have hphase := (hasDerivAt_fourier 1 k (cumF g t)).scomp t (hasDerivAt_cumF' hc t)
  have hdφ := hd.ofReal_comp.fun_mul hphase
  change HasDerivAt (harrimanOrbital g k) _ t at hdφ
  rw [hdφ.deriv]
  let a := ((deriv g t : ℝ) : ℂ) * e
  let b := (g t : ℂ) * (g t ^ 2 • (2 * (Real.pi : ℂ) * I * k / (1 : ℝ) * e))
  change ‖a + b‖ ^ 2 ≤ _
  have ha : ‖a‖ ^ 2 = deriv g t ^ 2 := by simp [a, he]
  have hb : ‖b‖ ^ 2 = phaseSpeed k ^ 2 * g t ^ 2 * g t ^ 4 := by
    simp only [b, ofReal_one, div_one, norm_mul, norm_smul, he, mul_one, norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g t)), mul_pow, sq_abs, phaseSpeed]
    ring
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have h4 := mul_le_mul_of_nonneg_left (fourth_bound hg hm (Ioo_subset_Icc_self ht))
    (mul_nonneg (sq_nonneg (phaseSpeed k)) (sq_nonneg (g t)))
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem harriman_regular (hg : H1N g) (hc : Continuous g) (ht : g 1 = g 0)
    (hm : ∫ t, g t ^ 2 ∂vol01 = 1) (k : ℤ) :
    PeriodicH1 (harrimanOrbital g k) ∧ (∫ t, ‖deriv (harrimanOrbital g k) t‖ ^ 2 ∂vol01) ≤
      (2 + 16 * phaseSpeed k ^ 2) * (1 + kinM g) := by
  have hf0 : cumF g 0 = 0 := intervalIntegral.integral_same
  have hf1 : cumF g 1 = 1 := by rw [cumF, ← integral_vol01, hm]
  let c := 16 * phaseSpeed k ^ 2 * (1 + kinM g)
  have hi : Integrable (fun t => 2 * deriv g t ^ 2 + c * g t ^ 2) vol01 :=
    (hg.int_dsq.const_mul 2).add (hg.int_sq.const_mul c)
  have hb := derivative_bound hg hc hm k
  have hd : Integrable (fun t => ‖deriv (harrimanOrbital g k) t‖ ^ 2) vol01 :=
    hi.mono' ((measurable_deriv _).norm.pow_const 2).aestronglyMeasurable
      (hb.mono fun t h => by simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using h)
  have hphase := (char_contDiff k).comp (contDiff_cumF' hc)
  refine ⟨⟨(ofRealH1 hg ht).ac.smul hphase.contDiffOn.absolutelyContinuousOnInterval,
    by simp only [harrimanOrbital, hf0, hf1, ht, AddCircle.coe_period, AddCircle.coe_zero],
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hd⟩,
    (integral_mono_ae hd hi hb).trans ?_⟩
  rw [integral_add (hg.int_dsq.const_mul 2) (hg.int_sq.const_mul c), integral_const_mul,
    integral_const_mul, hm]
  dsimp only [c, kinM]
  linarith

theorem harriman_inner (hc : Continuous g) (hm : ∫ t, g t ^ 2 ∂vol01 = 1) (k l : ℤ) :
    (∫ t, inner ℂ (harrimanOrbital g k t) (harrimanOrbital g l t) ∂vol01) =
      if k = l then 1 else 0 := by
  let H (x : UnitAddCircle) := inner ℂ (fourier k x) (fourier l x)
  have hH : Continuous (fun t : ℝ => H (t : UnitAddCircle)) :=
    ((char_contDiff k).continuous.inner (𝕜 := ℂ) (char_contDiff l).continuous)
  have h := intervalIntegral.integral_deriv_smul_comp (a := 0) (b := 1) (f := cumF g)
    (f' := fun x => g x ^ 2) (g := fun t => H (t : UnitAddCircle))
    (fun x _ => hasDerivAt_cumF' hc x) (hc.pow 2).continuousOn hH
  have hf1 : cumF g 1 = 1 := by rw [cumF, ← integral_vol01, hm]
  rw [show cumF g 0 = 0 from intervalIntegral.integral_same, hf1,
    ← integral_period_interval, ← integral_period_interval, ← integral_period_cover H] at h
  calc
    _ = ∫ t, g t ^ 2 • H (cumF g t : UnitAddCircle) ∂vol01 := by
      apply integral_congr_ae
      exact ae_of_all _ fun t => by
        simp only [harrimanOrbital, H, RCLike.inner_apply', map_mul, Complex.conj_ofReal,
          Complex.real_smul, Complex.ofReal_pow]
        ring
    _ = _ := h
    _ = _ := by
      have hh := orthonormal_iff_ite.mp (orthonormal_fourier (T := 1)) k l
      rw [L2.inner_def] at hh
      refine Eq.trans ?_ hh
      apply integral_congr_ae
      filter_upwards [coeFn_fourierLp (T := 1) 2 k, coeFn_fourierLp (T := 1) 2 l] with x hk hl
      rw [hk, hl]

end DFT.Continuum.Torus.GroundState
