/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import Mathlib.Analysis.Normed.Group.Tannery
import ForMathlib.Analysis.Fourier.CircleTranslation
import ForMathlib.Analysis.Normed.Lp.Derivative

/-!
# Sobolev regularity of moving coordinate changes

When the proposed derivative is continuous in the Sobolev norm, testing against
every Fourier coefficient suffices to obtain the strong derivative. Translation
by a continuous time-dependent displacement preserves strong Sobolev continuity.
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open Complex Set Filter Topology
open scoped lp

variable {D : ℕ}

private noncomputable def weight (s : ℕ) (k : Mom D) : ℝ := √(1+kSq k^s)

private lemma weight_sq (s : ℕ) (k : Mom D) : weight s k ^ 2 = 1+kSq k^s :=
  Real.sq_sqrt (add_nonneg zero_le_one (pow_nonneg (kSq_nonneg k) s))

private noncomputable def liftHs (s : ℕ) (f : Fn D) : ℓ²(Mom D, ℂ) := by
  classical
  exact if h : MemHs s f then ⟨fun k => (weight s k : ℂ)*f k, by
    change Memℓp (fun k => (weight s k : ℂ) * f k) 2
    rw [memℓp_gen_iff (by norm_num)]
    simpa [MemHs, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, weight_sq] using h⟩ else 0

private lemma lift_apply {s : ℕ} {f : Fn D} (h : MemHs s f) (k : Mom D) :
    liftHs s f k = (weight s k : ℂ) * f k := by
  simp [liftHs, h]

private lemma lift_norm {s : ℕ} {f : Fn D} (h : MemHs s f) :
    ‖liftHs s f‖ ^ 2 = normHsSq s f := by
  simpa [normHsSq, lift_apply h, norm_mul, mul_pow, Real.norm_eq_abs, Complex.norm_real,
    weight_sq, sq_abs] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (liftHs s f)

private lemma lift_sub {s : ℕ} {f g : Fn D} (hf : MemHs s f) (hg : MemHs s g) :
    liftHs s (f-g) = liftHs s f - liftHs s g := by
  apply lp.ext
  funext k
  change liftHs s (f-g) k = liftHs s f k - liftHs s g k
  simp only [lift_apply (hf.sub hg), lift_apply hf, lift_apply hg, Pi.sub_apply, mul_sub]

private lemma lift_smul {s : ℕ} {f : Fn D} (hf : MemHs s f) (c : ℝ) :
    liftHs s (c • f) = c • liftHs s f := by
  apply lp.ext
  funext k
  change liftHs s (c • f) k = c • liftHs s f k
  simp only [lift_apply (hf.smul c), lift_apply hf, Pi.smul_apply, Complex.real_smul]
  ring

private theorem lift_cont_iff {s : ℕ} {T : ℝ} {f : ℝ → Fn D} (hf : ∀ t ∈ Icc 0 T, MemHs s (f t)) :
    ContHs s f T ↔ ContinuousOn (fun t => liftHs s (f t)) (Icc 0 T) := by
  constructor
  · intro h t ht
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have lim := (h.2 t ht).sqrt
    rw [Real.sqrt_zero] at lim
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [← lift_norm ((hf r hr).sub (hf t ht)), lift_sub (hf r hr) (hf t ht),
      Real.sqrt_sq (norm_nonneg _)]
  · intro h
    refine ⟨hf, fun t ht => ?_⟩
    have lim := (tendsto_iff_norm_sub_tendsto_zero.mp (h t ht)).pow 2
    simp only [zero_pow (by decide : 2 ≠ 0)] at lim
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [← lift_norm ((hf r hr).sub (hf t ht)), lift_sub (hf r hr) (hf t ht)]

/-- Multiplication by a continuous real time-dependent coefficient in the Sobolev norm. -/
theorem contHs_smul_time {s : ℕ} {T : ℝ} {f : ℝ → Fn D} {c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 T)) (hf : ContHs s f T) : ContHs s (fun t => c t • f t) T := by
  apply (lift_cont_iff fun t ht => (hf.1 t ht).smul (c t)).mpr
  exact (hc.smul ((lift_cont_iff hf.1).mp hf)).congr fun t ht => lift_smul (hf.1 t ht) (c t)

/-- Adding strongly continuous Sobolev curves preserves the same order. -/
theorem contHs_add {s : ℕ} {T : ℝ} {f g : ℝ → Fn D} (hf : ContHs s f T) (hg : ContHs s g T) :
    ContHs s (fun t => f t + g t) T := by
  apply (lift_cont_iff fun t ht => (hf.1 t ht).add (hg.1 t ht)).mpr
  apply (((lift_cont_iff hf.1).mp hf).add ((lift_cont_iff hg.1).mp hg)).congr
  intro t ht
  apply lp.ext
  funext k
  change liftHs s (f t + g t) k = liftHs s (f t) k + liftHs s (g t) k
  simp only [lift_apply ((hf.1 t ht).add (hg.1 t ht)), lift_apply (hf.1 t ht),
    lift_apply (hg.1 t ht), Pi.add_apply, mul_add]

/-- Lowering the order preserves strong time continuity. -/
theorem contHs_lower {s r : ℕ} {T : ℝ} {f : ℝ → Fn D} (h : s ≤ r) (hf : ContHs r f T) :
    ContHs s f T := by
  refine ⟨fun t ht => memHs_mono h (hf.1 t ht), fun t ht => ?_⟩
  apply squeeze_zero' (Eventually.of_forall fun _ => nx_normHsSq_nonneg _ _) _
    (by simpa using (hf.2 t ht).const_mul 2)
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact du_normHsSq_le_of_le h ((hf.1 u hu).sub (hf.1 t ht))

/-- A spatial derivative is continuous as a map from Hˢ⁺¹ to Hˢ. -/
theorem contHs_dx {s : ℕ} {T : ℝ} {f : ℝ → Fn 1} (hf : ContHs (s+1) f T) :
    ContHs s (fun t => dx (f t)) T := by
  refine ⟨fun t ht => (dx_bound s (hf.1 t ht)).1, fun t ht => ?_⟩
  apply squeeze_zero' (Eventually.of_forall fun _ => nx_normHsSq_nonneg _ _) _
    (by simpa using (hf.2 t ht).const_mul 2)
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [← dx_sub]
  exact (dx_bound s ((hf.1 u hu).sub (hf.1 t ht))).2

/-- Recover the full Sobolev derivative on a closed time interval from its Fourier
coefficients and strong continuity of the proposed derivative. -/
theorem hasDerivHs_of_modes {s : ℕ} {T : ℝ} {f g : ℝ → Fn D}
    (hf : ∀ t ∈ Icc 0 T, MemHs s (f t)) (hg : ContHs s g T)
    (hd : ∀ k t, t ∈ Icc 0 T → HasDerivWithinAt (fun r => f r k) (g t k) (Icc 0 T) t) :
    HasDerivHs s f g T := by
  let F t := liftHs s (f t)
  let G t := liftHs s (g t)
  have cg : ContinuousOn G (Icc 0 T) := (lift_cont_iff hg.1).mp hg
  have coord k t (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun r => F r k) (G t k) (Icc 0 T) t := by
    change HasDerivWithinAt _ (liftHs s (g t) k) _ _
    rw [lift_apply (hg.1 t ht)]
    exact ((hd k t ht).const_mul (weight s k : ℂ)).congr (fun r hr => lift_apply (hf r hr) k)
      (lift_apply (hf t ht) k)
  refine ⟨hg.1, fun t ht => ?_⟩
  have bound := (tendsto_iff_norm_sub_tendsto_zero.mp
    (hasDerivWithinAt_iff_tendsto_slope.mp (lp.hasDerivWithinAt_of_apply cg coord ht))).pow 2
  simp only [zero_pow (by decide : 2 ≠ 0)] at bound
  apply bound.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have diff := (hf r hr.1).sub (hf t ht)
  rw [← lift_norm ((diff.smul (r-t)⁻¹).sub (hg.1 t ht)),
    lift_sub (diff.smul (r-t)⁻¹) (hg.1 t ht), lift_smul diff, lift_sub (hf r hr.1) (hf t ht)]
  rfl

/-- Translating a fixed profile continuously changes it in the same Sobolev norm. -/
theorem translateField_continuous {s : ℕ} {f : Fn 1} (hf : MemHs s f) (b : ℝ) :
    Tendsto (fun r => normHsSq s (translateField r f - translateField b f)) (𝓝 b) (𝓝 0) := by
  let weight (q : Mom 1) := 1 + kSq q ^ s
  let term (r : ℝ) (q : Mom 1) := weight q * ‖(translateField r f - translateField b f) q‖ ^ 2
  have unit (r : ℝ) (q : Mom 1) : ‖translationPhase r q‖ = 1 := norm_exp_ofReal_mul_I _
  have pt (q : Mom 1) : Tendsto (fun r => term r q) (𝓝 b) (𝓝 0) := by
    have h : Continuous (fun r => translationPhase r q * f q) := by
      unfold translationPhase
      fun_prop
    simpa only [term, translateField, Pi.sub_apply, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero] using ((((h.tendsto b).sub_const (translationPhase b q * f q)).norm.pow 2).const_mul (weight q))
  have lim := tendsto_tsum_of_dominated_convergence (f := term) (g := fun _ => 0)
    (hf.mul_left 4) pt (Eventually.of_forall fun r q => by
      have wq : 0 ≤ weight q := by exact add_nonneg zero_le_one (pow_nonneg (kSq_nonneg q) s)
      have diff := norm_sub_le (translateField r f q) (translateField b f q)
      simp only [translateField, norm_mul, unit, one_mul] at diff
      change ‖weight q * ‖translateField r f q - translateField b f q‖^2‖ ≤ 4*(weight q * ‖f q‖^2)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg wq (sq_nonneg _))]
      have sqb := pow_le_pow_left₀ (norm_nonneg _) diff 2
      have e := mul_le_mul_of_nonneg_left sqb wq
      dsimp only [translateField] at *
      nlinarith only [e])
  simpa only [tsum_zero, term, weight, normHsSq] using lim

/-- A continuous displacement preserves strong time continuity at the full spatial order. -/
theorem translate_contHs {s : ℕ} {T : ℝ} {f : ℝ → Fn 1} {b : ℝ → ℝ} (hf : ContHs s f T)
    (hb : ContinuousOn b (Icc 0 T)) : ContHs s (fun t => translateField (b t) (f t)) T := by
  have mem (r : ℝ) t (ht : t ∈ Icc 0 T) := (translateField_sobolev s r (f t)).1.mpr (hf.1 t ht)
  refine ⟨fun t ht => mem (b t) t ht, fun t ht => ?_⟩
  have fixed := (translateField_continuous (hf.1 t ht) (b t)).comp (hb t ht)
  have hz := ((hf.2 t ht).const_mul 2).add (fixed.const_mul 2)
  apply squeeze_zero' (Eventually.of_forall fun _ => nx_normHsSq_nonneg _ _) _ (by simpa using hz)
  filter_upwards [self_mem_nhdsWithin] with r hr
  let x := translateField (b r) (f r)
  let y := translateField (b r) (f t)
  let z := translateField (b t) (f t)
  have e := du_normHsSq_sub_le ((mem (b r) r hr).sub (mem (b r) t ht))
    ((mem (b t) t ht).sub (mem (b r) t ht))
  change normHsSq s ((x-y)-(z-y)) ≤ 2*normHsSq s (x-y) + 2*normHsSq s (z-y) at e
  rw [show (x-y)-(z-y) = x-z by abel, show z-y = -(y-z) by abel, du_normHsSq_neg] at e
  change normHsSq s (x-z) ≤ 2*normHsSq s (f r-f t) + 2*normHsSq s (y-z)
  simpa only [x,y, ← translate_sub, (translateField_sobolev s (b r) (f r-f t)).2] using e

/-- Integrating a continuous Sobolev-valued curve preserves its spatial order and
gives a strong derivative up to both endpoints. -/
theorem time_integral_contHs {s : ℕ} {T : ℝ} {f : ℝ → Fn D} (hT : 0 ≤ T) (hf : ContHs s f T) :
    let F := fun t k => ∫ u in (0 : ℝ)..t, f u k
    ContHs s F T ∧ HasDerivHs s F f T := by
  intro F
  let v t := liftHs s (f t)
  have hv : ContinuousOn v (Icc 0 T) := (lift_cont_iff hf.1).mp hf
  let g := IccExtend hT ((Icc 0 T).domRestrict v)
  have cg : Continuous g := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp hv)
  have hg t (ht : t ∈ Icc 0 T) : g t = v t := IccExtend_of_mem _ _ ht
  let Z t := ∫ u in (0 : ℝ)..t, g u
  have dZ t : HasDerivAt Z (g t) t := cg.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have coeff t (ht : t ∈ Icc 0 T) (k : Mom D) : Z t k = (weight s k : ℂ)*F t k := by
    let ev := lp.evalCLM ℂ (fun _ : Mom D => ℂ) 2 k
    change ev (∫ u in (0 : ℝ)..t, g u) = (weight s k : ℂ) * ∫ u in (0 : ℝ)..t, f u k
    rw [← ev.intervalIntegral_comp_comm (cg.intervalIntegrable 0 t), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le ht.1] at hr
    have h : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
    rw [hg r h]
    exact lift_apply (hf.1 r h) k
  have mem t (ht : t ∈ Icc 0 T) : MemHs s (F t) := by
    have h := (memℓp_gen_iff (by norm_num)).mp (Z t).prop
    simpa [MemHs, coeff t ht, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, weight_sq, sq_abs] using h
  have eqn t (ht : t ∈ Icc 0 T) : liftHs s (F t) = Z t := by
    apply lp.ext
    funext k
    exact (lift_apply (mem t ht) k).trans (coeff t ht k).symm
  refine ⟨(lift_cont_iff mem).mpr ((show Continuous Z from continuous_iff_continuousAt.mpr
      fun t => (dZ t).continuousAt).continuousOn.congr eqn), hasDerivHs_of_modes mem hf ?_⟩
  intro k t ht
  let ev := (lp.evalCLM ℂ (fun _ : Mom D => ℂ) 2 k).restrictScalars ℝ
  have H := ev.hasFDerivAt.comp_hasDerivAt t (dZ t)
  have wpos : 0 < weight s k := Real.sqrt_pos.mpr (by linarith [pow_nonneg (kSq_nonneg k) s])
  have wn : (weight s k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr wpos.ne'
  have step := (H.hasDerivWithinAt (s := Icc 0 T)).const_mul (weight s k : ℂ)⁻¹
  change HasDerivWithinAt (fun r => (weight s k : ℂ)⁻¹ * Z r k)
    ((weight s k : ℂ)⁻¹ * g t k) (Icc 0 T) t at step
  rw [hg t ht, show v t k = _ from lift_apply (hf.1 t ht) k, inv_mul_cancel_left₀ wn] at step
  exact step.congr (fun r hr => by simp only [coeff r hr k, inv_mul_cancel_left₀ wn])
    (by simp only [coeff t ht k, inv_mul_cancel_left₀ wn])

end DFT.Continuum.Torus.TDDFT.RingCurrent
