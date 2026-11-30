/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TDDFT.RingGaugeTime

/-!
# Strong spatial regularity of the evolving one-body phase

In one dimension, H¹ embeds into continuous functions. This makes the first
spatial derivative of the phase exponential continuous in the supremum norm.
Its Fourier product rule then gives strong H² continuity of the exponential.
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open Complex ForMathlib UnitAddTorus MeasureTheory Filter Set Topology

private theorem profile_bound_one : ∃ C : ℝ, ∀ f : Fn 1, MemHs 1 f →
    ‖gaugeProfile f‖^2 ≤ C * normHsSq 1 f := by
  let w (k : Mom 1) := 1 + kSq k
  have pos k : 0 < w k := bracket_pos k
  have sw : Summable fun k => (w k)⁻¹ := by
    simpa only [w,Real.rpow_neg_one] using summable_bracket_rpow_neg (D := 1) (σ := 1) (by norm_num)
  refine ⟨∑' k, (w k)⁻¹,fun f hf => ?_⟩
  have s1 : Summable fun k => (1 / √(w k))^2 := sw.congr fun k => by
    rw [div_pow,Real.sq_sqrt (pos k).le,one_pow,one_div]
  have s2 : Summable fun k => (√(w k)*‖f k‖)^2 := hf.congr fun k => by
    simp only [mul_pow,Real.sq_sqrt (pos k).le,w,pow_one]
  have cs := (ForMathlib.summable_mul_and_tsum_mul_sq_le (f := fun k => 1 / √(w k))
    (g := fun k => √(w k)*‖f k‖) (fun k => by positivity) (fun k => by positivity) s1 s2).2
  have cancel k : 1 / √(w k) * (√(w k)*‖f k‖) = ‖f k‖ := by
    field_simp [(Real.sqrt_pos.mpr (pos k)).ne']
  simp only [cancel] at cs
  have ea k : (1 / √(w k))^2 = (w k)⁻¹ := by rw [div_pow,Real.sq_sqrt (pos k).le,one_pow,one_div]
  have eb k : (√(w k)*‖f k‖)^2 = (1+kSq k^1)*‖f k‖^2 := by
    rw [mul_pow,Real.sq_sqrt (pos k).le,pow_one]
  rw [tsum_congr ea,tsum_congr eb] at cs
  have le : ‖gaugeProfile f‖ ≤ ∑' k, ‖f k‖ :=
    (gaugeProfile f).norm_le (tsum_nonneg fun _ => norm_nonneg _) |>.mpr
      (ke_norm_contOfCoeff_le (summable_norm_H1 hf).of_norm)
  exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans cs

theorem gaugeProfile_cont_one {f : ℝ → Fn 1} {T : ℝ} (hf : ContHs 1 f T) :
    ContinuousOn (fun t => gaugeProfile (f t)) (Icc 0 T) := by
  obtain ⟨C,b⟩ := profile_bound_one
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply (tendsto_sq_zero_iff fun _ => norm_nonneg _).mp
  apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) _
    (by simpa using (hf.2 t ht).const_mul C)
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [← gaugeProfile_sub (summable_norm_H1 (hf.1 u hu)).of_norm (summable_norm_H1 (hf.1 t ht)).of_norm]
  exact b _ ((hf.1 u hu).sub (hf.1 t ht))

private theorem product_time {f g : ℝ → Fn 1} {T : ℝ} (hf : ContHs 1 f T) (hg : ContHs 1 g T) :
    ContHs 1 (fun t => product (f t) (g t)) T := by
  obtain ⟨C,hC,est⟩ := product_bound
  obtain ⟨B,hB⟩ := hf.bdd
  refine ⟨fun t ht => (est _ _ (hf.1 t ht) (hg.1 t ht)).1,?_⟩
  intro t ht
  have l := ((hg.2 t ht).const_mul (C*B)).const_mul 2
  have m := (((hf.2 t ht).const_mul C).mul_const (normHsSq 1 (g t))).const_mul 2
  apply squeeze_zero' (Eventually.of_forall fun _ => nx_normHsSq_nonneg _ _) _
    (by simpa using l.add m)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have u1 := hf.1 u hu
  have t1 := hf.1 t ht
  have ug := hg.1 u hu
  have tg := hg.1 t ht
  have sg := (summable_norm_H1 u1).of_norm
  have st := (summable_norm_H1 t1).of_norm
  have p := est _ _ u1 (ug.sub tg)
  have q := est _ _ (t1.sub u1) tg
  have split : product (f u) (g u) - product (f t) (g t) =
      product (f u) (g u-g t) - product (f t-f u) (g t) := by
    rw [product_sub sg ug.memL2 tg.memL2,product_sub_left st sg tg.memL2]
    abel
  rw [split]
  have h := du_normHsSq_sub_le p.1 q.1
  have rev : normHsSq 1 (f t-f u) = normHsSq 1 (f u-f t) := by
    rw [← neg_sub (f t) (f u),du_normHsSq_neg]
  have p' := p.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB u hu).2 hC)
    (nx_normHsSq_nonneg _ _))
  have q' := q.2
  rw [rev] at q'
  linarith

/-- One-body position-space exponential, defined for a time-dependent phase
without a time-dependent proof argument. -/
noncomputable def oneBodyPhase (f : Fn 1) : C(UnitAddTorus (Fin 1), ℂ) :=
  NormedSpace.exp (I • gaugeProfile f)

theorem oneBodyPhase_eq {f : Fn 1} (s : Summable f) : oneBodyPhase f = spatialExponential f s := by
  ext x
  exact (NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
    (continuous_eval_const x) (I • gaugeProfile f)).trans
    (congrFun Complex.exp_eq_exp_ℂ _).symm

private theorem coeff_l2_cont {F : ℝ → C(UnitAddTorus (Fin 1), ℂ)} {T : ℝ}
    (cF : ContinuousOn F (Icc 0 T)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Tendsto (fun s => normL2Sq (mFourierCoeff (F s) - mFourierCoeff (F t))) (𝓝[Icc 0 T] t) (𝓝 0) := by
  let L := ContinuousMap.toLp 2 (torusMeasure (Fin 1)) ℂ (E := ℂ)
  have lim := (tendsto_iff_norm_sub_tendsto_zero.mp
    ((L.continuous.comp_continuousOn cF) t ht)).pow 2
  simp only [zero_pow (by decide : 2 ≠ 0)] at lim
  apply lim.congr
  intro u
  change ‖L (F u) - L (F t)‖^2 = _
  rw [norm_sq_eq_tsum]
  apply tsum_congr
  intro k
  have e : mFourierCoeff (L (F u) - L (F t)) k =
      mFourierCoeff (F u) k - mFourierCoeff (F t) k := by
    rw [← torusBasis_repr (L (F u)-L (F t)) k]
    simp only [map_sub,lp.coeFn_sub,Pi.sub_apply,torusBasis_repr]
    exact congrArg₂ (· - ·) (mFourierCoeff_toLp (F u) k) (mFourierCoeff_toLp (F t) k)
  exact congrArg (fun z : ℂ => ‖z‖^2) e

/-- The exponential of a time-continuous H² phase is itself continuous in H². -/
theorem exponential_contHs {f : ℝ → Fn 1} {T : ℝ} (hf : ContHs 2 f T) :
    ContHs 2 (fun t => mFourierCoeff (oneBodyPhase (f t))) T := by
  let F t := oneBodyPhase (f t)
  let E t := mFourierCoeff (F t)
  let d t := dx (f t)
  let D t : C(UnitAddTorus (Fin 1), ℂ) := I • (gaugeProfile (d t) * F t)
  have cF : ContinuousOn F (Icc 0 T) :=
    (continuous_iff_continuousAt.mpr fun _ => (hasFDerivAt_exp (𝕂 := ℝ)).continuousAt).comp_continuousOn ((gaugeProfile_cont hf).const_smul I)
  have cd := contHs_dx hf
  have cD : ContinuousOn D (Icc 0 T) := ((gaugeProfile_cont_one cd).mul cF).const_smul I
  have rule t (ht : t ∈ Icc 0 T) : dx (E t) = I • product (d t) (E t) ∧ MemHs 2 (E t) := by
    have eqn := exponential_dx (hf.1 t ht)
    simpa only [E,F,oneBodyPhase_eq (summable_norm_H1 (memHs_mono (by decide : 1 ≤ 2)
      (hf.1 t ht))).of_norm] using eqn
  have grad t (ht : t ∈ Icc 0 T) : dx (E t) = mFourierCoeff (D t) := by
    rw [(rule t ht).1,product_continuous (summable_norm_H1 (cd.1 t ht)).of_norm (F t)]
    funext k
    exact (mFourierCoeff_const_mul' I (gaugeProfile (d t) * F t) k).symm
  have c1 : ContHs 1 E T := by
    refine ⟨fun t ht => memHs_mono (by decide) (rule t ht).2,?_⟩
    intro t ht
    have lim := (coeff_l2_cont cF t ht).add (coeff_l2_cont cD t ht)
    rw [zero_add] at lim
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    let z := E u-E t
    have hz := ((rule u hu).2.sub (rule t ht).2)
    have hdz := (dx_bound 1 hz).1
    rw [← grad u hu,← grad t ht,← dx_sub]
    change normL2Sq z + normL2Sq (dx z) = normHsSq 1 z
    rw [normL2Sq,normL2Sq,← hz.memL2.tsum_add hdz.memL2]
    apply tsum_congr
    intro k
    simp only [dx,norm_mul,mul_pow,symbol_norm_sq,pow_one,add_mul,one_mul]
    rfl
  have cp := product_time cd c1
  have cgrad : ContHs 1 (fun t => dx (E t)) T := by
    refine ⟨fun t ht => (dx_bound 1 (rule t ht).2).1,fun t ht => (cp.2 t ht).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [(rule u hu).1,(rule t ht).1,← smul_sub]
    simp only [normHsSq,Pi.smul_apply,smul_eq_mul,norm_mul,norm_I,one_mul,d]
  refine ⟨fun t ht => (rule t ht).2,?_⟩
  intro t ht
  apply squeeze_zero' (Eventually.of_forall fun _ => nx_normHsSq_nonneg _ _) _
    (by simpa using (coeff_l2_cont cF t ht).add (cgrad.2 t ht))
  filter_upwards [self_mem_nhdsWithin] with u hu
  let z := E u-E t
  rw [← dx_sub]
  change normHsSq 2 z ≤ normL2Sq z + normHsSq 1 (dx z)
  have hz := (rule u hu).2.sub (rule t ht).2
  have hd := (dx_bound 1 hz).1
  unfold normL2Sq normHsSq
  rw [← hz.memL2.tsum_add hd]
  apply hz.tsum_le_tsum _ (hz.memL2.add hd)
  intro k
  simp only [Pi.add_apply,dx,norm_mul,mul_pow,symbol_norm_sq,pow_one]
  nlinarith only [mul_nonneg (kSq_nonneg k) (sq_nonneg ‖z k‖)]

end DFT.Continuum.Torus.TDDFT.RingCurrent
