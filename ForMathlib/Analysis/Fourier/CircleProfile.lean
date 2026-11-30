/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import ForMathlib.Analysis.Fourier.TorusPrimitive
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Continuous Fourier profiles on the unit circle

Reconstruction commutes with spatial differentiation of absolutely convergent series and with strong time derivatives in H².
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open Complex UnitAddTorus ForMathlib Set MeasureTheory Filter Topology

private abbrev RingFun := C(UnitAddTorus (Fin 1), ℂ)

/-- Covering map from the real line to the unit ring. -/
def coordinate (r : ℝ) : UnitAddTorus (Fin 1) := fun _ => (r : UnitAddCircle)

theorem continuous_coordinate : Continuous coordinate := continuous_pi fun _ => AddCircle.continuous_mk' 1

/-- The real continuous representative used in the position-space gauge phase. -/
noncomputable def realProfile (f : Fn 1) (h : Summable f) : C(UnitAddTorus (Fin 1), ℝ) :=
  ⟨fun x => (contOfCoeff f h x).re, continuous_re.comp (contOfCoeff f h).continuous⟩

/-- A real Fourier field agrees everywhere with its continuous real representative. -/
theorem coe_realProfile {f : Fn 1} (s : Summable f) (r : IsReal f) (x : UnitAddTorus (Fin 1)) :
    ((realProfile f s x : ℝ) : ℂ) = contOfCoeff f s x := by
  let F := contOfCoeff f s
  have hm := summable_sq_of_summable s
  have real := (isReal_iff_ae f hm).mp r
  rw [fnToL2_eq_toLp f s hm] at real
  have h : (fun x => (F x).im) =ᵐ[torusMeasure (Fin 1)] fun _ => 0 := by
    filter_upwards [real, ContinuousMap.coeFn_toLp (p := 2) (μ := torusMeasure (Fin 1)) (𝕜 := ℂ) F]
      with y hy he
    rw [← he]; exact hy
  have he := congrFun (Measure.eq_of_ae_eq h (continuous_im.comp F.continuous) continuous_const) x
  exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr he)

/-- Continuous Fourier representative of a ring H² field. -/
noncomputable def gaugeProfile (f : Fn 1) : C(UnitAddTorus (Fin 1), ℂ) :=
  ∑' k, f k • mFourier k

/-- Fourier reconstruction commutes with subtraction of summable coefficient series. -/
theorem gaugeProfile_sub {f g : Fn 1} (hf : Summable f) (hg : Summable g) :
    gaugeProfile (f-g) = gaugeProfile f - gaugeProfile g := by
  unfold gaugeProfile
  rw [← (summable_smul_mFourier hf).tsum_sub (summable_smul_mFourier hg)]
  apply tsum_congr
  intro k
  exact sub_smul (f k) (g k) (mFourier k)

private theorem profile_sub {f g : Fn 1} (hf : MemHs 2 f) (hg : MemHs 2 g) :
    gaugeProfile (f-g) = gaugeProfile f - gaugeProfile g :=
  gaugeProfile_sub (summable_of_memHs_two (by decide) hf) (summable_of_memHs_two (by decide) hg)

private theorem profile_smul (a : ℝ) {f : Fn 1} (hf : MemHs 2 f) :
    gaugeProfile (a • f) = a • gaugeProfile f := by
  have s := summable_smul_mFourier (summable_of_memHs_two (by decide) hf)
  simpa only [gaugeProfile,Pi.smul_apply,smul_assoc] using s.tsum_const_smul a

private theorem profile_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fn 1, MemHs 2 f →
    ‖gaugeProfile f‖^2 ≤ C * normHsSq 2 f := by
  obtain ⟨C,hC,B⟩ := du_l1_le_H2 (by decide : 1 ≤ 3)
  refine ⟨C,hC,fun f hf => ?_⟩
  obtain ⟨s,b⟩ := B f hf
  have sn : Summable (fun k => ‖f k • (mFourier k : C(UnitAddTorus (Fin 1), ℂ))‖) := by
    simpa only [norm_smul,mFourier_norm,mul_one] using s
  have le := norm_tsum_le_tsum_norm sn
  simp only [norm_smul,mFourier_norm,mul_one] at le
  exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans b

/-- Strong H² continuity implies uniform continuity in space as time varies. -/
theorem gaugeProfile_cont {f : ℝ → Fn 1} {T : ℝ} (hf : ContHs 2 f T) :
    ContinuousOn (fun t => gaugeProfile (f t)) (Icc 0 T) := by
  obtain ⟨C,_,b⟩ := profile_bound
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply (tendsto_sq_zero_iff fun _ => norm_nonneg _).mp
  apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) _
    (by simpa using (hf.2 t ht).const_mul C)
  filter_upwards [self_mem_nhdsWithin] with u hu
  simpa only [profile_sub (hf.1 u hu) (hf.1 t ht)] using b _ ((hf.1 u hu).sub (hf.1 t ht))

/-- The strong time derivative of an H² field also holds in supremum norm,
including at both endpoints of the time interval. -/
theorem gaugeProfile_deriv {f g : ℝ → Fn 1} {T : ℝ} (hf : ContHs 2 f T)
    (hd : HasDerivHs 2 f g T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => gaugeProfile (f r)) (gaugeProfile (g t)) (Icc 0 T) t := by
  obtain ⟨C,_,b⟩ := profile_bound
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply (tendsto_sq_zero_iff fun _ => norm_nonneg _).mp
  apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) _
    (by simpa using (hd.2 t ht).const_mul C)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have diff := (hf.1 u hu.1).sub (hf.1 t ht)
  simpa only [slope_def_module,profile_sub (diff.smul (u-t)⁻¹) (hd.1 t ht),
    profile_smul _ diff,profile_sub (hf.1 u hu.1) (hf.1 t ht)] using
    b _ ((diff.smul (u-t)⁻¹).sub (hd.1 t ht))

private theorem char_lift (k : Mom 1) (r : ℝ) :
    mFourier k (coordinate r) = exp ((kComp k 0*r : ℝ) * I) := by
  change mFourier k (fun _ => (r : UnitAddCircle)) = _
  rw [mFourier_apply_coe k (fun _ => r), Fin.sum_univ_one]
  congr 1
  simp only [kComp, ofReal_mul, ofReal_ofNat, ofReal_intCast]
  ring

theorem lift_deriv {f : Fn 1} (hs : Summable f) (hd : Summable (dx f)) (r : ℝ) :
    HasDerivAt (fun s => contOfCoeff f hs (coordinate s))
      (contOfCoeff (dx f) hd (coordinate r)) r := by
  let g k (s : ℝ) := f k * mFourier k (coordinate s)
  let h k (s : ℝ) := dx f k * mFourier k (coordinate s)
  have deriv k s : HasDerivAt (g k) (h k s) s := by
    simp only [g,h,char_lift]
    have der := ((((hasDerivAt_id s).const_mul (kComp k 0)).ofReal_comp.mul_const I).cexp).const_mul (f k)
    apply der.congr_deriv
    simp only [id_eq, dx, derivativeSymbol, kComp, ofReal_mul, ofReal_ofNat, ofReal_intCast, mul_one]
    ring
  have bound k s : ‖h k s‖ ≤ ‖dx f k‖ := by
    simp only [h, char_lift, norm_mul, norm_exp_ofReal_mul_I, mul_one, le_refl]
  have at_zero : Summable (fun k => g k 0) := by simpa [g,char_lift] using hs
  simpa only [contOfCoeff_apply, g, h] using hasDerivAt_tsum hd.norm deriv bound at_zero r

theorem coeff_deriv_lift (F G : RingFun)
    (h : ∀ s, HasDerivAt (fun t => F (coordinate t)) (G (coordinate s)) s) (k : Mom 1) :
    mFourierCoeff G k = derivativeSymbol k * mFourierCoeff F k := by
  let f s := F (coordinate s)
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  have cd : ContDiff ℝ 1 f := contDiff_one_iff_deriv.mpr
    ⟨fun s => (h s).differentiableAt, by
      change Continuous (deriv (fun s => F (coordinate s)))
      simp_rw [funext fun s => (h s).deriv]
      exact G.continuous.comp continuous_coordinate⟩
  have projection (x : Fin 1 → ℝ) : coordinate (x 0) = torusProj x := by
    ext j
    fin_cases j
    rfl
  have projf : f ∘ P = F ∘ torusProj := funext fun x => congrArg F (projection x)
  have smooth := cd.comp P.contDiff
  have dh : pderiv 0 (F ∘ torusProj) = G ∘ torusProj := by
    funext x
    rw [← projf, pderiv, ((h (x 0)).hasFDerivAt.comp x P.hasFDerivAt).fderiv]
    change ((Pi.single (0 : Fin 1) 1 : Fin 1 → ℝ) 0) • G (coordinate (x 0)) = G (torusProj x)
    simp [projection]
  have e := boxCoeff_pderiv_of_contDiff_one (projf ▸ smooth) 0
    (fun x => congrArg F (torusProj_add_single x 0)) k
  rw [dh] at e
  exact (boxCoeff_comp_torusProj G k).symm.trans (e.trans (congrArg (_ * ·) (boxCoeff_comp_torusProj F k)))

/-- The complex exponential of a spatial Fourier profile, taken in position space. -/
noncomputable def spatialExponential (f : Fn 1) (hs : Summable f) :
    C(UnitAddTorus (Fin 1), ℂ) :=
  ⟨fun y => exp (I * contOfCoeff f hs y),
    continuous_exp.comp (continuous_const.mul (contOfCoeff f hs).continuous)⟩

end DFT.Continuum.Torus.TDDFT.RingCurrent
