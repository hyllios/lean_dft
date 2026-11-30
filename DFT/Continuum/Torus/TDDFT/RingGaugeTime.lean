/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TDDFT.RingTemporalCurrent
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Time differentiation of the periodic gauge phase

A strongly differentiable Sobolev phase gives a differentiable family of
multiplication operators on position-space states. The time derivative recovers
the scalar-potential term that is removed by the change to temporal gauge.
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open Complex ForMathlib UnitAddTorus MeasureTheory Filter Set Topology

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

variable {N : ℕ}

/-- Pull back the one-body phase into every coordinate and sum it with factor i. -/
noncomputable def phaseGenerator (N : ℕ) :
    C(UnitAddTorus (Fin 1), ℂ) →L[ℝ] C(UnitAddTorus (Fin N × Fin 1), ℂ) :=
  I • ∑ r : Fin N, ContinuousMap.compCLM ℝ ℂ ⟨proj r, continuous_proj r⟩

theorem phaseGenerator_apply (F : C(UnitAddTorus (Fin 1), ℂ)) (y : UnitAddTorus (Fin N × Fin 1)) :
    phaseGenerator N F y = I * ∑ r, F (proj r y) := by
  simp [phaseGenerator]

/-- The actual many-body multiplier as an element of the Banach algebra
of continuous functions of all particle positions. -/
noncomputable def gaugeMultiplier (N : ℕ) (f : Fn 1) : C(UnitAddTorus (Fin N × Fin 1), ℂ) :=
  NormedSpace.exp (phaseGenerator N (gaugeProfile f))

theorem gaugeMultiplier_apply {f : Fn 1} (s : Summable f) (rf : IsReal f)
    (y : UnitAddTorus (Fin N × Fin 1)) :
    gaugeMultiplier N f y = phaseMultiplier (realProfile f s) y := by
  have e := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ y)
    (continuous_eval_const y) (phaseGenerator N (gaugeProfile f))
  change gaugeMultiplier N f y = NormedSpace.exp (phaseGenerator N (gaugeProfile f) y) at e
  rw [e,← Complex.exp_eq_exp_ℂ,phaseGenerator_apply]
  change cexp _ = cexp (((∑ r, realProfile f s (proj r y)) : ℝ) * I)
  congr 1
  push_cast
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun r _ => (coe_realProfile s rf _).symm

/-- The temporal derivative of the many-body phase contributes the sum of the
scalar potentials at the particle positions. -/
theorem gaugeMultiplier_deriv {f g : ℝ → Fn 1} {T : ℝ} (hf : ContHs 2 f T)
    (hd : HasDerivHs 2 f g T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => gaugeMultiplier N (f u))
      (gaugeMultiplier N (f t) * phaseGenerator N (gaugeProfile (g t))) (Icc 0 T) t := by
  have dh := (phaseGenerator N).hasFDerivAt.comp_hasDerivWithinAt t (gaugeProfile_deriv hf hd ht)
  unfold gaugeMultiplier
  apply ((hasFDerivAt_exp (𝕂 := ℝ)).comp_hasDerivWithinAt t dh).congr_deriv
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply]
  rfl

/-- A continuous multiplier acts boundedly on the many-body L² space. -/
noncomputable def fieldAction (N : ℕ) :
    C(UnitAddTorus (Fin N × Fin 1), ℂ) →L[ℝ] State N →L[ℝ] State N :=
  ((ContinuousLinearMap.mul ℝ ℂ).holderL (torusMeasure (Fin N × Fin 1)) ⊤ 2 2).comp
    (ContinuousMap.toLp ⊤ (torusMeasure (Fin N × Fin 1)) ℝ)

theorem fieldAction_ae (F : C(UnitAddTorus (Fin N × Fin 1), ℂ)) (ψ : State N) :
    ⇑(fieldAction N F ψ) =ᵐ[torusMeasure (Fin N × Fin 1)] fun y => F y * ψ y := by
  let μ := torusMeasure (Fin N × Fin 1)
  have h := (ContinuousLinearMap.mul ℝ ℂ).coeFn_holder (r := 2) (F.toLp ⊤ μ ℝ) ψ
  filter_upwards [h,ContinuousMap.coeFn_toLp (p := ⊤) (μ := μ) (𝕜 := ℝ) F] with y hy hF
  exact hy.trans (congrArg (· * ψ y) hF)

theorem fieldAction_phase {f : Fn 1} (s : Summable f) (rf : IsReal f) (ψ : State N) :
    fieldAction N (gaugeMultiplier N f) ψ = gaugeState (realProfile f s) ψ := by
  apply Lp.ext
  filter_upwards [fieldAction_ae (gaugeMultiplier N f) ψ,gaugeState_ae (realProfile f s) ψ]
    with y hy hz
  rw [hy,hz,gaugeMultiplier_apply s rf]
  rfl

/-- Product rule in the state norm for the full, time-dependent gauge change. -/
theorem gaugeEvolution_deriv {f g : ℝ → Fn 1} {φ : ℝ → State N} {q : State N} {T t : ℝ}
    (hf : ContHs 2 f T) (hd : HasDerivHs 2 f g T) (ht : t ∈ Icc 0 T)
    (hφ : HasDerivWithinAt φ q (Icc 0 T) t) :
    HasDerivWithinAt (fun u => fieldAction N (gaugeMultiplier N (f u)) (φ u))
      (fieldAction N (gaugeMultiplier N (f t)) q +
        fieldAction N (gaugeMultiplier N (f t) * phaseGenerator N (gaugeProfile (g t))) (φ t))
      (Icc 0 T) t :=
  ContinuousLinearMap.hasDerivWithinAt_of_bilinear (gaugeMultiplier_deriv hf hd ht) hφ

/-- Position-space realization of a square-summable coefficient state. -/
noncomputable def positionState (u : Wf N 1) : State N := by
  classical
  exact if h : MemL2N u then wfToL2 u h else 0

theorem positionState_eq {u : Wf N 1} (h : MemL2N u) : positionState u = wfToL2 u h := by
  simp [positionState,h]

/-- State obtained by restoring the time-dependent spatial phase to the
laboratory solution. -/
noncomputable def temporalState (f : Fn 1) (u : Wf N 1) : State N :=
  fieldAction N (gaugeMultiplier N f) (positionState u)

/-- The laboratory state and its strong derivative transform to a continuously
differentiable temporal-gauge state. The derivative is given in position space. -/
theorem temporalState_time {χ V : ℝ → Fn 1} {u q : ℝ → Wf N 1} {T : ℝ}
    (hχ : ContHs 2 χ T) (dχ : HasDerivHs 2 χ V T) (hV : ContHs 2 V T)
    (hu : ∀ t ∈ Icc 0 T, MemL2N (u t)) (du : HasDerivL2N u q T) (cq : ContL2N q T) :
    ∃ r : ℝ → State N, ContinuousOn r (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s => temporalState (χ s) (u s)) (r t) (Icc 0 T) t ∧
      ∀ᵐ y ∂torusMeasure (Fin N × Fin 1), r t y = gaugeMultiplier N (χ t) y *
        (positionState (q t) y + (I * ∑ j, gaugeProfile (V t) (proj j y)) * positionState (u t) y) := by
  have coeff {z : Wf N 1} (hz : MemL2N z) : toWf (positionState z) = z := by
    rw [positionState_eq hz,toWf_wfToL2]
  have dp : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => positionState (u s))
      (positionState (q t)) (Icc 0 T) t := by
    apply (hasDerivL2N_iff _ _ _).mp
    refine ⟨fun _ _ => memL2N_toWf _,fun t ht => (du.2 t ht).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [coeff (hu s hs.1),coeff (hu t ht),coeff (du.1 t ht)]
  have cp : ContinuousOn (fun s => positionState (q s)) (Icc 0 T) := by
    apply (contL2N_iff _ _).mp
    refine ⟨fun _ _ => memL2N_toWf _,fun t ht => (cq.2 t ht).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [coeff (cq.1 s hs),coeff (cq.1 t ht)]
  let E t := gaugeMultiplier N (χ t)
  let D t := phaseGenerator N (gaugeProfile (V t))
  let r t := fieldAction N (E t) (positionState (q t)) +
    fieldAction N (E t * D t) (positionState (u t))
  have ce : ContinuousOn E (Icc 0 T) := fun t ht =>
    (gaugeMultiplier_deriv (N := N) hχ dχ ht).continuousWithinAt
  have cd : ContinuousOn D (Icc 0 T) :=
    (phaseGenerator N).continuous.comp_continuousOn (gaugeProfile_cont hV)
  have cu : ContinuousOn (fun t => positionState (u t)) (Icc 0 T) := fun t ht =>
    (dp t ht).continuousWithinAt
  refine ⟨r,((fieldAction N).continuous.comp_continuousOn ce |>.clm_apply cp).add
    ((fieldAction N).continuous.comp_continuousOn (ce.mul cd) |>.clm_apply cu),?_⟩
  intro t ht
  refine ⟨gaugeEvolution_deriv hχ dχ ht (dp t ht),?_⟩
  filter_upwards [Lp.coeFn_add (fieldAction N (E t) (positionState (q t)))
    (fieldAction N (E t * D t) (positionState (u t))),fieldAction_ae (E t) (positionState (q t)),
    fieldAction_ae (E t * D t) (positionState (u t))] with y hy hq hu'
  dsimp only [r]
  rw [hy,Pi.add_apply,hq,hu',ContinuousMap.mul_apply]
  change E t y * _ + E t y * phaseGenerator N (gaugeProfile (V t)) y * _ = E t y * _
  rw [phaseGenerator_apply]
  ring

end DFT.Continuum.Torus.TDDFT.RingCurrent
