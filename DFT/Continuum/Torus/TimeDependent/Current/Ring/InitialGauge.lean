/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.GaugeCurrent
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.GaugeField
import ForMathlib.Analysis.Fourier.CircleExponential

/-!
# The initial state in the uniform vector gauge

The negative primitive of the nonconstant part of the unique initial vector
potential removes its spatial variation. Density and physical current stay fixed.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex ForMathlib UnitAddTorus MeasureTheory Filter Set

/-- The sign convention for the initial transformation from A₀ to its spatial average. -/
noncomputable def initialPhase (f : Fn 1) (hf : MemHs 2 f) : C(UnitAddTorus (Fin 1), ℝ) :=
  -realProfile (primitive f) (summable_norm_H1 (memHs_mono (by decide) (primitive_bound hf).1)).of_norm

private theorem continuous_primitive_dx {f : Fn 1} (s : Summable f) (sd : Summable (dx (primitive f)))
    (x : UnitAddTorus (Fin 1)) : contOfCoeff (dx (primitive f)) sd x = contOfCoeff f s x - f 0 := by
  classical
  let g (k : Mom 1) := f k * mFourier k x
  have hg : Summable g := ((summable_smul_mFourier s).hasSum.mapL
    (ContinuousMap.evalCLM (R := ℂ) (M := ℂ) x)).summable
  rw [contOfCoeff_apply, contOfCoeff_apply]
  have e : (fun k => dx (primitive f) k * mFourier k x) = fun k => g k -
      (if k = 0 then f 0 else 0) := by
    funext k
    by_cases hk : k = 0 <;> simp [dx, derivative_primitive, hk, g, mFourier_zero]
  have sg : Summable (fun k : Mom 1 => if k = 0 then f 0 else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by
      intro k hk
      simp only [Finset.mem_singleton] at hk
      simp [hk])
  rw [e, hg.tsum_sub sg]
  simp [g]

theorem initialPhase_derivative {f : Fn 1} (hf : MemHs 2 f) :
    let s := (summable_norm_H1 (memHs_mono (by decide : 1 ≤ 2) hf)).of_norm
    ∀ t, HasDerivAt (fun z => initialPhase f hf (coordinate z))
      ((f 0).re - realProfile f s (coordinate t)) t := by
  intro s t
  have hp := (primitive_bound hf).1
  let sp := (summable_norm_H1 (memHs_mono (by decide : 1 ≤ 3) hp)).of_norm
  let sd := (summable_norm_H1 (memHs_mono (by decide : 1 ≤ 2) (dx_bound 2 hp).1)).of_norm
  have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (lift_deriv sp sd t)).neg
  apply h.congr_deriv
  change -(contOfCoeff (dx (primitive f)) sd (coordinate t)).re = _
  rw [continuous_primitive_dx s sd]
  simp [realProfile]

/-- A constant field in the position L² space. -/
noncomputable def constantField (a : ℝ) : Field :=
  (ContinuousMap.const (UnitAddTorus (Fin 1)) (a : ℂ)).toLp 2 (torusMeasure (Fin 1)) ℂ

private theorem const_ae (a : ℝ) : ⇑(constantField a) =ᵐ[torusMeasure (Fin 1)] fun _ => (a : ℂ) :=
  ContinuousMap.coeFn_toLp ..

/-- The original data fix the state, its density and its paramagnetic current
in the uniform gauge by an explicit periodic phase. -/
theorem Data.initial_uniform_current {N : ℕ} [NeZero N] {fermionic : Bool} {ψ₀ : State N}
    {J n n' n'' : ℝ → Field} {T c : ℝ} (hd : Data fermionic ψ₀ J n n' n'' T c) :
    ∃ A : Field, ∃ hA : MemHs 2 (mFourierCoeff A), IsReal (mFourierCoeff A) ∧
      HasCurrent ψ₀ A (J 0) ∧
      let φ := gaugeState (initialPhase (mFourierCoeff A) hA) ψ₀
      let a := (mFourierCoeff A 0).re
      ‖φ‖ = 1 ∧ IsSymm fermionic (toWf φ) ∧ HasCurrent φ (constantField a) (J 0) ∧
        density (toWf φ) = mFourierCoeff (n 0) ∧
        paramagnetic (toWf φ) = mFourierCoeff (J 0) + (2*a) • mFourierCoeff (n 0) := by
  obtain ⟨A,hA,ra,cur,_⟩ := hd.initial_field
  let f := mFourierCoeff A
  let a := (f 0).re
  let s := (summable_norm_H1 (memHs_mono (by decide : 1 ≤ 2) hA)).of_norm
  let χ := initialPhase f hA
  let β := ContinuousMap.const (UnitAddTorus (Fin 1)) a - realProfile f s
  let φ := gaugeState χ ψ₀
  have repr : ⇑A =ᵐ[torusMeasure (Fin 1)] contOfCoeff f s := by
    have e := (fnToL2_mFourierCoeff A hA.memL2).symm.trans (fnToL2_eq_toLp f s hA.memL2)
    exact (EventuallyEq.of_eq (congrArg (fun z : Field => (z : _ → ℂ)) e)).trans
      (ContinuousMap.coeFn_toLp (p := 2) (μ := torusMeasure (Fin 1)) (𝕜 := ℂ) _)
  have shift : HasCurrent φ (constantField a) (J 0) := by
    apply cur.gauge χ β (initialPhase_derivative hA)
    filter_upwards [repr, (forall_mFourierCoeff_neg_iff_ae_im A).mp ra, const_ae a] with x he hr ha
    change constantField a x = A x + ((a - (contOfCoeff f s x).re : ℝ) : ℂ)
    rw [ha, ← he, ofReal_sub]
    linear_combination Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hr)
  have dens : (fun x => (densityFn φ x : ℂ)) =ᵐ[torusMeasure (Fin 1)] n 0 := by
    filter_upwards [gaugeState_density χ ψ₀, hd.init_density] with x he hx
    exact (congrArg Complex.ofReal he).trans hx.symm
  have sy := (isSymm_iff fermionic (toWf ψ₀) (memL2N_toWf ψ₀)).mpr
    (by rw [wfToL2_toWf']; exact hd.symm)
  refine ⟨A,hA,ra,cur,(gaugeState_norm χ ψ₀).trans hd.normalized,
    gaugeState_exchange χ ψ₀ sy,shift,?_,?_⟩
  · apply (density_eq_iff_ae _ (memL2N_toWf φ) _ (summable_sq_mFourierCoeff (n 0))).mpr
    rw [wfToL2_toWf']
    exact dens.trans (EventuallyEq.of_eq (congrArg (fun z : Field => (z : _ → ℂ))
      (fnToL2_mFourierCoeff (n 0) (summable_sq_mFourierCoeff (n 0))).symm))
  · obtain ⟨g,hg,jg⟩ := shift
    let p x : ℂ := currentFn φ (fun _ => ⇑g) 0 x
    have law : p =ᵐ[torusMeasure (Fin 1)] fun x => J 0 x + (2*(a : ℂ))*n 0 x := by
      filter_upwards [jg, dens, const_ae a] with x h₁ h₂ h₃
      change J 0 x = p x - 2 * (densityFn φ x : ℂ) * constantField a x at h₁
      rw [h₂,h₃] at h₁
      linear_combination -h₁
    have der (b : Fin 1) : HasWeakDerivMulti (Pi.single (0,b) 1) φ g := by fin_cases b; exact hg
    funext k
    have momentumEq := paramagnetic_position (memL2N_toWf φ) (fun _ => g) (by rwa [wfToL2_toWf']) k
    rw [wfToL2_toWf'] at momentumEq
    change mFourierCoeff p k = paramagnetic (toWf φ) k at momentumEq
    rw [← momentumEq, mFourierCoeff_congr_ae law, mFourierCoeff_add_of_integrable
      (integrable_torusL2 (J 0)) ((integrable_torusL2 (n 0)).const_mul _), mFourierCoeff_const_mul']
    simp [Complex.real_smul,a,f]

end DFT.Continuum.Torus.TimeDependent.Current.Ring
