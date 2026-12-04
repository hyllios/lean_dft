/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import QM.ManyBody.Torus.Ring.GaugeDomain
import DFT.Continuum.Torus.TimeDependent.Current.Ring.TemporalEquation

/-!
# Returning an arbitrary temporal solution to the uniform gauge

The inverse phase acts on every strong representing trajectory. Its time derivative
recovers the scalar potential and its spatial derivative removes the periodic
part of the vector potential from the kinetic operator.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex ForMathlib UnitAddTorus MeasureTheory Filter Set

variable {N : ℕ} [NeZero N]

private theorem position_toWf (ψ : State N) : positionState (toWf ψ) = ψ := by
  rw [positionState_eq (memL2N_toWf ψ),wfToL2_toWf']

/-- Multiplying first by the inverse phase and then by the original phase
recovers the given physical state exactly in L². -/
theorem temporalState_inverse {f : Fn 1} (hf : MemHs 2 f) (rf : IsReal f) (ψ : State N) :
    temporalState f (toWf (temporalState (-f) (toWf ψ))) = ψ := by
  let s := summable_of_memHs_two (by decide : 1 ≤ 3) hf
  simp only [temporalState,position_toWf]
  rw [fieldAction_phase (f := f) s rf,fieldAction_phase (f := -f) s.neg rf.neg,
    realProfile_neg s,gaugeState_add,add_neg_cancel,gaugeState_zero]

/-- A strong temporal-gauge solution gives a strong solution of the laboratory
equation in the uniform vector gauge. The only inputs concerning the field are
its decomposition and the time derivative of its periodic phase. -/
theorem StrongSolution.uniform_equation {w : UnitAddTorus (Fin 1) → ℂ} (hw : PosVee w)
    {ψ₀ : State N} {ψ : ℝ → State N} {A : ℝ → Field} {T : ℝ} (hT : 0 < T)
    (hs : StrongSolution w A ψ₀ T ψ) {f V : ℝ → Fn 1} {a : ℝ → ℝ}
    (cf : ContHs 2 f T) (df : HasDerivHs 2 f V T) (cv : ContHs 2 V T)
    (rf : ∀ t ∈ Icc 0 T, IsReal (f t))
    (form : ∀ t ∈ Icc 0 T, mFourierCoeff (A t) = a t • uniformMode + dx (f t)) :
    let u t := toWf (temporalState (-(f t)) (toWf (ψ t)))
    ContHsN 2 u T ∧ ∃ p : ℝ → Wf N 1, HasDerivL2N u p T ∧ ContL2N p T ∧
      ∀ t ∈ Icc 0 T, ∀ k, I*p t k = hamAct (mFourierCoeff w) (V t) (u t) k +
        ((-2*a t*kComp (totalMom k) 0 + N*(a t)^2 : ℝ) : ℂ)*u t k := by
  intro u
  obtain ⟨domain,_,q,dq,cq,ham⟩ := hs
  have nr t (ht : t ∈ Icc 0 T) : IsReal (-(f t)) := fun k => by
    simp [Pi.neg_apply,rf t ht k]
  have negD : HasDerivHs 2 (fun t => -(f t)) (fun t => -(V t)) T :=
    hasDerivHs_of_modes (contHs_neg cf).1 (contHs_neg cv) (fun k t ht =>
      (hasDerivWithinAt_coeff df cf.1 k t ht).neg)
  have dom := temporalState_domain (contHs_neg cf) nr domain
  obtain ⟨p,cp,dp⟩ := temporalState_time (contHs_neg cf) negD (contHs_neg cv)
    (fun t _ => memL2N_toWf (ψ t)) ((hasDerivL2N_iff ψ q T).mpr dq) ((contL2N_iff q T).mpr cq)
  let v t := temporalState (-(f t)) (toWf (ψ t))
  have dv : HasDerivL2N u (fun t => toWf (p t)) T :=
    (hasDerivL2N_iff v p T).mpr (fun t ht => (dp t ht).1)
  have cp' := (contL2N_iff p T).mpr cp
  obtain ⟨r,_,restore⟩ := temporalState_time cf df cv (fun t _ => memL2N_toWf (v t)) dv cp'
  have ret t (ht : t ∈ Icc 0 T) : temporalState (f t) (u t) = ψ t :=
    temporalState_inverse (cf.1 t ht) (rf t ht) _
  refine ⟨dom,fun t => toWf (p t),dv,cp',?_⟩
  intro t ht
  have rr := ((restore t ht).1.congr (fun s h => (ret s h).symm) (ret t ht).symm)
  have deriv : r t = q t := (uniqueDiffOn_Icc hT t ht).eq_deriv _ rr (dq t ht)
  obtain ⟨db,g,gg,hb,hg,hgg,law⟩ := temporal_equation_iff_at hw (cf.1 t ht) (rf t ht)
    (cv.1 t ht) (form t ht) (dom.1 t ht) (memL2N_toWf (p t)) (restore t ht).2
  obtain ⟨b,z,zz,db',dz,dzz,eqn⟩ := ham t ht
  rw [ret t ht] at hg hgg law
  apply law.mpr
  rw [deriv,hb.unique db',show g = z from funext (fun j => (hg j).unique (dz j)),
    show gg = zz from funext (fun j => (hgg j).unique (dzz j))]
  exact eqn

/-- Extract the entire paramagnetic current, including its zero Fourier mode,
from a measured physical current in a uniform vector potential. -/
theorem HasCurrent.uniform_coeff {φ : State N} {J : Field} {a : ℝ}
    (hj : HasCurrent φ (constantField a) J) :
    paramagnetic (toWf φ) = mFourierCoeff J + (2*a) • density (toWf φ) := by
  obtain ⟨g,hg,jg⟩ := hj
  let p x : ℂ := currentFn φ (fun _ => ⇑g) 0 x
  let n x : ℂ := densityFn φ x
  have ac : ⇑(constantField a) =ᵐ[torusMeasure (Fin 1)] fun _ => (a : ℂ) :=
    ContinuousMap.coeFn_toLp ..
  have law : p =ᵐ[torusMeasure (Fin 1)] fun x => J x + (2*(a : ℂ))*n x := by
    filter_upwards [jg,ac] with x hx ha
    change J x = p x - 2 * n x * constantField a x at hx
    rw [ha] at hx
    linear_combination -hx
  have der (b : Fin 1) : HasWeakDerivMulti (Pi.single (0,b) 1) φ g := by fin_cases b; exact hg
  funext k
  have jp := paramagnetic_position (memL2N_toWf φ) (fun _ => g) (by rwa [wfToL2_toWf']) k
  have dn := mFourierCoeff_densityFn (toWf φ) (memL2N_toWf φ) k
  rw [wfToL2_toWf'] at jp dn
  change mFourierCoeff p k = paramagnetic (toWf φ) k at jp
  change mFourierCoeff n k = density (toWf φ) k at dn
  have hi : Integrable n (torusMeasure (Fin 1)) := (integrable_densityFn φ).ofReal
  rw [← jp,mFourierCoeff_congr_ae law,mFourierCoeff_add_of_integrable
    (integrable_torusL2 J) (hi.const_mul _),mFourierCoeff_const_mul',dn]
  simp [Complex.real_smul]

/-- Removing the periodic phase from a representing state preserves the physical
current while changing the paramagnetic current by the density times the field shift. -/
theorem HasCurrent.inverse_uniform {ψ : State N} {A J : Field} {a : ℝ} {f : Fn 1}
    (hj : HasCurrent ψ A J) (hf : MemHs 2 f) (rf : IsReal f)
    (form : mFourierCoeff A = a • uniformMode + dx f) :
    let u := toWf (temporalState (-f) (toWf ψ))
    paramagnetic u = mFourierCoeff J + (2*a) • density u := by
  intro u
  let s := summable_of_memHs_two (by decide : 1 ≤ 3) hf
  let sd := (summable_norm_H1 (dx_bound 1 hf).1).of_norm
  let χ := realProfile f s
  let β := realProfile (dx f) sd
  have h z : HasDerivAt (fun x => χ (coordinate x)) (β (coordinate z)) z :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt z (lift_deriv s sd z)
  have ac : ⇑(constantField a) =ᵐ[torusMeasure (Fin 1)] fun _ => (a : ℂ) :=
    ContinuousMap.coeFn_toLp ..
  have shift : HasCurrent (gaugeState (-χ) ψ) (constantField a) J := by
    apply hj.gauge (-χ) (-β) (fun z => (h z).neg)
    filter_upwards [temporal_field_profile hf form,ac] with x hx ha
    change constantField a x = A x + ((-β x : ℝ) : ℂ)
    rw [hx,ha,ofReal_neg,show (β x : ℂ) = contOfCoeff (dx f) sd x from coe_realProfile sd (dx_real rf) x]
    ring
  change paramagnetic (toWf (temporalState (-f) (toWf ψ))) = _
  have eqn : temporalState (-f) (toWf ψ) = gaugeState (-χ) ψ := by
    rw [temporalState,position_toWf,fieldAction_phase (f := -f) s.neg rf.neg,realProfile_neg]
  simpa only [u,eqn] using shift.uniform_coeff

end DFT.Continuum.Torus.TimeDependent.Current.Ring
