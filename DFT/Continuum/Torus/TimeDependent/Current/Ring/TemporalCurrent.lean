/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.CompatibleState

/-!
# The prescribed observables in temporal gauge

Fourier reconstruction identifies the full position-space current of the
uniform-vector solution. Restoring the periodic phase shifts the vector field
by the same gradient and recovers the original physical initial state.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex ForMathlib UnitAddTorus MeasureTheory Filter Set

variable {N : ℕ} [NeZero N]

/-- Fourier identities for the uniform-gauge observables imply the measured
position-space density and physical current, including its constant mode. -/
theorem uniform_current_of_coeff {φ : Wf N 1} (hφ : MemHsN 2 φ) {n J : Field} {a : ℝ}
    (hn : density φ = mFourierCoeff n)
    (hj : paramagnetic φ - (2*a) • density φ = mFourierCoeff J) :
    let ψ := wfToL2 φ hφ.memL2N
    (fun x => (densityFn ψ x : ℂ)) =ᵐ[torusMeasure (Fin 1)] n ∧
      HasCurrent ψ (constantField a) J := by
  intro ψ
  have d := (density_eq_iff_ae φ hφ.memL2N _ (summable_sq_mFourierCoeff n)).mp hn
  rw [fnToL2_mFourierCoeff n (summable_sq_mFourierCoeff n)] at d
  have ws := (memHsN_iff_memWs 2 φ hφ.memL2N).mp hφ
  choose g hg using fun b : Fin 1 => ws (Pi.single (0,b) 1) (by simp)
  let p x : ℂ := currentFn ψ (fun b => g b) 0 x
  have hi : Integrable p (torusMeasure (Fin 1)) := (integrable_currentFn ψ g 0).ofReal
  have same : p =ᵐ[torusMeasure (Fin 1)] fun x => J x + (2*(a : ℂ))*n x := by
    apply ae_eq_of_mFourierCoeff_eq hi ((integrable_torusL2 J).add ((integrable_torusL2 n).const_mul _))
    intro k
    change mFourierCoeff p k = mFourierCoeff (fun x => J x + (2*(a : ℂ))*n x) k
    rw [mFourierCoeff_add_of_integrable (integrable_torusL2 J) ((integrable_torusL2 n).const_mul _),
      mFourierCoeff_const_mul']
    have h := congrFun hj k
    rw [hn] at h
    simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_ofNat] at h
    change mFourierCoeff (fun x => (currentFn ψ (fun b => g b) 0 x : ℂ)) k = _
    rw [paramagnetic_position hφ.memL2N g hg]
    linear_combination h
  refine ⟨d,g 0,hg 0,?_⟩
  have ac : ⇑(constantField a) =ᵐ[torusMeasure (Fin 1)] fun _ => (a : ℂ) := ContinuousMap.coeFn_toLp ..
  filter_upwards [d,same,ac] with x hρ hp ha
  have hfun : (fun b : Fin 1 => ⇑(g b)) = (fun _ => ⇑(g 0)) := by
    funext b; rw [Subsingleton.elim b 0]
  change (currentFn ψ (fun b => g b) 0 x : ℂ) = _ at hp
  rw [hfun] at hp
  change J x = _ - 2 * (densityFn ψ x : ℂ) * constantField a x
  rw [hp,ha,show (densityFn ψ x : ℂ) = n x from hρ]
  ring

/-- The constant mode and the phase gradient reconstruct the physical vector
field in position space almost everywhere. -/
theorem temporal_field_profile {A : Field} {a : ℝ} {f : Fn 1} (hf : MemHs 2 f)
    (hA : mFourierCoeff A = a • uniformMode + dx f) :
    let sd := (summable_norm_H1 (dx_bound 1 hf).1).of_norm
    ⇑A =ᵐ[torusMeasure (Fin 1)] fun x => (a : ℂ) + contOfCoeff (dx f) sd x := by
  intro sd
  let u : Fn 1 := a • uniformMode
  have su : Summable u := (summable_norm_H1 ((uniformMode_mem 1).smul a)).of_norm
  let U := contOfCoeff u su
  let D := contOfCoeff (dx f) sd
  have hU (x) : U x = (a : ℂ) := by
    simp [U,contOfCoeff_apply,u,uniformMode,Complex.real_smul,ite_mul,mFourier_zero]
  have rep : ⇑A =ᵐ[torusMeasure (Fin 1)] fun x => U x + D x := by
    apply ae_eq_of_mFourierCoeff_eq (integrable_torusL2 A)
      (U.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        |>.add (D.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
    intro k
    change mFourierCoeff A k = mFourierCoeff (fun x => U x + D x) k
    rw [mFourierCoeff_add_of_integrable
      (U.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (D.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact (congrFun hA k).trans (congrArg₂ (· + ·)
      (mFourierCoeff_contOfCoeff u su k).symm (mFourierCoeff_contOfCoeff (dx f) sd k).symm)
  filter_upwards [rep] with x hx
  rw [hx,hU]

/-- A periodic H² phase converts the uniform vector potential into the
reconstructed position-space field while preserving the complete current. -/
theorem temporal_current_of_uniform {ψ : State N} {A J : Field} {a : ℝ} {f : Fn 1}
    (hf : MemHs 2 f) (rf : IsReal f) (hA : mFourierCoeff A = a • uniformMode + dx f)
    (hj : HasCurrent ψ (constantField a) J) :
    HasCurrent (gaugeState (realProfile f (summable_norm_H1 (memHs_mono (by decide) hf)).of_norm) ψ) A J := by
  let s := (summable_norm_H1 (memHs_mono (by decide : 1 ≤ 2) hf)).of_norm
  let sd := (summable_norm_H1 (dx_bound 1 hf).1).of_norm
  let β := realProfile (dx f) sd
  apply hj.gauge (realProfile f s) β (fun z => Complex.reCLM.hasFDerivAt.comp_hasDerivAt z
    (lift_deriv s sd z))
  have ac : ⇑(constantField a) =ᵐ[torusMeasure (Fin 1)] fun _ => (a : ℂ) := ContinuousMap.coeFn_toLp ..
  filter_upwards [temporal_field_profile hf hA,ac] with x hx ha
  rw [hx,ha,coe_realProfile sd (dx_real rf)]

/-- From the given physical data obtain an admissible temporal vector field
and a normalized H² state with the original initial value and the prescribed
position-space density and current at every time on the local interval. -/
theorem Data.temporal_observables {fermionic : Bool} {ψ₀ : State N}
    {J n n' n'' : ℝ → Field} {T c : ℝ} (hd : Data fermionic ψ₀ J n n' n'' T c)
    {w : UnitAddTorus (Fin 1) → ℂ} (hw : PosVee w) :
    ∃ τ ∈ Ioc 0 T, ∃ A : ℝ → Field, ∃ ψ : ℝ → State N,
      Admissible A τ ∧ ψ 0 = ψ₀ ∧ ∀ t ∈ Icc 0 τ,
        MemWs 2 (ψ t) ∧ IsSymm fermionic (toWf (ψ t)) ∧ ‖ψ t‖ = 1 ∧
        (fun x => (densityFn (ψ t) x : ℂ)) =ᵐ[torusMeasure (Fin 1)] n t ∧
        HasCurrent (ψ t) (A t) (J t) := by
  classical
  obtain ⟨A₀,h₀,_,τ,hτ,φ,a,V,χ,A,init,_,_,cχ,_,rχ,iχ,adm,_,cls,_,obs⟩ := hd.uniform_solution hw
  let phase t (ht : t ∈ Icc 0 τ) :=
    realProfile (χ t) (summable_norm_H1 (memHs_mono (by decide : 1 ≤ 2) (cχ.1 t ht))).of_norm
  let lab t (ht : t ∈ Icc 0 τ) := wfToL2 (φ t) (cls.1.1 t ht).memL2N
  let ψ t : State N := if ht : t ∈ Icc 0 τ then gaugeState (phase t ht) (lab t ht) else ψ₀
  have value t (ht : t ∈ Icc 0 τ) : ψ t = gaugeState (phase t ht) (lab t ht) := by
    unfold ψ
    split_ifs with h
    · rfl
  have lab_eq t (ht : t ∈ Icc 0 τ) : toWf (lab t ht) = φ t := toWf_wfToL2 ..
  have hz : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl,hτ.1.le⟩
  refine ⟨τ,hτ,A,ψ,adm,?_,?_⟩
  · have at_zero : lab 0 hz = gaugeState (initialPhase (mFourierCoeff A₀) h₀) ψ₀ := by
      exact toWf_injective ((lab_eq 0 hz).trans init)
    have cancel : phase 0 hz = -initialPhase (mFourierCoeff A₀) h₀ := by
      dsimp only [phase,initialPhase]
      simp only [neg_neg]
      congr 1
    rw [value 0 hz,at_zero,cancel,gaugeState_inverse]
  · intro t ht
    obtain ⟨form,sym,unit,dens,cur,_⟩ := obs t ht
    obtain ⟨d,j⟩ := uniform_current_of_coeff (cls.1.1 t ht) dens cur
    have hl : MemHsN 2 (toWf (lab t ht)) := by rw [lab_eq t ht]; exact cls.1.1 t ht
    rw [value t ht]
    have h2 := gaugeState_h2 (summable_norm_H1 (memHs_mono (by decide : 1 ≤ 2) (cχ.1 t ht))).of_norm
      (rχ t ht) (cχ.1 t ht) hl
    have ws := (memHsN_iff_memWs 2 _ (memL2N_toWf _)).mp h2
    rw [wfToL2_toWf'] at ws
    refine ⟨ws,gaugeState_exchange _ _ (by rwa [lab_eq t ht]),?_,?_,
      temporal_current_of_uniform (cχ.1 t ht) (rχ t ht) form j⟩
    · rw [gaugeState_norm]
      have hn := normL2SqN_toWf (lab t ht)
      rw [lab_eq t ht,unit] at hn
      nlinarith [norm_nonneg (lab t ht)]
    · filter_upwards [gaugeState_density (phase t ht) (lab t ht),d] with x he hx
      exact (congrArg Complex.ofReal he).trans hx

end DFT.Continuum.Torus.TimeDependent.Current.Ring
