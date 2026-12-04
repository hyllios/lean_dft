/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.InverseGauge
import DFT.Continuum.Torus.TimeDependent.Current.Ring.RecognizeFlow
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Existence

/-!
# Current representability on an interacting quantum ring

Under the prescribed-current Sobolev hypotheses, there exists a unique temporal
vector potential on a nonempty time interval. Every competing potential is compared
using only the given current and initial state. No Taylor series in time enters.

## Main results

* `Data.representing_field_unique` compares arbitrary admissible representatives.
* `prescribedCurrent` proves the full position-space ring theorem.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex Set ForMathlib UnitAddTorus MeasureTheory Filter

variable {N : ℕ} [NeZero N]

private theorem representative_flow {fermionic : Bool} {ψ₀ : State N} {J n n' n'' : ℝ → Field}
    {T S c B : ℝ} (hd : Data fermionic ψ₀ J n n' n'' T c) (hS : S ∈ Ioc 0 T)
    {Jt : ℝ → Field} (jt : ContHs 1 (fun t => mFourierCoeff (Jt t)) T)
    (dj : HasDerivHs 1 (fun t => mFourierCoeff (J t)) (fun t => mFourierCoeff (Jt t)) T)
    (hB : 0 ≤ B) (reg : ∀ t ∈ Icc 0 T, ∀ b, ((Inputs.mk (mFourierCoeff (n t))
      (mFourierCoeff (J t)) (mFourierCoeff (Jt t))).translate b).Regular c B)
    {w : UnitAddTorus (Fin 1) → ℂ} (hw : PosVee w) {A : ℝ → Field} {ψ : ℝ → State N}
    (ha : Admissible A S) (rep : Represents w A J ψ₀ S ψ) :
    let a t := (mFourierCoeff (A t) 0).re
    let f t := primitive (mFourierCoeff (A t))
    let u t := toWf (temporalState (-(f t)) (toWf (ψ t)))
    ∃ V : ℝ → Fn 1, ContHs 2 f S ∧ HasDerivHs 2 f V S ∧
      (∀ t ∈ Icc 0 S, mFourierCoeff (A t) = a t • uniformMode + dx (f t)) ∧
      UniformCurrentFlow fermionic (mFourierCoeff w)
        (fun t => ⟨mFourierCoeff (n t),mFourierCoeff (J t),mFourierCoeff (Jt t)⟩) u a V S := by
  intro a f u
  obtain ⟨α,V,cα,da,pot,cf,df,form⟩ := ha.uniform_gauge hS.1
  have rf t (ht : t ∈ Icc 0 S) : IsReal (f t) := (form t ht).1
  have field t (ht : t ∈ Icc 0 S) := (form t ht).2.2
  obtain ⟨dom,p,dp,cp,eqn⟩ := rep.1.uniform_equation hw hS.1 cf df pot.1 rf field
  have cur t (ht : t ∈ Icc 0 S) := (rep.2 t ht).inverse_uniform (cf.1 t ht) (rf t ht) (field t ht)
  have hz := left_mem_Icc.mpr hS.1.le
  obtain ⟨A₀,h₀,_,_,unique₀⟩ := hd.initial_field
  have same : A 0 = A₀ := unique₀ _ (rep.1.2.1 ▸ rep.2 0 hz)
  have h₃ : MemHs 3 (f 0) := (primitive_bound (same.symm ▸ h₀)).1
  let s := (summable_norm_H1 (memHs_mono (by decide : 1 ≤ 3) h₃)).of_norm
  let χ := realProfile (-(f 0)) s.neg
  let x := gaugeState χ ψ₀
  have start : u 0 = toWf x := by
    change toWf (fieldAction N (gaugeMultiplier N (-(f 0))) (positionState (toWf (ψ 0)))) = _
    rw [positionState_eq (memL2N_toWf _),wfToL2_toWf',rep.1.2.1,
      fieldAction_phase (f := -(f 0)) s.neg (rf 0 hz).neg]
  have norm : normL2SqN (u 0) = 1 := by
    rw [start,normL2SqN_toWf,show ‖x‖ = 1 from (gaugeState_norm _ _).trans hd.normalized,one_pow]
  have sym₀ := (isSymm_iff fermionic (toWf ψ₀) (memL2N_toWf _)).mpr
    (by rw [wfToL2_toWf']; exact hd.symm)
  have sy : IsSymm fermionic (u 0) := start ▸ gaugeState_exchange χ ψ₀ sym₀
  have mixed₀ := (memH12Pos_iff (toWf ψ₀) (memL2N_toWf _)).mp (by rw [wfToL2_toWf']; exact hd.mem_H12)
  have mixed : MemH12 (u 0) := start ▸ gaugeState_mixed s.neg (rf 0 hz).neg h₃.neg mixed₀
  have init : density (u 0) = mFourierCoeff (n 0) := by
    rw [start]
    funext k
    rw [← mFourierCoeff_densityFn _ (memL2N_toWf x),wfToL2_toWf']
    apply mFourierCoeff_congr_ae
    filter_upwards [gaugeState_density χ ψ₀,hd.init_density] with y he hy
    exact (congrArg Complex.ofReal he).trans hy.symm
  exact ⟨V,cf,df,field,hd.recognize_uniform hS jt dj hB reg (posVee_veeAssumption hw) cα da
    pot dom dp cp eqn cur init sy norm mixed⟩

/-- Any two admissible temporal potentials producing the prescribed current from
the given physical initial state agree on the entire common interval. -/
theorem Data.representing_field_unique {fermionic : Bool} {ψ₀ : State N} {J n n' n'' : ℝ → Field}
    {T S c : ℝ} (hd : Data fermionic ψ₀ J n n' n'' T c) (hS : S ∈ Ioc 0 T)
    {w : UnitAddTorus (Fin 1) → ℂ} (hw : PosVee w) {A B : ℝ → Field} {ψ φ : ℝ → State N}
    (hA : Admissible A S) (hB : Admissible B S)
    (rA : Represents w A J ψ₀ S ψ) (rB : Represents w B J ψ₀ S φ) :
    ∀ t ∈ Icc 0 S, A t = B t := by
  obtain ⟨Jt,jt,dj,M,hM,reg⟩ := hd.uniform_inputs
  obtain ⟨V,cχ,dχ,fa,F⟩ := representative_flow hd hS jt dj hM reg hw hA rA
  obtain ⟨W,cη,dη,fb,G⟩ := representative_flow hd hS jt dj hM reg hw hB rB
  have init := initial_field_unique hd hS.1.le rA rB
  let U t := Inputs.mk (mFourierCoeff (n t)) (mFourierCoeff (J t)) (mFourierCoeff (Jt t))
  have regular t (ht : t ∈ Icc 0 S) : (U t).Regular c M :=
    (Inputs.translate_zero (U t)) ▸ reg t ⟨ht.1,ht.2.trans hS.2⟩ 0
  obtain ⟨_,circulation,scalar⟩ := F.unique (posVee_veeAssumption hw) hS.1 hd.c_pos hM regular G
    (by dsimp only; rw [init,rA.1.2.1,rB.1.2.1]) (by rw [init])
  have dη' : HasDerivHs 2 (fun t => primitive (mFourierCoeff (B t))) V S :=
    ⟨fun t ht => scalar ht ▸ dη.1 t ht,fun t ht => scalar ht ▸ dη.2 t ht⟩
  apply gauge_field_unique hS.1 cχ cη dχ dη' (by rw [init]) fa
  intro t ht
  have e : (mFourierCoeff (A t) 0).re = (mFourierCoeff (B t) 0).re := circulation ht
  rw [e]
  exact fb t ht

/-- Short-time existence and uniqueness for the full prescribed physical current
on an interacting ring, in temporal gauge. -/
theorem prescribedCurrent : PrescribedCurrentTheorem := by
  intro M inst fermionic w ψ₀ J n n' n'' T c hw hd
  obtain ⟨S,hS,A,ψ,adm,rep,den⟩ := hd.representing_field hw
  exact ⟨S,hS,A,ψ,adm,rep,den,fun B φ hB rB => hd.representing_field_unique hS hw hB adm rB rep⟩

end DFT.Continuum.Torus.TimeDependent.Current.Ring
