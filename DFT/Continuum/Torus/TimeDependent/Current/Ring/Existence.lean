/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import QM.ManyBody.Torus.Ring.GaugeDomain
import DFT.Continuum.Torus.TimeDependent.Current.Ring.TemporalEquation

/-!
# Existence of a representing temporal vector potential on the ring

Starting from the prescribed physical current, density and original state,
the uniform laboratory solution returns to temporal gauge by a periodic phase.
The resulting strong many-body evolution reproduces the current throughout
the ring on the same nonempty time interval.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex ForMathlib UnitAddTorus MeasureTheory Filter Set

variable {N : ℕ} [NeZero N]

/-- Existence for the original position-space current problem with the
full strong minimal-coupling equation and the given initial state. -/
theorem Data.representing_field {fermionic : Bool} {ψ₀ : State N}
    {J n n' n'' : ℝ → Field} {T c : ℝ} (hd : Data fermionic ψ₀ J n n' n'' T c)
    {w : UnitAddTorus (Fin 1) → ℂ} (hw : PosVee w) :
    ∃ τ ∈ Ioc 0 T, ∃ A : ℝ → Field, ∃ ψ : ℝ → State N, Admissible A τ ∧
      Represents w A J ψ₀ τ ψ ∧
      ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂torusMeasure (Fin 1), (densityFn (ψ t) x : ℂ) = n t x := by
  obtain ⟨A₀,h₀,_,τ,hτ,u,a,V,χ,A,init,_,pot,cχ,dχ,rχ,iχ,adm,_,cls,_,obs⟩ :=
    hd.uniform_solution hw
  let ψ t := temporalState (χ t) (u t)
  let phase t (ht : t ∈ Icc 0 τ) :=
    realProfile (χ t) (summable_of_memHs_two (by decide : 1 ≤ 3) (cχ.1 t ht))
  have py t (ht : t ∈ Icc 0 τ) : ψ t = gaugeState (phase t ht) (positionState (u t)) :=
    fieldAction_phase _ (rχ t ht) _
  have hz : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl,hτ.1.le⟩
  have start : ψ 0 = ψ₀ := by
    have hs : positionState (u 0) = gaugeState (initialPhase (mFourierCoeff A₀) h₀) ψ₀ :=
      toWf_injective ((congrArg toWf (positionState_eq (cls.1.1 0 hz).memL2N)).trans
        ((toWf_wfToL2 ..).trans init))
    have inv : phase 0 hz = -initialPhase (mFourierCoeff A₀) h₀ := by
      dsimp only [phase,initialPhase]
      simp only [neg_neg]
      congr 1
    rw [py 0 hz,hs,inv,gaugeState_inverse]
  have form t (ht : t ∈ Icc 0 τ) := (obs t ht).1
  have mode t (ht : t ∈ Icc 0 τ) := (obs t ht).2.2.2.2.2
  obtain ⟨r,cr,dr,eqn⟩ := temporal_evolution hw hτ.1 cls cχ dχ pot.1 rχ form mode
  have strong : StrongSolution w A ψ₀ τ ψ :=
    ⟨temporalState_domain cχ rχ cls.1,start,r,dr,cr,eqn⟩
  have values t (ht : t ∈ Icc 0 τ) :
      HasCurrent (ψ t) (A t) (J t) ∧
        (fun x => (densityFn (ψ t) x : ℂ)) =ᵐ[torusMeasure (Fin 1)] n t := by
    obtain ⟨_,_,_,dn,jp,_⟩ := obs t ht
    obtain ⟨d,j⟩ := uniform_current_of_coeff (cls.1.1 t ht) dn jp
    rw [py t ht,positionState_eq (cls.1.1 t ht).memL2N]
    refine ⟨temporal_current_of_uniform (cχ.1 t ht) (rχ t ht) (form t ht) j,?_⟩
    filter_upwards [gaugeState_density (phase t ht) (wfToL2 (u t) (cls.1.1 t ht).memL2N),d]
      with x h₁ h₂
    exact (congrArg Complex.ofReal h₁).trans h₂
  exact ⟨τ,hτ,A,ψ,adm,⟨strong,fun t ht => (values t ht).1⟩,fun t ht => (values t ht).2⟩

end DFT.Continuum.Torus.TimeDependent.Current.Ring
