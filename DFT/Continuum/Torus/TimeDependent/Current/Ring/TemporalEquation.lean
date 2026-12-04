/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.LaboratoryEquation
import QM.ManyBody.Torus.Ring.GaugeKinetic

/-!
# The minimally coupled Schrödinger equation in temporal gauge

Reconstructing the state from the uniform laboratory gauge cancels the scalar
potential in the time derivative and shifts the vector potential in the kinetic
energy. The equation holds almost everywhere in space at every time.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex ForMathlib UnitAddTorus MeasureTheory Filter Set

variable {N : ℕ} [NeZero N]

private theorem gradient_fields {A : Field} {a : ℝ} {f : Fn 1} (hf : MemHs 2 f)
    (rf : IsReal f) (hA : mFourierCoeff A = a • uniformMode + dx f) :
    let sd := (summable_norm_H1 (dx_bound 1 hf).1).of_norm
    ∃ b db : Field, HasWeakDeriv 0 b db ∧ HasWeakDerivMulti (Pi.single 0 1) A db ∧
      ⇑b =ᵐ[torusMeasure (Fin 1)] (fun x => (realProfile (dx f) sd x : ℂ)) ∧
      ⇑A =ᵐ[torusMeasure (Fin 1)] fun x => (a : ℂ) + b x := by
  intro sd
  have dm := (dx_bound 1 hf).1
  have dd := (dx_bound 0 dm).1.memL2
  let b := fnToL2 (dx f) dm.memL2
  let db := fnToL2 (dx (dx f)) dd
  have cb k : mFourierCoeff b k = dx f k := mFourierCoeff_fnToL2 _ _ _
  have cd k : mFourierCoeff db k = dx (dx f) k := mFourierCoeff_fnToL2 _ _ _
  have br : ⇑b =ᵐ[torusMeasure (Fin 1)] contOfCoeff (dx f) sd := by
    change ⇑(fnToL2 (dx f) dm.memL2) =ᵐ[torusMeasure (Fin 1)] _
    rw [fnToL2_eq_toLp (dx f) sd dm.memL2]
    exact ContinuousMap.coeFn_toLp ..
  refine ⟨b,db,?_,?_,?_,?_⟩
  · rw [hasWeakDeriv_iff]
    intro k
    rw [cb,cd]
    rfl
  · apply (hasWeakDerivMulti_single _ _ _).mpr
    rw [hasWeakDeriv_iff]
    intro k
    rw [cd,hA]
    by_cases hk : k = 0
    · subst k
      simp [uniformMode,dx,derivativeSymbol]
    · simp [uniformMode,hk,dx,derivativeSymbol]
  · filter_upwards [br] with x hx
    rw [hx,coe_realProfile sd (dx_real rf)]
  · filter_upwards [temporal_field_profile hf hA,br] with x hx hb
    rw [hx,hb]

/-- Gauge covariance of the strong Hamiltonian at one time, in both directions. -/
theorem temporal_equation_iff_at {w : UnitAddTorus (Fin 1) → ℂ} (hw : PosVee w)
    {f V : Fn 1} (hf : MemHs 2 f) (rf : IsReal f) (hV : MemHs 2 V)
    {a : ℝ} {A : Field} (hA : mFourierCoeff A = a • uniformMode + dx f)
    {u q : Wf N 1} (hu : MemHsN 2 u) (hq : MemL2N q)
    {r : State N} (dr : ∀ᵐ y ∂torusMeasure (Fin N × Fin 1), r y = gaugeMultiplier N f y *
      (positionState q y + (I * ∑ j, gaugeProfile V (proj j y)) * positionState u y)) :
    let ψ := temporalState f u
    ∃ (dA : Field) (dψ ddψ : Fin N → State N),
      HasWeakDerivMulti (Pi.single 0 1) A dA ∧
      (∀ j, HasWeakDerivMulti (Pi.single (j,0) 1) ψ (dψ j)) ∧
      (∀ j, HasWeakDerivMulti (Pi.single (j,0) 2) ψ (ddψ j)) ∧
      ((∀ k, I*q k = hamAct (mFourierCoeff w) V u k +
      ((-2*a*kComp (totalMom k) 0 + N*a^2 : ℝ) : ℂ) * u k) ↔
      ∀ᵐ y ∂torusMeasure (Fin N × Fin 1), I*r y =
        (∑ j, (-ddψ j y + 2*I*A (proj j y)*dψ j y +
          (I*dA (proj j y) + A (proj j y)^2)*ψ y)) + pairPotFn w y * ψ y) := by
  intro ψ
  let s := summable_of_memHs_two (by decide : 1 ≤ 3) hf
  let χ := realProfile f s
  let sd := (summable_norm_H1 (dx_bound 1 hf).1).of_norm
  let β := realProfile (dx f) sd
  let φ := positionState u
  have coeff : toWf φ = u := (congrArg toWf (positionState_eq hu.memL2N)).trans (toWf_wfToL2 ..)
  have coeffq : toWf (positionState q) = q :=
    (congrArg toWf (positionState_eq hq)).trans (toWf_wfToL2 ..)
  have hφ : MemHsN 2 (toWf φ) := coeff ▸ hu
  obtain ⟨g,gg,hg,hgg,law⟩ := laboratory_position_iff (a := a) hw hV hφ (q := positionState q)
  rw [coeff,coeffq] at law
  have spatial : ψ = gaugeState χ φ := fieldAction_phase s rf φ
  have hψ := (memHsN_iff_memWs 2 _ (memL2N_toWf _)).mp (gaugeState_h2 s rf hf hφ)
  rw [wfToL2_toWf'] at hψ
  have dχ (z) : HasDerivAt (fun x => χ (coordinate x)) (β (coordinate z)) z :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt z (lift_deriv s sd z)
  obtain ⟨b,db,hb,da,br,ar⟩ := gradient_fields hf rf hA
  choose v vv hv hvv kv using fun j => gauge_kinetic_coordinate χ β dχ hb br ar j (hg j) (hgg j) hψ
  refine ⟨db,v,vv,da,spatial ▸ hv,spatial ▸ hvv,?_⟩
  have vals := ae_all_iff.mpr kv
  rw [law]
  have atPoint : ∀ᵐ y ∂torusMeasure (Fin N × Fin 1),
      (I * positionState q y =
        (∑ j, (-gg j y + 2*I*(a : ℂ)*g j y + (a : ℂ)^2*φ y)) +
          (∑ j, gaugeProfile V (proj j y))*φ y + pairPotFn w y*φ y) ↔
      (I*r y = (∑ j, (-vv j y + 2*I*A (proj j y)*v j y +
        (I*db (proj j y) + A (proj j y)^2)*ψ y)) + pairPotFn w y * ψ y) := by
    filter_upwards [dr,vals,gaugeState_ae χ φ] with y rh kh sh
    have py : ψ y = phaseMultiplier χ y * φ y := (congrArg (fun z : State N => z y) spatial).trans sh
    have terms (j : Fin N) : -vv j y + 2*I*A (proj j y)*v j y +
        (I*db (proj j y) + A (proj j y)^2)*ψ y =
        phaseMultiplier χ y * (-gg j y + 2*I*(a : ℂ)*g j y + (a : ℂ)^2*φ y) := by
      rw [spatial]; exact kh j
    let M := phaseMultiplier χ y
    let K := ∑ j, (-gg j y + 2*I*(a : ℂ)*g j y + (a : ℂ)^2*φ y)
    let P := ∑ j, gaugeProfile V (proj j y)
    let W := pairPotFn w y
    have kinetic : (∑ j, (-vv j y + 2*I*A (proj j y)*v j y +
        (I*db (proj j y) + A (proj j y)^2)*ψ y)) = M*K := by
      rw [Finset.sum_congr rfl (fun j _ => terms j), ← Finset.mul_sum]
    rw [rh,gaugeMultiplier_apply s rf,kinetic,py]
    change (I*positionState q y = K + P*φ y + W*φ y) ↔
      (I*(M*(positionState q y + (I*P)*φ y)) = M*K + W*(M*φ y))
    have nonzero : M ≠ 0 := Complex.exp_ne_zero _
    constructor
    · intro lh
      linear_combination (norm := (ring_nf; simp [I_sq] <;> ring)) M * lh
    · intro th
      apply mul_left_cancel₀ nonzero
      linear_combination (norm := (ring_nf; simp [I_sq] <;> ring)) th
  constructor
  · intro h
    filter_upwards [atPoint,h] with y hy h
    exact hy.mp h
  · intro h
    filter_upwards [atPoint,h] with y hy h
    exact hy.mpr h

/-- For one time slice, the laboratory Hamiltonian and the time derivative of
the phase combine to give the minimal-coupling equation with zero scalar potential. -/
theorem temporal_equation_at {w : UnitAddTorus (Fin 1) → ℂ} (hw : PosVee w)
    {f V : Fn 1} (hf : MemHs 2 f) (rf : IsReal f) (hV : MemHs 2 V)
    {a : ℝ} {A : Field} (hA : mFourierCoeff A = a • uniformMode + dx f)
    {u q : Wf N 1} (hu : MemHsN 2 u) (hq : MemL2N q)
    (eqn : ∀ k, I*q k = hamAct (mFourierCoeff w) V u k +
      ((-2*a*kComp (totalMom k) 0 + N*a^2 : ℝ) : ℂ) * u k)
    {r : State N} (dr : ∀ᵐ y ∂torusMeasure (Fin N × Fin 1), r y = gaugeMultiplier N f y *
      (positionState q y + (I * ∑ j, gaugeProfile V (proj j y)) * positionState u y)) :
    let ψ := temporalState f u
    ∃ (dA : Field) (dψ ddψ : Fin N → State N),
      HasWeakDerivMulti (Pi.single 0 1) A dA ∧
      (∀ j, HasWeakDerivMulti (Pi.single (j,0) 1) ψ (dψ j)) ∧
      (∀ j, HasWeakDerivMulti (Pi.single (j,0) 2) ψ (ddψ j)) ∧
      ∀ᵐ y ∂torusMeasure (Fin N × Fin 1), I*r y =
        (∑ j, (-ddψ j y + 2*I*A (proj j y)*dψ j y +
          (I*dA (proj j y) + A (proj j y)^2)*ψ y)) + pairPotFn w y * ψ y := by
  obtain ⟨b,g,gg,hb,hg,hgg,law⟩ := temporal_equation_iff_at hw hf rf hV hA hu hq dr
  exact ⟨b,g,gg,hb,hg,hgg,law.mp eqn⟩


/-- A uniform-gauge evolution gives a C¹ temporal-gauge trajectory obeying
the pointwise-in-time many-body equation, including the weak derivatives in
the magnetic kinetic operator. -/
theorem temporal_evolution {w : UnitAddTorus (Fin 1) → ℂ} (hw : PosVee w)
    {u : ℝ → Wf N 1} {χ V : ℝ → Fn 1} {A : ℝ → Field} {a : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (cls : InClass u T) (cχ : ContHs 2 χ T) (dχ : HasDerivHs 2 χ V T)
    (cV : ContHs 2 V T) (rf : ∀ t ∈ Icc 0 T, IsReal (χ t))
    (form : ∀ t ∈ Icc 0 T, mFourierCoeff (A t) = a t • uniformMode + dx (χ t))
    (mode : ∀ t ∈ Icc 0 T, ∀ k, HasDerivWithinAt (fun s => u s k)
      (-I * (hamAct (mFourierCoeff w) (V t) (u t) k +
        ((-2*a t*kComp (totalMom k) 0 + N*(a t)^2 : ℝ) : ℂ) * u t k)) (Icc 0 T) t) :
    let ψ t := temporalState (χ t) (u t)
    ∃ r : ℝ → State N, ContinuousOn r (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (r t) (Icc 0 T) t) ∧ ∀ t ∈ Icc 0 T,
      ∃ (dA : Field) (dψ ddψ : Fin N → State N),
        HasWeakDerivMulti (Pi.single 0 1) (A t) dA ∧
        (∀ j, HasWeakDerivMulti (Pi.single (j,0) 1) (ψ t) (dψ j)) ∧
        (∀ j, HasWeakDerivMulti (Pi.single (j,0) 2) (ψ t) (ddψ j)) ∧
        ∀ᵐ y ∂torusMeasure (Fin N × Fin 1), I*r t y =
          (∑ j, (-ddψ j y + 2*I*A t (proj j y)*dψ j y +
            (I*dA (proj j y) + A t (proj j y)^2)*ψ t y)) + pairPotFn w y * ψ t y := by
  intro ψ
  obtain ⟨q,dq,cq⟩ := cls.2.2
  have hu t (ht : t ∈ Icc 0 T) := (cls.1.1 t ht).memL2N
  obtain ⟨r,cr,dr⟩ := temporalState_time cχ dχ cV hu dq cq
  refine ⟨r,cr,fun t ht => (dr t ht).1,?_⟩
  intro t ht
  apply temporal_equation_at hw (cχ.1 t ht) (rf t ht) (cV.1 t ht) (form t ht)
    (cls.1.1 t ht) (dq.1 t ht) _ (dr t ht).2
  intro k
  have eqn := (uniqueDiffOn_Icc hT t ht).eq_deriv _ (state_mode_deriv dq hu ht k) (mode t ht k)
  rw [eqn]
  simp [← mul_assoc]

end DFT.Continuum.Torus.TimeDependent.Current.Ring
