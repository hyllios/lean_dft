/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.TemporalCurrent
import QM.ManyBody.Torus.Ring.GaugeTime

/-!
# Laboratory Schrödinger equation in position space

A spatially uniform vector potential contributes a total first derivative
and a constant term to the scalar Hamiltonian on the many-body ring.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex ForMathlib UnitAddTorus MeasureTheory Filter Set

variable {N : ℕ} [NeZero N]

/-- Fourier equivalence for the uniform-vector Hamiltonian, using the same weak
spatial derivatives in both directions. -/
theorem laboratory_position_iff {w : UnitAddTorus (Fin 1) → ℂ} (hw : PosVee w)
    {V : Fn 1} (hV : MemHs 2 V) {a : ℝ} {ψ q : State N} (hψ : MemHsN 2 (toWf ψ)) :
    ∃ g gg : Fin N → State N,
      (∀ j, HasWeakDerivMulti (Pi.single (j,0) 1) ψ (g j)) ∧
      (∀ j, HasWeakDerivMulti (Pi.single (j,0) 2) ψ (gg j)) ∧
      ((∀ k, I * toWf q k = hamAct (mFourierCoeff w) V (toWf ψ) k +
      ((-2*a*kComp (totalMom k) 0 + N*a^2 : ℝ) : ℂ) * toWf ψ k) ↔
      ∀ᵐ y ∂torusMeasure (Fin N × Fin 1), I*q y =
        (∑ j, (-gg j y + 2*I*(a : ℂ)*g j y + (a : ℂ)^2*ψ y)) +
          (∑ j, gaugeProfile V (proj j y))*ψ y + pairPotFn w y*ψ y) := by
  have ws := (memHsN_iff_memWs 2 _ (memL2N_toWf ψ)).mp hψ
  rw [wfToL2_toWf'] at ws
  choose g hg using fun j : Fin N => ws (Pi.single (j,0) 1) (by simp)
  choose gg hgg using fun j : Fin N => ws (Pi.single (j,0) 2) (by simp)
  let W := fnToL2 V hV.memL2
  have coeffW : mFourierCoeff W = V := funext (mFourierCoeff_fnToL2 V hV.memL2)
  have hW : MemHs 2 (mFourierCoeff W) := coeffW ▸ hV
  let G (ja : Fin N × Fin 1) := gg ja.1
  have hG (ja : Fin N × Fin 1) : HasWeakDerivMulti (Pi.single ja 2) ψ (G ja) := by
    obtain ⟨j,b⟩ := ja
    fin_cases b
    exact hgg j
  obtain ⟨hint,hcoeff⟩ := rhs_coeff (by decide : 1 ≤ 3) hw W hW ψ hψ G hG
  let S : State N := ∑ j, g j
  let d : State N := (2*I*(a : ℂ)) • S + ((N : ℂ)*(a : ℂ)^2) • ψ
  have Sd k : mFourierCoeff S k = ∑ j, mFourierCoeff (g j) k := by
    rw [← torusBasis_repr S k]
    simp only [S,map_sum,lp.coeFn_sum,Finset.sum_apply,torusBasis_repr]
  have df k : mFourierCoeff d k = ((-2*a*kComp (totalMom (Function.curry k)) 0 + N*a^2 : ℝ) : ℂ)
      * mFourierCoeff ψ k := by
    have lin : mFourierCoeff d k =
        (2*I*(a : ℂ))*mFourierCoeff S k + ((N : ℂ)*(a : ℂ)^2)*mFourierCoeff ψ k := by
      rw [← torusBasis_repr d k]
      simp only [d,map_add,map_smul,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,torusBasis_repr]
    rw [lin,Sd]
    have grad j := (hasWeakDeriv_iff _ _ _).mp ((hasWeakDerivMulti_single _ _ _).mp (hg j)) k
    simp_rw [grad]
    simp only [kComp,totalMom,Finset.sum_apply,Function.curry_apply, ← Finset.sum_mul,
      ← Finset.mul_sum]
    push_cast
    ring_nf
    all_goals simp [I_sq] <;> ring
  let H y := -(∑ ja, G ja y) + (∑ j, W (proj j y)) * ψ y + pairPotFn w y * ψ y
  let s := summable_of_memHs_two (by decide : 1 ≤ 3) hV
  have Wrep : ⇑W =ᵐ[torusMeasure (Fin 1)] gaugeProfile V := by
    change ⇑(fnToL2 V hV.memL2) =ᵐ[torusMeasure (Fin 1)] contOfCoeff V s
    rw [fnToL2_eq_toLp V s hV.memL2]
    exact ContinuousMap.coeFn_toLp ..
  have rep := ae_all_iff.mpr fun j : Fin N =>
    (measurePreserving_proj (D := 1) j).quasiMeasurePreserving.ae_eq_comp Wrep
  have ds : ⇑d =ᵐ[torusMeasure (Fin N × Fin 1)] fun y =>
      (2*I*(a : ℂ))*(∑ j, g j y) + ((N : ℂ)*(a : ℂ)^2)*ψ y := by
    filter_upwards [Lp.coeFn_add ((2*I*(a : ℂ)) • S) (((N : ℂ)*(a : ℂ)^2) • ψ),
      Lp.coeFn_smul (2*I*(a : ℂ)) S,Lp.coeFn_smul ((N : ℂ)*(a : ℂ)^2) ψ,
      Lp.coeFn_finsetSum Finset.univ g] with y he h₁ h₂ hs
    change d y = _
    rw [he,Pi.add_apply,h₁,h₂]
    change (2*I*(a : ℂ)) * S y + _ = _
    have hy : S y = ∑ j, g j y := by simpa only [Finset.sum_apply] using hs
    rw [hy]
    rfl
  have physical : (fun y => H y + d y) =ᵐ[torusMeasure (Fin N × Fin 1)] fun y =>
      (∑ j, (-gg j y + 2*I*(a : ℂ)*g j y + (a : ℂ)^2*ψ y)) +
        (∑ j, gaugeProfile V (proj j y))*ψ y + pairPotFn w y*ψ y := by
    filter_upwards [rep,ds] with y hW hd
    rw [hd]
    dsimp only [H,G]
    have vp j : W (proj j y) = gaugeProfile V (proj j y) := hW j
    simp only [vp,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum,Fin.sum_univ_one,nsmul_eq_mul]
    ring
  have coeff k : mFourierCoeff (fun y => H y + d y) k =
      hamAct (mFourierCoeff w) V (toWf ψ) (Function.curry k) +
        ((-2*a*kComp (totalMom (Function.curry k)) 0 + N*a^2 : ℝ) : ℂ)*mFourierCoeff ψ k := by
    rw [mFourierCoeff_add_of_integrable (f := H) hint (integrable_torusL2 d),df,hcoeff,coeffW]
  refine ⟨g,gg,hg,hgg,?_,?_⟩
  · intro eqn
    apply EventuallyEq.trans _ physical
    apply ae_eq_of_mFourierCoeff_eq ((integrable_torusL2 q).const_mul I) (hint.add (integrable_torusL2 d))
    intro k
    change mFourierCoeff (fun y => I*q y) k = mFourierCoeff (fun y => H y + d y) k
    rw [mFourierCoeff_const_mul',coeff]
    simpa only [toWf,Function.uncurry_curry] using eqn (Function.curry k)
  · intro eqn k
    have total : (fun y => I*q y) =ᵐ[torusMeasure (Fin N × Fin 1)] fun y => H y + d y :=
      EventuallyEq.trans eqn physical.symm
    have he := mFourierCoeff_congr_ae total (Function.uncurry k)
    rw [mFourierCoeff_const_mul',coeff] at he
    simpa only [toWf,Function.curry_uncurry] using he

/-- Recover the position-space Hamiltonian identity from the laboratory
momentum equation, with one first and one second derivative per particle. -/
theorem laboratory_position_equation {w : UnitAddTorus (Fin 1) → ℂ} (hw : PosVee w)
    {V : Fn 1} (hV : MemHs 2 V) {a : ℝ} {ψ q : State N} (hψ : MemHsN 2 (toWf ψ))
    (eqn : ∀ k, I * toWf q k = hamAct (mFourierCoeff w) V (toWf ψ) k +
      ((-2*a*kComp (totalMom k) 0 + N*a^2 : ℝ) : ℂ) * toWf ψ k) :
    ∃ g gg : Fin N → State N,
      (∀ j, HasWeakDerivMulti (Pi.single (j,0) 1) ψ (g j)) ∧
      (∀ j, HasWeakDerivMulti (Pi.single (j,0) 2) ψ (gg j)) ∧
      ∀ᵐ y ∂torusMeasure (Fin N × Fin 1), I*q y =
        (∑ j, (-gg j y + 2*I*(a : ℂ)*g j y + (a : ℂ)^2*ψ y)) +
          (∑ j, gaugeProfile V (proj j y))*ψ y + pairPotFn w y*ψ y := by
  obtain ⟨g,gg,hg,hgg,law⟩ := laboratory_position_iff (q := q) (a := a) hw hV hψ
  exact ⟨g,gg,hg,hgg,law.mp eqn⟩

end DFT.Continuum.Torus.TimeDependent.Current.Ring
