/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Laboratory

/-!
# Removing a circulating vector potential by a rigid translation

The translation and a scalar phase remove the momentum term and the constant
quadratic term. The transformed trajectory solves the scalar Schrödinger equation
in the strong class used for the continuity and force-balance theorems.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Set Complex ForMathlib

variable {N : ℕ}

/-- Integrate a continuous real velocity on the interval, with zero initial displacement. -/
theorem zero_initial_primitive {T : ℝ} (hT : 0 ≤ T) {b : ℝ → ℝ}
    (hb : ContinuousOn b (Icc 0 T)) :
    ∃ d : ℝ → ℝ, d 0 = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt d (b t) (Icc 0 T) t := by
  let g := IccExtend hT ((Icc 0 T).domRestrict b)
  have cg : Continuous g := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hb)
  refine ⟨fun t => ∫ s in (0 : ℝ)..t, g s,by simp,fun t ht => ?_⟩
  rw [← show g t = b t from IccExtend_of_mem _ _ ht]
  exact (cg.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt

/-- For any strong uniform-gauge evolution, the inverse drift transform gives a
strong solution with a translated scalar potential. -/
theorem inverse_translation_solution {u p : ℝ → Wf N 1} {a d θ : ℝ → ℝ} {T : ℝ}
    {V : ℝ → Fn 1} {w : Fn 1} (hT : 0 < T) (ca : ContinuousOn a (Icc 0 T))
    (dd : ∀ t ∈ Icc 0 T, HasDerivWithinAt d (-2*a t) (Icc 0 T) t)
    (dθ : ∀ t ∈ Icc 0 T, HasDerivWithinAt θ ((N : ℝ)*(a t)^2) (Icc 0 T) t)
    (dom : ContHsN 2 u T) (dp : HasDerivL2N u p T) (cp : ContL2N p T)
    (eqn : ∀ t ∈ Icc 0 T, ∀ k, I*p t k = hamAct w (V t) (u t) k +
      ((-2*a t*kComp (totalMom k) 0 + N*(a t)^2 : ℝ) : ℂ)*u t k) :
    let v t := labState (-d t) (-θ t) (u t)
    IsSolution w (fun t => translateField (d t) (V t)) (v 0) T v := by
  intro v
  have cd : ContinuousOn d (Icc 0 T) := fun t ht => (dd t ht).continuousWithinAt
  have cθ : ContinuousOn θ (Icc 0 T) := fun t ht => (dθ t ht).continuousWithinAt
  have hv := lab_h2 cd.neg cθ.neg dom
  have deriv t (ht : t ∈ Icc 0 T) (k : Fin N → Mom 1) :
      HasDerivWithinAt (fun s => v s k) (labState (-d t) (-θ t) (p t) k +
        (2*((-a t : ℝ) : ℂ)*I)*momentum (v t) k -
        (I*N*(-((a t : ℂ)^2)))*v t k) (Icc 0 T) t := by
    have phase := ((dθ t ht).ofReal_comp.mul_const I).cexp
    have shift := (((dd t ht).mul_const (kComp (totalMom k) 0)).ofReal_comp.mul_const I).cexp
    have m := state_mode_deriv dp (fun s hs => (dom.1 s hs).memL2N) ht k
    have full := phase.mul (shift.mul m)
    simp only [v,labState,neg_neg,translateState,translationPhase,Pi.smul_apply,smul_eq_mul]
    apply full.congr_deriv
    simp only [momentum,rgMul,v,labState,neg_neg,translateState,translationPhase,Pi.smul_apply,
      smul_eq_mul,Pi.mul_apply,Function.comp_apply]
    push_cast
    ring
  have cb := (Complex.continuous_ofReal.comp_continuousOn ca).pow 2 |>.neg
  obtain ⟨q,dq,cq⟩ := lab_deriv_trajectory cd.neg cθ.neg ca.neg cb hv cp deriv
  refine ⟨hv,rfl,q,dq,cq,fun t ht => ?_⟩
  funext k
  have e := (uniqueDiffOn_Icc hT t ht).eq_deriv _ (state_mode_deriv dq (fun s hs =>
    (hv.1 s hs).memL2N) ht k) (deriv t ht k)
  change I*q t k = _
  rw [e]
  simp only [v,labState,neg_neg,hamAct_smul,hamAct_translate,Pi.smul_apply,smul_eq_mul,
    momentum,rgMul,translateState]
  push_cast
  linear_combination (norm := (ring_nf; simp [I_sq] <;> ring))
    exp ((θ t : ℂ)*I)*translationPhase (d t) (totalMom k)*(eqn t ht k)

end DFT.Continuum.Torus.TimeDependent.Current.Ring
