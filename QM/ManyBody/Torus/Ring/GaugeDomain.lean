/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import QM.ManyBody.Torus.Ring.GaugeSobolev
import QM.ManyBody.Torus.Ring.GaugeTime
import ForMathlib.Analysis.Fourier.CircleExponentialContinuity

/-!
# Strong H² continuity of the many-body temporal-gauge trajectory

Each coordinate contributes one exponential factor. The tagged Sobolev
multiplication estimate controls its effect on the evolving state.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT DFT.Continuum.Torus.TDDFT.RingCurrent

namespace QM.ManyBody.Torus.Ring

open Complex ForMathlib UnitAddTorus MeasureTheory Filter Set Topology

variable {N : ℕ} [NeZero N]

private theorem tagged_difference (j : Fin N) {f g : Fn 1} {u v : Wf N 1}
    (hf : MemL2 f) (hg : MemL2 g) (hu : MemL2N u) (hv : MemL2N v) :
    neMj j f u - neMj j g v = neMj j f (u-v) - neMj j (g-f) v := by
  ext k
  let G q := Function.update k j (k j-q)
  have inj : Function.Injective G := by
    intro p q eqn
    simpa [G] using congrFun eqn j
  have s₁ := fb_summable_slice hf hu inj
  have s₂ := fb_summable_slice hf hv inj
  have s₃ := fb_summable_slice hg hv inj
  change (∑' q, f q*u (G q)) - (∑' q, g q*v (G q)) = _
  simp only [Pi.sub_apply,neMj,mul_sub,sub_mul,G] at s₁ s₂ s₃ ⊢
  rw [s₁.tsum_sub s₂,s₃.tsum_sub s₂]
  abel

private theorem tagged_time {f : ℝ → Fn 1} {u : ℝ → Wf N 1} {T : ℝ} (j : Fin N)
    (hf : ContHs 2 f T) (hu : ContHsN 2 u T) :
    ContHsN 2 (fun t => neMj j (f t) (u t)) T := by
  obtain ⟨C,hC,est⟩ := tagged_multiplier_bound (N := N) 2 (by decide)
  obtain ⟨B,hB⟩ := hf.bdd
  refine ⟨fun t ht => (est j _ _ (hf.1 t ht) (hu.1 t ht)).1,?_⟩
  intro t ht
  have l := ((hu.2 t ht).const_mul (C*B)).const_mul 2
  have m := (((hf.2 t ht).const_mul C).mul_const (normHsSqN 2 (u t))).const_mul 2
  apply squeeze_zero' (Eventually.of_forall fun _ => ne_normHsSqN_nonneg _ _) _
    (by simpa using l.add m)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have fs := hf.1 s hs
  have ft := hf.1 t ht
  have us := hu.1 s hs
  have ut := hu.1 t ht
  have p := est j _ _ fs (ne_memHsN_sub us ut)
  have q := est j _ _ (ft.sub fs) ut
  rw [tagged_difference j fs.memL2 ft.memL2 us.memL2N ut.memL2N]
  have tri := ne_normHsSqN_sub_le p.1 q.1
  have rev : normHsSq 2 (f t-f s) = normHsSq 2 (f s-f t) := by
    rw [← neg_sub (f t) (f s),du_normHsSq_neg]
  have p' := p.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB s hs).2 hC)
    (ne_normHsSqN_nonneg _ _))
  have q' := q.2
  rw [rev] at q'
  linarith

/-- Restoring a time-continuous H² periodic phase preserves strong continuity
of the state in the full many-particle H² norm. -/
theorem temporalState_domain {f : ℝ → Fn 1} {u : ℝ → Wf N 1} {T : ℝ}
    (hf : ContHs 2 f T) (rf : ∀ t ∈ Icc 0 T, IsReal (f t)) (hu : ContHsN 2 u T) :
    ContHsN 2 (fun t => toWf (temporalState (f t) (u t))) T := by
  classical
  let F t := oneBodyPhase (f t)
  have part (s : Finset (Fin N)) : ∃ v : ℝ → TorusL2 (Fin N × Fin 1), ContHsN 2 (fun t => toWf (v t)) T ∧
      ∀ t ∈ Icc 0 T, ⇑(v t) =ᵐ[torusMeasure (Fin N × Fin 1)] fun y =>
        (∏ j ∈ s, F t (proj j y)) * positionState (u t) y := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun t => positionState (u t),hu.congr_Icc ?_,fun t _ => by simp⟩
      intro t ht
      exact (congrArg toWf (positionState_eq (hu.1 t ht).memL2N)).trans (toWf_wfToL2 ..)
    | insert j s hjs ih =>
      obtain ⟨v,hv,e⟩ := ih
      choose z hz cz using fun t => tagged_position (F t) j (v t)
      refine ⟨z,(tagged_time j (exponential_contHs hf) hv).congr_Icc (fun t _ => ?_),?_⟩
      · exact cz t
      · intro t ht
        filter_upwards [hz t,e t ht] with y hy he
        rw [hy,he,Finset.prod_insert hjs,mul_assoc]
  obtain ⟨v,hv,rep⟩ := part Finset.univ
  apply hv.congr_Icc
  intro t ht
  symm
  apply congrArg toWf
  apply Lp.ext
  have s := summable_of_memHs_two (by decide : 1 ≤ 3) (hf.1 t ht)
  have phys := fieldAction_phase s (rf t ht) (positionState (u t))
  change v t =ᵐ[torusMeasure (Fin N × Fin 1)] fieldAction N (gaugeMultiplier N (f t)) (positionState (u t))
  rw [phys]
  filter_upwards [rep t ht,gaugeState_ae (realProfile (f t) s) (positionState (u t))] with y h₁ h₂
  rw [h₁,h₂,ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [show F t = spatialExponential (f t) s from oneBodyPhase_eq s]
  change cexp (I * contOfCoeff (f t) s _) = cexp (_ * I)
  rw [coe_realProfile s (rf t ht),mul_comm]

end QM.ManyBody.Torus.Ring
