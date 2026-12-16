/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.Kato.Steiner
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Differentiability of a molecular density at its zeros

## Main results

* `hasFDerivAt_oneDensity_zero` also applies at a nucleus where the
  Jastrow factor need only be continuous.
-/

noncomputable section

namespace QM.Schrodinger.Kato

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem
open ForMathlib MeasureTheory Set Filter Topology Metric Asymptotics

variable {N K : ℕ} {R : Fin K → R3} {Z : Fin K → ℝ}

private lemma slice_zero {a b : R3 → ℝ} {x : R3}
    (ha : ContinuousAt a x) (hp : 0 < a x) (hb : DifferentiableAt ℝ b x)
    (hn : ∀ r, 0 ≤ b r) (hz : a x * b x = 0) :
    DifferentiableAt ℝ (fun r ↦ a r * b r) x := by
  have he := (mul_eq_zero.mp hz).resolve_left hp.ne'
  have hm : IsLocalMin b x := Eventually.of_forall fun y ↦ he.le.trans (hn y)
  have hd := hb.hasFDerivAt
  rw [hm.fderiv_eq_zero, hasFDerivAt_iff_isLittleO] at hd
  simp only [he, sub_zero, _root_.zero_apply] at hd
  suffices HasFDerivAt (fun r ↦ a r * b r) (0 : R3 →L[ℝ] ℝ) x from this.differentiableAt
  rw [hasFDerivAt_iff_isLittleO]
  simpa only [hz, sub_zero, _root_.zero_apply, one_smul, smul_eq_mul] using
    (ha.tendsto.isBigO_one ℝ).smul_isLittleO hd

private lemma differentiable_zero_core {φ ψ : Space (N * 3) → ℝ} {C c : ℝ}
    (hR : Function.Injective R) (hc : 0 < c) (hC : 0 ≤ C)
    (hr : LocalBound φ C c) (hi : LocalBound ψ C c) {r : R3}
    (hz : oneDensity (cutState R Z φ ψ) r = 0) :
    DifferentiableAt ℝ (oneDensity (cutState R Z φ ψ)) r := by
  obtain ⟨_, hs, _⟩ := density_cusp_core (Z := Z) hR hc hC hr hi
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_jastrowCut (N := N) R Z
  have hv := continuous_cutState R Z hr.contDiff.continuous hi.contDiff.continuous
  have hd : ContDiff ℝ 1 (sqSum φ ψ) :=
    (hr.contDiff.mul hr.contDiff).add (hi.contDiff.mul hi.contDiff)
  unfold oneDensity at hz ⊢
  refine DifferentiableAt.fun_sum fun i _ ↦ ?_
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).mp hz i (Finset.mem_univ _)
  have he := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (hs i r)).mp hz'
  have hb := fun y x hx ↦ densityDom_bounds (R := R) (Z := Z) hr hi hC hL0 hL i r y x hx
  refine differentiableAt_integral_of_dominated ((hv.comp (continuous_embedPos i)).norm.pow 2)
    (integrable_densityDom (R := R) (Z := Z) hc hr hi L i r)
    (fun y ↦ (hb y r (mem_closedBall_self zero_le_one)).1) (fun y x hx ↦ (hb y x hx).2) ?_
  filter_upwards [he] with y hy
  have hm := differentiableAt_embedPos i y r
  change ‖cutState R Z φ ψ (embedPos i r y)‖ ^ 2 = 0 at hy
  simp only [norm_cutState_sq] at hy ⊢
  exact slice_zero
    (Real.continuous_exp.continuousAt.comp
      (((continuous_jastrowCut' R Z).continuousAt.comp hm.continuousAt).const_mul 2))
    (Real.exp_pos _) ((hd.differentiable one_ne_zero _).comp r hm)
    (fun x ↦ sqSum_nonneg φ ψ (embedPos i x y)) hy

/-- At a zero of a continuous eigenstate density the first derivative exists
and vanishes, including on the nuclear set. -/
theorem hasFDerivAt_oneDensity_zero (Q : SpaceDQuantumSystem (N * 3))
    (hN : 1 ≤ N) (hm : Q.m = (Constants.ℏ : ℝ) ^ 2)
    (hQ : Q.potential = molecularPotential R (fun (_ : Fin N) k ↦ -Z k) (fun _ _ ↦ (1 : ℝ)))
    (hR : Function.Injective R) (p : Q.hamiltonianOperator.closure.domain) {E : ℝ}
    (hp : Q.hamiltonianOperator.closure p = (E : ℂ) • p.val)
    {v : Space (N * 3) → ℂ} (hv : Continuous v) (he : p.val =ᵐ[volume] v)
    {r : R3} (hz : oneDensity v r = 0) :
    HasFDerivAt (oneDensity v) (0 : R3 →L[ℝ] ℝ) r := by
  obtain ⟨φ, ψ, C, c, hc, hC, hr, hi, hae⟩ :=
    Q.exists_localBound_pair R Z hN hm hQ p.property hp
  have h := Measure.eq_of_ae_eq (he.symm.trans hae) hv
    (continuous_cutState R Z hr.contDiff.continuous hi.contDiff.continuous)
  subst v
  have hd := (differentiable_zero_core hR hc hC hr hi hz).hasFDerivAt
  have hmin : IsLocalMin (oneDensity (cutState R Z φ ψ)) r :=
    Eventually.of_forall fun y ↦ hz.le.trans
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  rwa [hmin.fderiv_eq_zero] at hd

end QM.Schrodinger.Kato
