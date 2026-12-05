/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.HeatBound
import DFT.Continuum.Torus.GroundState.ExcessBounds
import QM.ManyBody.Torus.Ring.OrbitalProducts
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# The Sobolev graph of antisymmetric ring spinors

## Main results

* `formGraph_closed` realizes the complex fermionic H¹ domain as a closed Hilbert subspace.
* `formInclusion_compact` gives compactness of its physical L² inclusion.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal

open Set Filter Topology ForMathlib UnitAddTorus
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring

variable {n : ℕ}

abbrev GraphSpace (n : ℕ) := PiLp 2 (fun _ : Fin (n + 2) => SpinHilbert (n + 1))

/-- The zeroth row is the wave function. The succeeding rows store its weak derivatives. -/
def formGraphMap (n : ℕ) : FormDomain n →ₗ[ℂ] GraphSpace n where
  toFun u := WithLp.toLp 2 (Fin.cons (WithLp.toLp 2 u.val)
    (fun j => WithLp.toLp 2 (fun s => formGradient j s u)))
  map_add' u v := by
    ext j s
    cases j using Fin.cases <;> simp [Fin.cons, map_add]
  map_smul' c u := by
    ext j s
    cases j using Fin.cases <;> simp [Fin.cons, map_smul]

abbrev formGraph (n : ℕ) := LinearMap.range (formGraphMap n)

private lemma fourier_continuous (k : Mom (n + 1)) :
    Continuous (fun x : TorusL2 (Fin (n + 1)) => mFourierCoeff x k) := by
  simp only [← torusBasis_repr, HilbertBasis.repr_apply_apply]
  fun_prop

theorem formGraph_closed (n : ℕ) : IsClosed (formGraph n : Set (GraphSpace n)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro x z hx hz
  choose u hu using hx
  have lim (j : Fin (n + 2)) (s : Fin (n + 1) → Fin 2) :
      Tendsto (fun i => (formGraphMap n (u i)) j s) atTop (𝓝 (z j s)) := by
    simp_rw [hu]
    exact ((PiLp.continuous_apply 2 _ s).comp
      (PiLp.continuous_apply 2 _ j)).continuousAt.tendsto.comp hz
  have deriv (j : Fin (n + 1)) (s : Fin (n + 1) → Fin 2) :
      HasWeakDerivMulti (Pi.single j 1) (z 0 s) (z j.succ s) := by
    apply (hasWeakDerivMulti_iff _ _ _).mpr
    intro k
    have l := (fourier_continuous k).continuousAt.tendsto.comp (lim j.succ s)
    have r := ((fourier_continuous k).continuousAt.tendsto.comp (lim 0 s)).const_mul
      (symbolPowOn (Pi.single j 1) k)
    apply tendsto_nhds_unique l (r.congr _)
    intro i
    exact ((hasWeakDerivMulti_iff _ _ _).mp
      (((u i).prop.1 s (Pi.single j 1) (by simp)).choose_spec) k).symm
  have hs (s) : MemWs 1 (z 0 s) := memWs_one_of_partials
    (fun j => ⟨z j.succ s, (hasWeakDerivMulti_single _ _ _).mp (deriv j s)⟩)
  let a : FormDomain n := ⟨(z 0).ofLp, mem_fermionDomain_of_tendsto (u := u) hs (lim 0)⟩
  refine ⟨a, ?_⟩
  apply PiLp.ext
  intro j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    apply PiLp.ext
    intro s
    apply eq_of_mFourierCoeff_eq
    intro k
    exact ((hasWeakDerivMulti_iff _ _ _).mp
      (a.prop.1 s (Pi.single j 1) (by simp)).choose_spec k).trans
      (((hasWeakDerivMulti_iff _ _ _).mp (deriv j s) k).symm)

instance (n : ℕ) : CompleteSpace (formGraph n) :=
  (formGraph_closed n).isComplete.completeSpace_coe

def graphInclusion (n : ℕ) : formGraph n →L[ℂ] SpinHilbert (n + 1) :=
  (PiLp.proj 2 _ 0).comp (formGraph n).subtypeL

theorem graphInclusion_injective (n : ℕ) : Function.Injective (graphInclusion n) := by
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ h
  have he : a = b := Subtype.ext (congrArg WithLp.ofLp h)
  cases he
  rfl

private lemma graph_sq (a : FormDomain n) :
    ‖formGraphMap n a‖ ^ 2 = ∑ s, (‖a.val s‖ ^ 2 +
      ∑ j : Fin (n + 1), ‖formGradient j s a‖ ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, Finset.sum_add_distrib, Finset.sum_comm]
  simp only [PiLp.norm_sq_eq_of_L2]
  rfl

lemma graph_sq_eq_formSize (a : FormDomain n) : ‖formGraphMap n a‖ ^ 2 = formSize a := by
  rw [graph_sq, Finset.sum_add_distrib, Finset.sum_comm]
  rfl

/-- A shift of the interacting energy defines a quadratic form equivalent to the
complete Sobolev graph norm. The shift is expressed relative to the ground energy. -/
theorem shifted_energy_equivalent (W : RingInteraction n) (v : RingDual) :
    ∃ c B : ℝ, 0 ≤ c ∧ ∀ a : FormDomain n,
      ‖formGraphMap n a‖ ^ 2 / 2 ≤ excessForm W v a a + c * spinMass a ∧
      excessForm W v a a + c * spinMass a ≤ B * ‖formGraphMap n a‖ ^ 2 := by
  obtain ⟨C,hC,low⟩ := formSize_le_excess W v
  obtain ⟨K,_,high⟩ := excess_le_formSize W v
  refine ⟨C/2, K+C/2, by positivity, fun a => ?_⟩
  rw [graph_sq_eq_formSize]
  have hm : spinMass a ≤ formSize a := by
    apply le_add_of_nonneg_right
    unfold spinorKinetic
    positivity
  constructor
  · linarith [low a]
  · nlinarith [high a, mul_le_mul_of_nonneg_left hm hC]

theorem formInclusion_compact (n : ℕ) : IsCompactOperator (graphInclusion n) := by
  let K := Set.pi (univ : Set (Fin (n + 1) → Fin 2)) (fun _ => torusH1Ball (n + 1) 1)
  have hc : IsCompact K := isCompact_univ_pi fun _ => isCompact_torusH1Ball _ _
  apply (isCompactOperator_iff_image_ball_subset_compact (graphInclusion n).toLinearMap zero_lt_one).mpr
  refine ⟨WithLp.toLp 2 '' K, hc.image (PiLp.continuous_toLp _ _), ?_⟩
  rintro _ ⟨⟨_, a, rfl⟩, h, rfl⟩
  refine ⟨a.val, ?_, rfl⟩
  intro s _
  apply (mem_torusH1Ball_iff _ (a.prop.1 s) _).mpr
  have H := Finset.single_le_sum (s := Finset.univ)
    (f := fun s => ‖a.val s‖ ^ 2 + ∑ j, ‖formGradient j s a‖ ^ 2)
    (fun i _ => add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _))
    (Finset.mem_univ s)
  rw [← graph_sq] at H
  apply H.trans
  rw [Metric.mem_ball, dist_zero_right] at h
  change ‖formGraphMap n a‖ < 1 at h
  nlinarith [norm_nonneg (formGraphMap n a)]

end DFT.Continuum.Torus.Thermal
