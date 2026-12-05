/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.EnergyCompactness
import DFT.Continuum.Torus.GroundState.MinimizingLimit
import ForMathlib.Analysis.Convex.CompactHull
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Compact convex hull of densities in the degenerate ring ground space

## Main results

* `groundSpace_finite` bounds the ground-space dimension using compactness of H¹ balls.
* `isCompact_groundDensityHull` gives compactness of finite mixtures in the L¹ topology.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open ForMathlib Filter Set Topology QM.ManyBody.Torus.Ring

variable {n spin : ℕ}

def groundSpace (W : RingInteraction n spin) (v : RingDual) : Submodule ℝ (FormDomain n spin) where
  carrier := {x | excessForm W v x x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change excessForm W v x x = 0 at hx
    change excessForm W v y y = 0 at hy
    change excessForm W v (x + y) (x + y) = 0
    linarith [excess_add_sub W v x y, excess_nonneg W v (x - y), excess_nonneg W v (x + y)]
  smul_mem' := by
    intro a x hx
    change excessForm W v x x = 0 at hx
    change excessForm W v (a • x) (a • x) = 0
    simp [hx]

private lemma mass_le_card (x : FormDomain n spin) (hx : ‖x.val‖ ≤ 1) :
    spinMass x ≤ Fintype.card (Fin (n + 1) → Fin (spin + 1)) := by
  calc
    _ ≤ ∑ _s : Fin (n + 1) → Fin (spin + 1), (1 : ℝ) := Finset.sum_le_sum fun s _ =>
      pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm x.val s).trans hx)
    _ = _ := by simp

private lemma finite_of_compact_image {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (i : V →ₗ[ℝ] E) (hi : Function.Injective i)
    {s : Set E} (hs : IsCompact s) (hball : ∀ x, ‖i x‖ ≤ 1 → i x ∈ s) :
    FiniteDimensional ℝ V := by
  let : FiniteDimensional ℝ i.range := by
    refine FiniteDimensional.of_totallyBounded_nhds_zero ℝ
      (Metric.closedBall_mem_nhds (0 : i.range) one_pos) ?_
    refine (totallyBounded_preimage isUniformEmbedding_subtype_val.isUniformInducing
      hs.totallyBounded).subset ?_
    rintro ⟨_, x, rfl⟩ hx
    exact hball x (mem_closedBall_zero_iff.mp hx)
  exact (LinearEquiv.ofInjective i hi).symm.finiteDimensional

private lemma finite_of_size_bound (G : Submodule ℝ (FormDomain n spin)) {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ x : G, formSize x.val ≤ C * spinMass x.val) : FiniteDimensional ℝ G := by
  let S := (Fin (n + 1) → Fin (spin + 1))
  let K := C * Fintype.card S
  let i : G →ₗ[ℝ] RingSpinor (n + 1) spin := formInclusion.comp G.subtype
  have hc : IsCompact (Set.pi (univ : Set S) (fun _ => torusH1Ball (n + 1) K)) :=
    isCompact_univ_pi fun _ => isCompact_torusH1Ball _ _
  refine finite_of_compact_image i (fun x y h => Subtype.ext (Subtype.ext h)) hc ?_
  intro x hx s _
  have hs := mem_component_ball x.val s
  exact ⟨hs.1, hs.2.trans ((bound x).trans
    (mul_le_mul_of_nonneg_left (mass_le_card x.val hx) hC))⟩

lemma groundSpace_finite (W : RingInteraction n spin) (v : RingDual) :
    FiniteDimensional ℝ (groundSpace W v) := by
  obtain ⟨C, hC, bound⟩ := formSize_le_excess W v
  apply finite_of_size_bound _ hC
  intro x
  simpa only [show excessForm W v x.val x.val = 0 from x.prop, mul_zero, zero_add] using bound x.val

def groundDensities (W : RingInteraction n spin) (v : RingDual) : Set CircleL1 :=
  {d | ∃ u : UnitFermion n spin, internalEnergy W u + v (stateDensity u) = ringGroundEnergy W v ∧
    densityPairing u.val.val u.val.val = d}

private lemma compact_groundDensities (W : RingInteraction n spin) (v : RingDual) :
    IsCompact (groundDensities W v) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro q hq
  choose u he hd using hq
  obtain ⟨z, φ, hφ, hl⟩ := exists_subseq_of_ring_energy_le W v u (fun k => (he k).le)
  have hground := ground_of_minimizing_limit W v (u ∘ φ) z hl (by simp [he])
  have hspin : Tendsto (fun k => (u (φ k)).val.val) atTop (𝓝 z.val.val) := tendsto_pi_nhds.mpr hl
  have hden := densityPairing.continuous₂.continuousAt.tendsto.comp (hspin.prodMk_nhds hspin)
  refine ⟨_, ⟨z, hground, rfl⟩, φ, hφ, ?_⟩
  exact hden.congr fun k => hd (φ k)

set_option maxHeartbeats 800000 in -- Elaborating the induced topology on the finite tensor range.
lemma isCompact_groundDensityHull (W : RingInteraction n spin) (v : RingDual) :
    IsCompact (convexHull ℝ (groundDensities W v)) := by
  classical
  let G := groundSpace W v
  let : FiniteDimensional ℝ G := groundSpace_finite W v
  let i : G →ₗ[ℝ] RingSpinor (n + 1) spin := formInclusion.comp G.subtype
  let B := (ContinuousLinearMap.toLinearMap₁₂ densityPairing).compl₁₂ i i
  let L := TensorProduct.lift B
  have subset_range : groundDensities W v ⊆ Set.range L.range.subtype := by
    rintro _ ⟨u, hE, rfl⟩
    have hu : u.val ∈ G := by
      change excessForm W v u.val u.val = 0
      rw [excessForm_apply, u.prop, mul_one]
      exact sub_eq_zero.mpr hE
    let x : G := ⟨u.val, hu⟩
    exact ⟨⟨_, TensorProduct.tmul ℝ x x, TensorProduct.lift.tmul _ _⟩, rfl⟩
  have hpre : IsCompact (L.range.subtype ⁻¹' groundDensities W v) :=
    IsInducing.subtypeVal.isCompact_preimage' (compact_groundDensities W v) subset_range
  let : FiniteDimensional ℝ L.range := Module.Finite.range L
  have him := (isCompact_convexHull_of_finiteDimensional (E := L.range) hpre).image
    L.range.subtypeL.continuous
  rw [show (⇑L.range.subtypeL) = ⇑L.range.subtype from rfl, L.range.subtype.image_convexHull,
    image_preimage_eq_of_subset subset_range] at him
  exact him

end DFT.Continuum.Torus.GroundState
