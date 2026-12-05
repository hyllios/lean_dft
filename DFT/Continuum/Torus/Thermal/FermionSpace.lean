/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.FormDomain
import DFT.Continuum.Torus.GroundState.SpinlessFourier

/-!
# The physical Hilbert space of ring fermions

## Main results

* `mem_fermionSpace_iff` identifies the L² closure of the form domain with
  the spinors obeying simultaneous spin and position exchange.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal

open Set Filter Topology MeasureTheory ForMathlib UnitAddTorus
open DFT.Continuum.Torus.GroundState

abbrev fermionSpace (n : ℕ) : Submodule ℂ (SpinHilbert (n + 1)) :=
  (graphInclusion n).range.topologicalClosure

instance (n : ℕ) : CompleteSpace (fermionSpace n) :=
  (graphInclusion n).range.isClosed_topologicalClosure.isComplete.completeSpace_coe

theorem mem_fermionSpace_iff {n : ℕ} (x : SpinHilbert (n + 1)) :
    x ∈ fermionSpace n ↔ ∀ s (σ : Equiv.Perm (Fin (n + 1))),
      (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ (perm_preserving σ)) (x (s ∘ σ)) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • x s := by
  constructor
  · intro hx s σ
    let L := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ (perm_preserving σ)
    change L (x (s ∘ σ)) = _
    apply (isClosed_eq (L.continuous.comp (PiLp.continuous_apply 2 _ (s ∘ σ)))
      ((PiLp.continuous_apply 2 _ s).const_smul ((Equiv.Perm.sign σ : ℤ) : ℂ))).closure_subset_iff.mpr
      _ hx
    rintro _ ⟨⟨_, a, rfl⟩, rfl⟩
    exact a.prop.2 s σ
  · intro hex
    let z (M : ℕ) := WithLp.toLp 2 (fun s => boxWave (x s) M)
    have hlim : Tendsto z atTop (𝓝 x) :=
      (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr fun s => boxPolynomial_tendsto (x s))
    apply (graphInclusion n).range.isClosed_topologicalClosure.mem_of_tendsto hlim
    apply Eventually.of_forall
    intro M
    apply (graphInclusion n).range.le_topologicalClosure
    have hp (s) := boxWave_memWs (x s) M 1
    let a : FormDomain n := ⟨(z M).ofLp, mem_fermionDomain_of_repr _ hp
      (fun s => ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (torusMeasure _) (boxPolynomial (x s) M))
      (fun s t σ => boxPolynomial_exchange_of_coeff _ _ M σ _ (by
        intro k
        let c : ℂ := (Equiv.Perm.sign σ : ℤ)
        have eq := hex s σ
        have he := Lp.coeFn_compMeasurePreserving (x (s ∘ σ)) (perm_preserving σ)
        change Lp.compMeasurePreserving _ (perm_preserving σ) (x (s ∘ σ)) = _ at eq
        rw [eq] at he
        rw [← mFourierCoeff_comp_equiv]
        apply (mFourierCoeff_congr_ae he.symm k).trans
        rw [← torusBasis_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, torusBasis_repr]
        rfl) t)⟩
    exact ⟨⟨formGraphMap n a, a, rfl⟩, rfl⟩

/-- The densely defined form inclusion with its physical codomain. -/
def physicalInclusion (n : ℕ) : formGraph n →L[ℂ] fermionSpace n :=
  (graphInclusion n).codRestrict _ (fun x =>
    (graphInclusion n).range.le_topologicalClosure ⟨x, rfl⟩)

theorem physicalInclusion_compact (n : ℕ) : IsCompactOperator (physicalInclusion n) :=
  (formInclusion_compact n).codRestrict _ (graphInclusion n).range.isClosed_topologicalClosure

theorem physicalInclusion_injective (n : ℕ) : Function.Injective (physicalInclusion n) :=
  fun _ _ h => graphInclusion_injective n (congrArg Subtype.val h)

theorem physicalInclusion_dense (n : ℕ) : DenseRange (physicalInclusion n) := by
  intro x
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  change x.val ∈ closure _
  rw [← Set.range_comp]
  exact x.prop

end DFT.Continuum.Torus.Thermal
