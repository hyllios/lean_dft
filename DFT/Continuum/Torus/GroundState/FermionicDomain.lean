/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.FermionicTrial

/-!
# The periodic antisymmetric spinor form domain

## Main results

* `fermionDomain` imposes exchange symmetry in L² and first weak derivatives on each component.
* `mem_fermionDomain_of_repr` transfers exchange symmetry from a pointwise representative.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open MeasureTheory ForMathlib UnitAddTorus QM.ManyBody.Torus.Ring

/-- Spin labels are indexed by `Fin (spin + 1)`. The default gives spin one half. -/
abbrev RingSpinor (N : ℕ) (spin : ℕ := 1) := (Fin N → Fin (spin + 1)) → TorusL2 (Fin N)

lemma perm_preserving {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun x : UnitAddTorus (Fin N) => x ∘ σ)
      (torusMeasure _) (torusMeasure _) := by
  convert (measurePreserving_piCongrLeft (α := fun _ : Fin N => UnitAddCircle)
    (fun _ => AddCircle.haarAddCircle) σ.symm) using 1
  · funext x i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  · rfl
  · rfl

private def permuteL2 {N : ℕ} (σ : Equiv.Perm (Fin N)) : TorusL2 (Fin N) →ₗ[ℂ] TorusL2 (Fin N) :=
  Lp.compMeasurePreservingₗ ℂ _ (perm_preserving σ)

private def wsSubmodule (N : ℕ) : Submodule ℂ (TorusL2 (Fin N)) where
  carrier := {u | MemWs 1 u}
  zero_mem' := by
    intro α _
    refine ⟨0, (hasWeakDerivMulti_iff _ _ _).mpr fun m => ?_⟩
    rw [← torusBasis_repr (0 : TorusL2 (Fin N)) m, map_zero]; simp
  add_mem' := by
    intro f g hf hg α hα
    obtain ⟨df, hdf⟩ := hf α hα
    obtain ⟨dg, hdg⟩ := hg α hα
    refine ⟨df + dg, (hasWeakDerivMulti_iff _ _ _).mpr fun m => ?_⟩
    have coeff (x y : TorusL2 (Fin N)) : mFourierCoeff (x + y) m =
        mFourierCoeff x m + mFourierCoeff y m := by
      simp only [← torusBasis_repr, map_add]; rfl
    rw [coeff, coeff, (hasWeakDerivMulti_iff _ _ _).mp hdf, (hasWeakDerivMulti_iff _ _ _).mp hdg,
      mul_add]
  smul_mem' := by
    intro c f hf α hα
    obtain ⟨df, hdf⟩ := hf α hα
    refine ⟨c • df, (hasWeakDerivMulti_iff _ _ _).mpr fun m => ?_⟩
    have coeff (x : TorusL2 (Fin N)) : mFourierCoeff (c • x) m = c * mFourierCoeff x m := by
      simp only [← torusBasis_repr, map_smul]; rfl
    rw [coeff, coeff, (hasWeakDerivMulti_iff _ _ _).mp hdf]; ring

/-- All periodic H¹ spinors antisymmetric under simultaneous permutation of spin and position. -/
def fermionDomain (N : ℕ) (spin : ℕ := 1) : Submodule ℂ (RingSpinor N spin) where
  carrier := {ψ | (∀ s, ψ s ∈ wsSubmodule N) ∧ ∀ s (σ : Equiv.Perm (Fin N)),
    permuteL2 σ (ψ (s ∘ σ)) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • ψ s}
  zero_mem' := ⟨fun _ => (wsSubmodule N).zero_mem, fun _ _ => by simp⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨fun s => (wsSubmodule N).add_mem (hf.1 s) (hg.1 s), fun s σ => ?_⟩
    simp only [Pi.add_apply, map_add, hf.2, hg.2, smul_add]
  smul_mem' := by
    intro c f hf
    refine ⟨fun s => (wsSubmodule N).smul_mem c (hf.1 s), fun s σ => ?_⟩
    simp only [Pi.smul_apply, map_smul, hf.2, smul_comm c]

/-- Strong component limits preserve the exchange law under simultaneous permutations. -/
lemma mem_fermionDomain_of_tendsto {N spin : ℕ} {u : ℕ → fermionDomain N spin} {z : RingSpinor N spin}
    (hz : ∀ s, MemWs 1 (z s))
    (hlim : ∀ s, Filter.Tendsto (fun k => (u k).val s) Filter.atTop (nhds (z s))) :
    z ∈ fermionDomain N spin := by
  refine ⟨hz, fun s σ => ?_⟩
  let L : TorusL2 (Fin N) →ₗᵢ[ℂ] TorusL2 (Fin N) :=
    Lp.compMeasurePreservingₗᵢ ℂ _ (perm_preserving σ)
  have he := L.continuous.continuousAt.tendsto.comp (hlim (s ∘ σ))
  have hr := (hlim s).const_smul ((Equiv.Perm.sign σ : ℤ) : ℂ)
  exact tendsto_nhds_unique he (hr.congr fun k => ((u k).prop.2 s σ).symm)

lemma mem_fermionDomain_of_repr {N spin : ℕ} (ψ : RingSpinor N spin) (hp : ∀ s, MemWs 1 (ψ s))
    {a : (Fin N → Fin (spin + 1)) → UnitAddTorus (Fin N) → ℂ}
    (he : ∀ s, ⇑(ψ s) =ᵐ[torusMeasure _] a s)
    (hs : ∀ s x (σ : Equiv.Perm (Fin N)), a (s ∘ σ) (x ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * a s x) : ψ ∈ fermionDomain N spin := by
  refine ⟨hp, fun s σ => Lp.ext ?_⟩
  have h := (perm_preserving σ).quasiMeasurePreserving.ae_eq_comp (he (s ∘ σ))
  filter_upwards [Lp.coeFn_compMeasurePreserving (ψ (s ∘ σ)) (perm_preserving σ), h, he s,
    Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) (ψ s)] with x h1 h2 h3 h4
  rw [h4]
  exact h1.trans (h2.trans ((hs s x σ).trans (by simp only [Pi.smul_apply, smul_eq_mul, h3])))

end DFT.Continuum.Torus.GroundState
