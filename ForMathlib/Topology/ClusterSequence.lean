/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Sequences

/-!
# Connected accumulation sets for sequences with vanishing steps

## Main results

* `IsCompact.isConnected_mapClusterPt_of_dist_tendsto_zero` shows that a sequence
  in a compact metric set with vanishing steps has a connected accumulation set.
-/

open Filter Topology

/-- If consecutive distances tend to zero in a compact set, the accumulation
points form a nonempty connected set. -/
theorem IsCompact.isConnected_mapClusterPt_of_dist_tendsto_zero {X : Type*} [MetricSpace X]
    {K : Set X} (hK : IsCompact K) {z : ℕ → X} (hz : ∀ k, z k ∈ K)
    (hd : Tendsto (fun k => dist (z k) (z (k + 1))) atTop (𝓝 0)) :
    IsConnected {x | MapClusterPt x atTop z} := by
  obtain ⟨x, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hz
  refine ⟨⟨x, hlim.mapClusterPt.of_comp hφ.tendsto_atTop⟩, ?_⟩
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_setOfPred_clusterPt).mpr
  intro A B hA hB hcover hdis
  obtain ⟨U, V, hu, hv, ha, hb, huv⟩ := normal_separation hA hB hdis
  -- In the compact product every accumulation pair lies on the diagonal.
  let w := fun k => (z k, z (k + 1))
  let S := (U ×ˢ U) ∪ (V ×ˢ V)
  have he : ∀ᶠ k in atTop, w k ∈ S := by
    have hmem : ∀ᶠ k in atTop, w k ∈ K ×ˢ K := .of_forall fun k => ⟨hz k, hz _⟩
    have hS (p : X × X) (_ : p ∈ K ×ˢ K) (hp : MapClusterPt p atTop w) : p ∈ S := by
      obtain ⟨u, hstrict, ht⟩ := hp.tendsto_subseq
      have h₁ : Tendsto (z ∘ u) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp ht
      have h₂ : Tendsto (fun k => z (u k + 1)) atTop (𝓝 p.2) :=
        (continuous_snd.tendsto p).comp ht
      have heq : p.1 = p.2 := tendsto_nhds_unique
        (h₁.congr_dist (hd.comp hstrict.tendsto_atTop)) h₂
      rcases hcover (h₁.mapClusterPt.of_comp hstrict.tendsto_atTop) with h | h
      · exact Or.inl ⟨ha h, heq ▸ ha h⟩
      · exact Or.inr ⟨hb h, heq ▸ hb h⟩
    exact (hK.prod hK).tendsto_nhdsSet_of_mapClusterPt hmem hS
      (((hu.prod hu).union (hv.prod hv)).mem_nhdsSet.mpr (Set.Subset.refl S))
  -- Once a late iterate enters U, no subsequent iterate can enter V.
  by_cases h : {x | MapClusterPt x atTop z} ⊆ B
  · exact Or.inr h
  obtain ⟨a, hcl, ha'⟩ := Set.not_subset.mp h
  obtain ⟨n, hn⟩ := eventually_atTop.mp he
  obtain ⟨m, hm, hmu⟩ := frequently_atTop.mp
    (mapClusterPt_iff_frequently.mp hcl U (hu.mem_nhds (ha ((hcover hcl).resolve_right ha')))) n
  have stay : ∀ k ≥ m, z k ∈ U := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hmu
    | succ k hk ih =>
      rcases hn k (hm.trans hk) with h | h
      · exact h.2
      · exact (Set.disjoint_left.mp huv ih h.1).elim
  left
  intro b hcl'
  apply (hcover hcl').resolve_right
  intro hB'
  obtain ⟨k, hk, hkv⟩ := frequently_atTop.mp
    (mapClusterPt_iff_frequently.mp hcl' V (hv.mem_nhds (hb hB'))) m
  exact Set.disjoint_left.mp huv (stay k hk) hkv
