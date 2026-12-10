/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.EnsembleRecovery

/-!
# The closed epigraph of the molecular ensemble constrained search

## Main results

The epigraph on L¹ is the closed convex hull of the pure-state epigraph. Every
finite value of the countable-ensemble functional is attained.
-/

noncomputable section

open MeasureTheory Filter Topology QM.Schrodinger.Kato
open scoped Pointwise

namespace DFT.Continuum.Coulomb

private abbrev Density := R3 →₁[volume] ℝ
variable {N : ℕ}

/-- A countable probability mixture with the stated density and finite mean energy. -/
def IsEnsemblePair (N : ℕ) (ρ : Density) (e : ℝ) : Prop :=
  ∃ (u : ℕ → MolecularFormTrial N) (p : ℕ → ℝ), (∀ i, 0 ≤ p i) ∧ HasSum p 1 ∧
    HasSum (fun i => p i • (u i).densityL1) ρ ∧ HasSum (fun i => p i * (u i).internalEnergy) e

/-- The countable-ensemble Levy–Lieb functional, including empty searches. -/
def ensembleLevyLieb (N : ℕ) (ρ : Density) : EReal :=
  ⨅ e : {r : ℝ // IsEnsemblePair N ρ r}, (e.val : EReal)

private def pureEpi (N : ℕ) : Set (Density × ℝ) :=
  {z | pureStateLevyLieb N z.1 ≤ (z.2 : EReal)}

private def ray : Set (Density × ℝ) := {z | z.1 = 0 ∧ 0 ≤ z.2}

private lemma convex_ray : Convex ℝ ray := by
  rintro ⟨x, r⟩ ⟨hx, hr⟩ ⟨y, s⟩ ⟨hy, hs⟩ a b ha hb _
  change x = 0 at hx
  change y = 0 at hy
  exact ⟨by simp [hx, hy], add_nonneg (mul_nonneg ha hr) (mul_nonneg hb hs)⟩

private lemma hull_pureEpi (N : ℕ) : convexHull ℝ (pureEpi N) = finiteMixturePairs N + ray := by
  rw [finiteMixturePairs_eq_convexHull, ← convex_ray.convexHull_eq, ← convexHull_add]
  congr 1
  ext ⟨ρ, r⟩
  constructor
  · intro h
    change pureStateLevyLieb N ρ ≤ (r : EReal) at h
    obtain ⟨u, hu, hmin⟩ := exists_fixedDensity_minimizer (N := N)
      (ρ := (ρ : R3 → ℝ)) (by
        by_contra hn
        exact (h.trans_lt (EReal.coe_lt_top r)).ne ((pureStateLevyLieb_eq_top_iff N ρ).2 hn))
    have hle : (u.internalEnergy : EReal) ≤ pureStateLevyLieb N ρ := by
      apply le_iInf
      intro ⟨v, hv⟩
      exact EReal.coe_le_coe_iff.mpr (hmin.2 ⟨v, hv, rfl⟩)
    have hd : u.densityL1 = ρ := Lp.ext (u.coe_densityL1.trans hu)
    refine ⟨_, ⟨u, rfl⟩, (0, r-u.internalEnergy), ⟨rfl, sub_nonneg.mpr (EReal.coe_le_coe_iff.mp
      (hle.trans h))⟩, Prod.ext ?_ ?_⟩
    · simpa using hd
    · change u.internalEnergy + (r-u.internalEnergy) = r
      ring
  · rintro ⟨_, ⟨u, rfl⟩, ⟨y, t⟩, ⟨hy, ht⟩, heq⟩
    change y = 0 at hy
    have hd : u.densityL1 = ρ := by simpa [hy] using congrArg Prod.fst heq
    have he : u.internalEnergy + t = r := congrArg Prod.snd heq
    apply le_trans (iInf_le (fun z : {w : MolecularFormTrial N // w.density =ᵐ[volume] ⇑ρ} =>
      (z.val.internalEnergy : EReal)) ⟨u, hd ▸ u.coe_densityL1.symm⟩)
    exact EReal.coe_le_coe_iff.mpr (by linarith)

private lemma pair_mem_hull_closure {ρ : Density} {e r : ℝ} (h : IsEnsemblePair N ρ e)
    (her : e ≤ r) : (ρ, r) ∈ closure (convexHull ℝ (pureEpi N)) := by
  obtain ⟨u, p, hp, h1, hd, hE⟩ := h
  have ht := (tendsto_truncatedEnsemblePair u hp h1 hE).add
    (tendsto_const_nhds (x := ((0 : Density), r-e)))
  rw [hd.tsum_eq] at ht
  have heq : (ρ, e) + ((0 : Density), r-e) = (ρ, r) := Prod.ext (add_zero _) (by dsimp; ring)
  rw [heq] at ht
  apply mem_closure_of_tendsto ht
  rw [hull_pureEpi]
  exact Eventually.of_forall fun n => Set.add_mem_add (truncatedEnsemblePair_mem u hp h1 n)
    (show ((0 : Density), r-e) ∈ ray from ⟨rfl, sub_nonneg.mpr her⟩)

private lemma recover_epigraph {ρ : Density} {r : ℝ} (h : (ρ, r) ∈ closure (convexHull ℝ (pureEpi N))) :
    ∃ e ≤ r, IsEnsemblePair N ρ e := by
  classical
  rw [hull_pureEpi] at h
  obtain ⟨z, hz, ht⟩ := mem_closure_iff_seq_limit.mp h
  have repr (n : ℕ) : ∃ (s : Finset (MolecularFormTrial N)) (w : MolecularFormTrial N → ℝ),
      (∀ u ∈ s, 0 ≤ w u) ∧ s.sum w = 1 ∧ (∑ u ∈ s, w u • u.densityL1) = (z n).1 ∧
      (∑ u ∈ s, w u * u.internalEnergy) ≤ (z n).2 := by
    obtain ⟨⟨d, e⟩, ⟨s, w, hw, h1, hd, he⟩, ⟨y, t⟩, ⟨hy, ht⟩, hz⟩ := hz n
    change y = 0 at hy
    refine ⟨s, w, hw, h1, hd.trans (by simpa [hy] using congrArg Prod.fst hz), ?_⟩
    have hh : e + t = (z n).2 := congrArg Prod.snd hz
    exact he.le.trans (by linarith)
  choose s w hw h1 hd he using repr
  have htz : Tendsto (fun n => (z n).2) atTop (𝓝 r) := (continuous_snd.tendsto _).comp ht
  have htd : Tendsto (fun n => (z n).1) atTop (𝓝 ρ) := (continuous_fst.tendsto _).comp ht
  obtain ⟨K, hK⟩ := htz.bddAbove_range
  obtain ⟨u, p, e, hp, hp1, hρ, hE, hle⟩ := exists_countableEnsemble_of_tendsto s w hw h1
    (by simpa only [hd] using htd) (fun n => (he n).trans (hK ⟨n, rfl⟩))
  refine ⟨e, hle.trans ?_, u, p, hp, hp1, hρ, hE⟩
  rw [← htz.liminf_eq]
  apply liminf_le_liminf (Eventually.of_forall he) ?_ ?_
  · refine ⟨0, ?_⟩
    change ∀ᶠ n in atTop, 0 ≤ ∑ v ∈ s n, w n v * v.internalEnergy
    refine Eventually.of_forall fun n => Finset.sum_nonneg fun v hv => mul_nonneg (hw n v hv) ?_
    apply add_nonneg
    · unfold QM.Schrodinger.HVZ.formKinetic
      positivity
    · apply integral_nonneg
      intro x
      unfold MolecularTrial.repulsion
      positivity
  · exact htz.isBoundedUnder_le.isCobounded_flip

private lemma mem_closed_hull_of_le {ρ : Density} {r : ℝ}
    (h : ensembleLevyLieb N ρ ≤ (r : EReal)) : (ρ, r) ∈ closure (convexHull ℝ (pureEpi N)) := by
  let C := closure (convexHull ℝ (pureEpi N))
  have hs : IsClosed {t : ℝ | (ρ, t) ∈ C} :=
    isClosed_closure.preimage (continuous_const.prodMk continuous_id)
  have hi : Set.Ioi r ⊆ {t : ℝ | (ρ, t) ∈ C} := by
    intro t ht
    obtain ⟨⟨e, he⟩, hlt⟩ := iInf_lt_iff.mp (h.trans_lt (EReal.coe_lt_coe_iff.mpr ht))
    exact pair_mem_hull_closure he (EReal.coe_lt_coe_iff.mp hlt).le
  exact closure_minimal hi hs (by simp)

/-- The real-height epigraph of the countable search in the strong L¹ topology. -/
theorem ensembleLevyLieb_epigraph (N : ℕ) :
    {z : Density × ℝ | ensembleLevyLieb N z.1 ≤ (z.2 : EReal)} =
      closure (convexHull ℝ {z : Density × ℝ | pureStateLevyLieb N z.1 ≤ (z.2 : EReal)}) := by
  ext ⟨ρ, r⟩
  refine ⟨mem_closed_hull_of_le, fun h => ?_⟩
  obtain ⟨e, he, hp⟩ := recover_epigraph h
  exact (iInf_le (fun v : {r : ℝ // IsEnsemblePair N ρ r} => (v.val : EReal))
    ⟨e, hp⟩).trans (EReal.coe_le_coe_iff.mpr he)

/-- At every finite value a countable ensemble realizes the infimum. -/
theorem ensembleLevyLieb_attained {ρ : Density} {r : ℝ} (h : ensembleLevyLieb N ρ = (r : EReal)) :
    IsEnsemblePair N ρ r := by
  obtain ⟨e, he, hp⟩ := recover_epigraph (mem_closed_hull_of_le h.le)
  have hle := iInf_le (fun v : {r : ℝ // IsEnsemblePair N ρ r} => (v.val : EReal)) ⟨e, hp⟩
  change ensembleLevyLieb N ρ ≤ (e : EReal) at hle
  rw [h] at hle
  rwa [le_antisymm he (EReal.coe_le_coe_iff.mp hle)] at hp

end DFT.Continuum.Coulomb
