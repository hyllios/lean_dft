/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.ConstrainedSearch

/-!
# Finite molecular ensembles and the pure-state convex envelope

## Main results

At fixed electron number the infimum of the mean internal energy over finite
mixtures with prescribed mean density is the greatest extended-real convex
minorant of the pure-state Levy–Lieb functional. Convexity is expressed by the
epigraph with real energy coordinates.
-/

noncomputable section

open MeasureTheory QM.Schrodinger.Kato

namespace DFT.Continuum.Coulomb

/-- Attainable mean densities and mean internal energies of finite ensembles
of normalized antisymmetric molecular H¹ trials. -/
def finiteMixturePairs (N : ℕ) : Set ((R3 →₁[volume] ℝ) × ℝ) :=
  {z | ∃ (s : Finset (MolecularFormTrial N)) (w : MolecularFormTrial N → ℝ),
    (∀ u ∈ s, 0 ≤ w u) ∧ s.sum w = 1 ∧
    (∑ u ∈ s, w u • u.densityL1) = z.1 ∧ (∑ u ∈ s, w u * u.internalEnergy) = z.2}

/-- The finite weighted sums of trial densities and energies form their convex hull. -/
theorem finiteMixturePairs_eq_convexHull (N : ℕ) :
    finiteMixturePairs N = convexHull ℝ (Set.range fun u : MolecularFormTrial N =>
      (u.densityL1, u.internalEnergy)) := by
  classical
  rw [convexHull_range_eq_exists_affineCombination]
  ext z
  constructor
  · rintro ⟨s, w, hw, hsum, hd, he⟩
    refine ⟨s, w, hw, hsum, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
    exact Prod.ext (by simpa [Prod.fst_sum] using hd) (by simpa [Prod.snd_sum] using he)
  · rintro ⟨s, w, hw, hsum, hz⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hz
    exact ⟨s, w, hw, hsum, by simpa [Prod.fst_sum] using congrArg Prod.fst hz,
      by simpa [Prod.snd_sum] using congrArg Prod.snd hz⟩

/-- Infimum of the mean internal energy at a prescribed L¹ density over finite ensembles.
An empty search has value `⊤`. -/
def finiteEnsembleLevyLieb (N : ℕ) (ρ : R3 →₁[volume] ℝ) : EReal :=
  ⨅ e : {r : ℝ // (ρ, r) ∈ finiteMixturePairs N}, (e.val : EReal)

private lemma ensemble_le_energy {N : ℕ} {ρ : R3 →₁[volume] ℝ} {e : ℝ}
    (h : (ρ, e) ∈ finiteMixturePairs N) : finiteEnsembleLevyLieb N ρ ≤ (e : EReal) :=
  iInf_le (fun z : {r : ℝ // (ρ, r) ∈ finiteMixturePairs N} => (z.val : EReal)) ⟨e, h⟩

private lemma ensemble_le_pure (N : ℕ) : finiteEnsembleLevyLieb N ≤ pureStateLevyLieb N := by
  intro ρ
  apply le_iInf
  intro ⟨u, hu⟩
  apply ensemble_le_energy
  rw [finiteMixturePairs_eq_convexHull]
  exact subset_convexHull ℝ _ ⟨u, Prod.ext (Lp.ext (u.coe_densityL1.trans hu)) rfl⟩

private lemma convex_ensemble_epigraph (N : ℕ) :
    Convex ℝ {z : (R3 →₁[volume] ℝ) × ℝ | finiteEnsembleLevyLieb N z.1 ≤ (z.2 : EReal)} := by
  rintro ⟨ρ, r⟩ hr ⟨σ, s⟩ hs a b ha hb hab
  change finiteEnsembleLevyLieb N (a • ρ + b • σ) ≤ ((a * r + b * s : ℝ) : EReal)
  by_contra! h
  obtain ⟨c, hc, hmix⟩ := EReal.exists_between_coe_real h
  let δ := c - (a * r + b * s)
  have hδ : 0 < δ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc)
  have approx (d : R3 →₁[volume] ℝ) (t : ℝ) (ht : finiteEnsembleLevyLieb N d ≤ (t : EReal)) :
      ∃ e : {v : ℝ // (d, v) ∈ finiteMixturePairs N}, (e.val : EReal) < (↑(t + δ) : EReal) := by
    apply iInf_lt_iff.mp
    exact ht.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hδ))
  obtain ⟨e, he⟩ := approx ρ r hr
  obtain ⟨f, hf⟩ := approx σ s hs
  have hconv : Convex ℝ (finiteMixturePairs N) := by
    rw [finiteMixturePairs_eq_convexHull]; exact convex_convexHull _ _
  have hpair := hconv e.property f.property ha hb hab
  have hcost : a * e.val + b * f.val ≤ c := calc
    _ ≤ a * (r + δ) + b * (s + δ) := add_le_add
      (mul_le_mul_of_nonneg_left (EReal.coe_lt_coe_iff.mp he).le ha)
      (mul_le_mul_of_nonneg_left (EReal.coe_lt_coe_iff.mp hf).le hb)
    _ = a * r + b * s + δ := by linear_combination δ * hab
    _ = c := by dsimp [δ]; ring
  exact hmix.not_ge ((ensemble_le_energy hpair).trans (EReal.coe_le_coe_iff.mpr hcost))

/-- The finite-ensemble search is the greatest convex extended-real functional
below the molecular pure-state Levy–Lieb functional, in pointwise order on L¹. -/
theorem finiteEnsembleLevyLieb_isGreatest (N : ℕ) :
    IsGreatest {G : (R3 →₁[volume] ℝ) → EReal | G ≤ pureStateLevyLieb N ∧
      Convex ℝ {z : (R3 →₁[volume] ℝ) × ℝ | G z.1 ≤ (z.2 : EReal)}}
      (finiteEnsembleLevyLieb N) := by
  refine ⟨⟨ensemble_le_pure N, convex_ensemble_epigraph N⟩, ?_⟩
  rintro G ⟨hG, hconv⟩ ρ
  apply le_iInf
  intro ⟨e, he⟩
  rw [finiteMixturePairs_eq_convexHull] at he
  apply convexHull_min _ hconv he
  rintro _ ⟨u, rfl⟩
  exact (hG u.densityL1).trans (iInf_le
    (fun z : {w : MolecularFormTrial N // w.density =ᵐ[volume] ⇑u.densityL1} =>
      (z.val.internalEnergy : EReal)) ⟨u, u.coe_densityL1.symm⟩)

end DFT.Continuum.Coulomb
