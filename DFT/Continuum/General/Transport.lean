/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.General.CoordinateScaling

/-!
# Two-electron Coulomb transport and strong coupling

## Main results

* `trialPlan` realizes both marginals of a fixed-density trial and excludes collisions.
* `strongCoupling` bounds the strong-coupling and dilute limits by the transport cost.

Roadmap F7 approved by Miguel on 2026-12-15.
-/

noncomputable section

namespace DFT.Continuum.General.Scaling

open MeasureTheory QM.ManyBody.CoordinateScaling QM.ManyBody.Marginal Filter
open scoped Topology

variable {d : ℕ} {ρ : Site d → ℝ}

/-- The two-body cost, evaluated off the diagonal by every admissible plan. -/
def repulsion (x : Config d 2) := (PairKernel.coulomb d).value (x 0) (x 1)

/-- A finite-cost coupling of the two one-particle probabilities. -/
structure Plan (ρ : Site d → ℝ) where
  law : Measure (Config d 2)
  prob : IsProbabilityMeasure law
  marginal : ∀ (i : Fin 2) (s : Set (Site d)), MeasurableSet s →
    law {x | x i ∈ s} = ENNReal.ofReal (∫ y in s, ρ y / 2)
  distinct : ∀ᵐ x ∂law, x 0 ≠ x 1
  finite : Integrable repulsion law

/-- Two-electron spinless Coulomb search space. -/
abbrev Two (ρ : Site d → ℝ) := Trial 1 (PairKernel.coulomb d) ρ

private def swapPair := reindex (d := d) (Equiv.swap (0 : Fin 2) 1)

private lemma swap_apply (x : Config d 2) :
    swapPair x 0 = x 1 ∧ swapPair x 1 = x 0 := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ => Site d) (Equiv.swap (0 : Fin 2) 1) x
  exact ⟨by simpa [swapPair, reindex] using h 1, by simpa [swapPair, reindex] using h 0⟩

private def mass (u : Two ρ) (x : Config d 2) := ‖u.val.wave x‖ ^ 2

private lemma mass_int (u : Two ρ) : Integrable (mass u) := by
  apply MemLp.integrable_norm_pow (p := 2) _ (by decide)
  simpa using Lp.memLp u.val.wave

private lemma anti (u : Two ρ) :
    ∀ᵐ x ∂volume, u.val.wave (swapPair x) = -u.val.wave x := by
  simpa [swapPair, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)] using
    u.val.antisymm (Equiv.swap 0 1)

private lemma equal_marginals (u : Two ρ) :
    coordMarginal (μ := volume) 0 (mass u) =ᵐ[volume]
      coordMarginal (μ := volume) 1 (mass u) := by
  have h : mass u =ᵐ[volume] (fun x => mass u (swapPair x)) := by
    filter_upwards [anti u] with x hx
    simp [mass, hx]
  refine (coordMarginal_congr (μ := volume) 0 h).trans (Eventually.of_forall ?_)
  intro x
  unfold coordMarginal
  apply integral_congr_ae
  filter_upwards with z
  apply congrArg (mass u)
  change swapPair (Fin.insertNth 0 x z) = Fin.insertNth 1 x z
  funext i
  fin_cases i
  · exact (swap_apply _).1
  · exact (swap_apply _).2

private lemma half (u : Two ρ) (i : Fin 2) :
    coordMarginal (μ := volume) i (mass u) =ᵐ[volume] fun y => ρ y / 2 := by
  have h := u.property.1
  filter_upwards [h, equal_marginals u] with y hy he
  simp only [FormState.density, totalDensity, Fintype.sum_prod_type, Fintype.sum_unique] at hy
  change ∑ j : Fin 2, coordMarginal (μ := volume) j (mass u) y = ρ y at hy
  rw [Fin.sum_univ_two] at hy
  change coordMarginal (μ := volume) 0 (mass u) y + coordMarginal (μ := volume) 1 (mass u) y =
    ρ y at hy
  rw [← hy, ← he, add_self_div_two]
  fin_cases i
  · rfl
  · exact he.symm

private def pairMeasure (u : Two ρ) : Measure (Config d 2) :=
  volume.withDensity fun x => ENNReal.ofReal (mass u x)

private lemma marginal_mass (u : Two ρ) (i : Fin 2) (s : Set (Site d)) (hs : MeasurableSet s) :
    pairMeasure u {x | x i ∈ s} = ENNReal.ofReal (∫ y in s, ρ y / 2) := by
  have ht : MeasurableSet {x : Config d 2 | x i ∈ s} := (measurable_pi_apply i) hs
  rw [pairMeasure, withDensity_apply _ ht, ← ofReal_integral_eq_lintegral_ofReal
    (mass_int u).integrableOn (ae_of_all _ fun _ => sq_nonneg _)]
  congr 1
  rw [← integral_indicator ht, ← integral_indicator hs]
  refine ((coord_int (μ := volume) i ((mass_int u).indicator ht)).2.symm).trans ?_
  apply integral_congr_ae
  filter_upwards [half u i] with y hy
  rw [Set.indicator, ← hy]
  unfold coordMarginal
  split_ifs with h
  · apply integral_congr_ae
    filter_upwards with z
    apply Set.indicator_of_mem
    change (Fin.insertNth i y z : Config d 2) i ∈ s
    simpa using h
  · apply integral_eq_zero_of_ae
    filter_upwards with z
    apply Set.indicator_of_notMem
    change (Fin.insertNth i y z : Config d 2) i ∉ s
    simpa using h

private lemma prob_mass (u : Two ρ) : IsProbabilityMeasure (pairMeasure u) := by
  constructor
  rw [pairMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (mass_int u) (ae_of_all _ fun _ => sq_nonneg _)]
  have he : (∫ x, mass u x) = ‖u.val.wave‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (x := u.val.wave), L2.inner_def]
    simp only [real_inner_self_eq_norm_sq, mass]
  simp [he, u.val.normalized]

private lemma off_diagonal (u : Two ρ) : ∀ᵐ x ∂pairMeasure u, x 0 ≠ x 1 := by
  refine (ae_withDensity_iff' (mass_int u).aemeasurable.ennreal_ofReal).2 ?_
  filter_upwards [anti u] with x hx
  intro hn he
  have h : swapPair x = x := by
    funext j
    fin_cases j
    · exact (swap_apply _).1.trans he.symm
    · exact (swap_apply _).2.trans he
  rw [h] at hx
  have hz : u.val.wave x = 0 := by linear_combination hx / 2
  exact hn (by simp [mass, hz])

private lemma integrand (u : Two ρ) (x : Config d 2) :
    (ENNReal.ofReal (mass u x)).toReal • repulsion x =
      u.val.interactionIntegrand (PairKernel.coulomb d) x := by
  have h0 : Finset.Iio (0 : Fin 2) = ∅ := by decide
  have h1 : Finset.Iio (1 : Fin 2) = {0} := by decide
  simp [mass, repulsion, FormState.interactionIntegrand,
    PairKernel.potential, Fin.sum_univ_two, h0, h1, mul_comm]

/-- Joint probability distribution of the two electrons in a trial state. -/
def trialPlan (u : Two ρ) : Plan ρ where
  law := pairMeasure u
  prob := prob_mass u
  marginal := marginal_mass u
  distinct := off_diagonal u
  finite := by
    apply (integrable_withDensity_iff_integrable_smul₀'
      (mass_int u).aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
    simpa only [integrand] using u.property.2

/-- Expected interaction of a coupling. -/
def Plan.energy (p : Plan ρ) := ∫ x, repulsion x ∂p.law

theorem trialPlan_energy (u : Two ρ) :
    (trialPlan u).energy = u.val.interaction (PairKernel.coulomb d) := by
  change (∫ x, repulsion x ∂pairMeasure u) = _
  rw [pairMeasure, integral_withDensity_eq_integral_toReal_smul₀
    (mass_int u).aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ (integrand u))

/-- Optimal two-marginal Coulomb cost, allowing singular couplings. -/
def transport (ρ : Site d → ℝ) : ℝ := ⨅ p : Plan ρ, p.energy

/-- Interaction infimum over admissible quantum trials, without charging for gradients. -/
def interactionInf (ρ : Site d → ℝ) : ℝ :=
  ⨅ u : Two ρ, u.val.interaction (PairKernel.coulomb d)

theorem Plan.nonneg (p : Plan ρ) : 0 ≤ p.energy := by
  apply integral_nonneg
  intro x
  exact inv_nonneg.mpr (norm_nonneg _)

theorem transport_le (p : Plan ρ) : transport ρ ≤ p.energy :=
  ciInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact q.nonneg⟩ p

theorem transport_le_trial (u : Two ρ) :
    transport ρ ≤ u.val.interaction (PairKernel.coulomb d) :=
  (transport_le (trialPlan u)).trans_eq (trialPlan_energy u)

theorem interactionInf_le (u : Two ρ) :
    interactionInf ρ ≤ u.val.interaction (PairKernel.coulomb d) :=
  ciInf_le ⟨transport ρ, by rintro _ ⟨v, rfl⟩; exact transport_le_trial v⟩ u

variable [Nonempty (Two ρ)]

theorem transport_lower : transport ρ ≤ interactionInf ρ :=
  le_ciInf transport_le_trial

omit [Nonempty (Two ρ)] in
private lemma cost_lower {l : ℝ} (hl : 0 < l) (u : Two ρ) :
    l * interactionInf ρ ≤ cost 1 (PairKernel.coulomb d) ρ l u := by
  refine (mul_le_mul_of_nonneg_left (interactionInf_le u) hl.le).trans ?_
  exact le_add_of_nonneg_left (by unfold FormState.kinetic; positivity)

theorem scaled_lower {l : ℝ} (hl : 0 < l) :
    interactionInf ρ ≤ functional 1 (PairKernel.coulomb d) ρ l / l := by
  rw [le_div_iff₀ hl, mul_comm]
  exact le_ciInf (cost_lower hl)

omit [Nonempty (Two ρ)] in
private lemma scaled_upper {l : ℝ} (hl : 0 < l) (u : Two ρ) :
    functional 1 (PairKernel.coulomb d) ρ l / l ≤
      u.val.kinetic / l + u.val.interaction (PairKernel.coulomb d) := by
  have hb : BddBelow (Set.range (cost 1 (PairKernel.coulomb d) ρ l)) :=
    ⟨l * interactionInf ρ, by rintro _ ⟨v, rfl⟩; exact cost_lower hl v⟩
  refine (div_le_div_of_nonneg_right (ciInf_le hb u) hl.le).trans_eq ?_
  unfold cost
  field_simp

theorem coupling_limit :
    Tendsto (fun l => functional 1 (PairKernel.coulomb d) ρ l / l)
      atTop (𝓝 (interactionInf ρ)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with l hl
    exact ha.trans_le (scaled_lower hl)
  · intro b hb
    obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt hb
    have ht : Tendsto (fun l : ℝ => u.val.kinetic / l +
        u.val.interaction (PairKernel.coulomb d)) atTop
        (𝓝 (u.val.interaction (PairKernel.coulomb d))) := by
      simpa using (tendsto_const_nhds (x := u.val.kinetic) |>.div_atTop
        (tendsto_id (α := ℝ) (x := atTop))).add_const (u.val.interaction (PairKernel.coulomb d))
    filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hu)] with l hl he
    exact (scaled_upper hl u).trans_lt he

theorem dilute_limit :
    Tendsto (fun γ => functional 1 (PairKernel.coulomb d) (scaleDensity γ ρ) 1 / γ)
      (𝓝[>] 0) (𝓝 (interactionInf ρ)) := by
  refine (coupling_limit.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  change 0 < γ at hγ
  rw [functional_scale _ _ _ hγ, one_div, Function.comp_apply]
  field_simp

theorem recovery_iff :
    interactionInf ρ = transport ρ ↔ ∀ ε : ℝ, 0 < ε →
      ∃ u : Two ρ, u.val.interaction (PairKernel.coulomb d) < transport ρ + ε := by
  constructor
  · intro h ε hε
    exact exists_lt_of_ciInf_lt (show interactionInf ρ < transport ρ + ε by linarith)
  · intro hr
    refine le_antisymm (le_of_not_gt fun h => ?_) transport_lower
    obtain ⟨u, hu⟩ := hr _ (sub_pos.mpr h)
    linarith [interactionInf_le u]

/-- The Coulomb transport bound holds at every coupling and in both scaling limits. -/
theorem strongCoupling :
    transport ρ ≤ interactionInf ρ ∧
    (∀ l : ℝ, 0 < l → interactionInf ρ ≤ functional 1 (PairKernel.coulomb d) ρ l / l) ∧
    Tendsto (fun l => functional 1 (PairKernel.coulomb d) ρ l / l)
      atTop (𝓝 (interactionInf ρ)) ∧
    Tendsto (fun γ => functional 1 (PairKernel.coulomb d) (scaleDensity γ ρ) 1 / γ)
      (𝓝[>] 0) (𝓝 (interactionInf ρ)) :=
  ⟨transport_lower, fun _ => scaled_lower, coupling_limit, dilute_limit⟩

end DFT.Continuum.General.Scaling
