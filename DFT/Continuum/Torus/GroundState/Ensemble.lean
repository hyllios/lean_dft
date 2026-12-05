/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.GroundDensityHull

/-!
# Ground-state ensembles at a maximizing ring potential

## Main results

* `ring_ground_ensemble_realization` realizes the exact target at every maximizing potential.
* `ring_ensemble_v_representability` supplies both a mean-zero potential and its ensemble.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState

variable {n spin : ℕ}

private lemma near_ground_density_hull [Nonempty (UnitFermion n spin)]
    (W : RingInteraction n spin) (ρ : periodicSpace) (v : RingDual)
    (hv : ∀ w : RingDual, ringGroundEnergy W w ≤ ringGroundEnergy W v + (w - v) ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ρ ∈ closure (convexHull ℝ (stateDensity '' {u : UnitFermion n spin |
      internalEnergy W u + v (stateDensity u) ≤ ringGroundEnergy W v + ε})) := by
  classical
  by_contra hout
  obtain ⟨f, c, hc, hsep⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _).closure isClosed_closure hout
  let E := ringGroundEnergy W v
  let E₁ := ringGroundEnergy W (v + f)
  let d := ε + |E + c - E₁| + 1
  let t := ε / d
  have hd : 0 < d := by dsimp [d]; positivity
  have ht : 0 < t := div_pos hε hd
  have ht₁ : t ≤ 1 := (div_le_one hd).2 (by dsimp [d]; linarith [abs_nonneg (E + c - E₁)])
  have htd : t * d = ε := div_mul_cancel₀ _ hd.ne'
  have hcost : t * (ε + E + c - E₁) ≤ ε := by
    rw [← htd]
    apply mul_le_mul_of_nonneg_left _ ht.le
    dsimp [d]
    linarith [le_abs_self (E + c - E₁)]
  have low : E + t * c ≤ ringGroundEnergy W (v + t • f) := by
    apply le_ciInf
    intro u
    let q := stateDensity u
    let A := internalEnergy W u + v q
    change E + t * c ≤ internalEnergy W u + (v q + t * f q)
    by_cases h : A ≤ E + ε
    · have hq := hsep q (subset_closure (subset_convexHull ℝ _ ⟨u, h, rfl⟩))
      have hA : E ≤ A := ringGroundEnergy_le W v u
      dsimp only [A] at hA
      linarith [mul_le_mul_of_nonneg_left hq.le ht.le]
    · have hA : E + ε ≤ A := le_of_lt (lt_of_not_ge h)
      have hB : E₁ ≤ A + f q := by
        simpa [E₁, A, q, add_assoc] using ringGroundEnergy_le W (v + f) u
      have hmix := add_le_add (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left hB ht.le)
      dsimp only [A] at hmix
      linarith
  have hup := hv (v + t • f)
  rw [add_sub_cancel_left] at hup
  change _ ≤ E + t * f ρ at hup
  linarith [mul_lt_mul_of_pos_left hc ht]

open Filter Topology QM.ManyBody.Torus.Ring

private lemma mem_groundDensityHull [Nonempty (UnitFermion n spin)] (W : RingInteraction n spin)
    (ρ : periodicSpace) (v : RingDual)
    (hv : ∀ w : RingDual, ringGroundEnergy W w ≤ ringGroundEnergy W v + (w - v) ρ) :
    densityEmbedding ρ ∈ convexHull ℝ (groundDensities W v) := by
  by_contra hout
  obtain ⟨f, c, hc, hsep⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) (isCompact_groundDensityHull W v).isClosed hout
  let L : RingDual :=
    ⟨f.toLinearMap.comp densityEmbedding, f.continuous.comp densityEmbedding_continuous⟩
  let E := ringGroundEnergy W v
  let t (k : ℕ) := 1 / ((k : ℝ) + 1)
  have pick (k : ℕ) : ∃ u : UnitFermion n spin,
      internalEnergy W u + v (stateDensity u) ≤ E + t k ∧ L (stateDensity u) < c := by
    by_contra! h
    have near := near_ground_density_hull W ρ v hv (ε := t k) (by dsimp [t]; positivity)
    have sub : stateDensity '' {u : UnitFermion n spin |
        internalEnergy W u + v (stateDensity u) ≤ E + t k} ⊆ {d | c ≤ L d} := by
      rintro _ ⟨u, hu, rfl⟩
      exact h u hu
    have hcl := closure_minimal (convexHull_min sub (convex_halfSpace_ge L.toLinearMap.isLinear c))
      (isClosed_le continuous_const L.continuous)
    exact (not_le_of_gt hc) (hcl near)
  choose u hE hL using pick
  have hb (k) : internalEnergy W (u k) + v (stateDensity (u k)) ≤ E + 1 := by
    apply (hE k).trans
    apply add_le_add_right
    change 1 / ((k : ℝ) + 1) ≤ 1
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  obtain ⟨z, φ, hφ, hl⟩ := exists_subseq_of_ring_energy_le W v u hb
  have hmin : Tendsto (fun k => internalEnergy W (u k) + v (stateDensity (u k))) atTop (𝓝 E) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
      (fun k => ringGroundEnergy_le W v (u k)) hE
    simpa [t] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add E
  have he := ground_of_minimizing_limit W v (u ∘ φ) z hl (hmin.comp hφ.tendsto_atTop)
  have hspin : Tendsto (fun k => (u (φ k)).val.val) atTop (𝓝 z.val.val) := tendsto_pi_nhds.mpr hl
  have hd := densityPairing.continuous₂.continuousAt.tendsto.comp (hspin.prodMk_nhds hspin)
  have htest := f.continuous.continuousAt.tendsto.comp hd
  have hle : f (densityPairing z.val.val z.val.val) ≤ c := by
    apply le_of_tendsto' htest
    intro k
    change f (densityPairing (u (φ k)).val.val (u (φ k)).val.val) ≤ c
    rw [← densityEmbedding_diagonal]
    exact (hL _).le
  exact (not_lt_of_ge hle) (hsep _ (subset_convexHull ℝ _ ⟨z, he, rfl⟩))

/-- Every maximizing potential represents the prescribed density by a finite ensemble
of normalized antisymmetric ground states. The density equality is in periodic H¹. -/
theorem ring_ground_ensemble_realization (W : RingInteraction n spin) (ρ : periodicSpace)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t) (hm : ringIntegral ρ = (n + 1 : ℕ))
    (v : RingDual)
    (hv : IsGreatest (range fun w : RingDual => ringGroundEnergy W w - w ρ)
      (ringGroundEnergy W v - v ρ)) :
    ∃ m : ℕ, 0 < m ∧ ∃ (p : Fin m → ℝ) (u : Fin m → UnitFermion n spin),
      (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧
      (∀ i, internalEnergy W (u i) + v (stateDensity (u i)) = ringGroundEnergy W v) ∧
      ∑ i, p i • stateDensity (u i) = ρ := by
  obtain ⟨r, hr, _, htrial⟩ := local_fermion_trials n ρ hpos hm spin
  obtain ⟨u₀, _⟩ := htrial 0 (map_zero _) (by simpa using hr.le)
  let : Nonempty (UnitFermion n spin) := ⟨u₀⟩
  have hsuper (w : RingDual) : ringGroundEnergy W w ≤ ringGroundEnergy W v + (w - v) ρ := by
    have h : ringGroundEnergy W w - w ρ ≤ ringGroundEnergy W v - v ρ := hv.2 (mem_range_self w)
    change _ ≤ _ + (w ρ - v ρ)
    linarith
  obtain ⟨ι, _, z, p, hz, _, hp, hsum, hd⟩ :=
    eq_pos_convex_span_of_mem_convexHull (mem_groundDensityHull W ρ v hsuper)
  choose u hE hu using fun i => hz (mem_range_self i)
  have heq : ∑ i, p i • stateDensity (u i) = ρ := by
    apply densityEmbedding_injective
    simpa only [map_sum, map_smul, stateDensity, densityEmbedding_diagonal, hu] using hd
  have hn : 0 < Fintype.card ι := by
    cases isEmpty_or_nonempty ι with
    | inl h => simp at hsum
    | inr h => exact Fintype.card_pos
  let e := (Fintype.equivFin ι).symm
  exact ⟨_, hn, p ∘ e, u ∘ e, fun i => hp _, (e.sum_comp p).trans hsum, fun i => hE _,
    (e.sum_comp fun i => p i • stateDensity (u i)).trans heq⟩

/-- Every strictly positive periodic H¹ density of mass N has an interacting
ground-state ensemble for a potential pairing to zero with the constant one. -/
theorem ring_ensemble_v_representability (W : RingInteraction n spin) (ρ : periodicSpace)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t) (hm : ringIntegral ρ = (n + 1 : ℕ)) :
    ∃ v : RingDual, v ringOne = 0 ∧
    ∃ m : ℕ, 0 < m ∧ ∃ (p : Fin m → ℝ) (u : Fin m → UnitFermion n spin),
      (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧
      (∀ i, internalEnergy W (u i) + v (stateDensity (u i)) = ringGroundEnergy W v) ∧
      ∑ i, p i • stateDensity (u i) = ρ := by
  obtain ⟨v, h₀, hv⟩ := ring_lieb_maximum W ρ hpos hm
  exact ⟨v, h₀, ring_ground_ensemble_realization W ρ hpos hm v hv⟩

end DFT.Continuum.Torus.GroundState
