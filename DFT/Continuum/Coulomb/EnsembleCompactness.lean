/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.FixedDensityCompact
import QM.ManyBody.DensityOperator
import Mathlib.Analysis.Convex.TotallyBounded

/-!
# Finite-dimensional approximation for bounded-energy molecular ensembles

## Main results

Strong L¹ convergence of the mean densities and a uniform bound on the mean
internal energies imply that a common finite-dimensional subspace captures
arbitrarily close to the entire probability of every ensemble. Their density
operators admit a trace-norm convergent subsequence.
-/

noncomputable section

open QuantumMechanics SpaceDHilbertSpace QM.Schrodinger.Kato QM.Schrodinger.HVZ
open MeasureTheory Filter Topology PhyslibAlpha.ProbabilisticTheory QM.ManyBody

namespace DFT.Continuum.Coulomb

private lemma kinetic_le_internal {N : ℕ} (u : MolecularFormTrial N) :
    formKinetic u.memH1 ≤ u.internalEnergy := by
  apply le_add_of_nonneg_right
  apply integral_nonneg
  intro x
  unfold MolecularTrial.repulsion
  positivity

/-- For every tolerance there is a single finite-dimensional subspace with mean
squared L² projection error below that tolerance for every ensemble in the sequence. -/
theorem exists_subspace_ensemble_approx {N : ℕ} (s : ℕ → Finset (MolecularFormTrial N))
    (w : ℕ → MolecularFormTrial N → ℝ) (hw : ∀ n, ∀ u ∈ s n, 0 ≤ w n u)
    (h1 : ∀ n, (s n).sum (w n) = 1) {ρ : R3 →₁[volume] ℝ}
    (hρ : Tendsto (fun n => ∑ u ∈ s n, w n u • u.densityL1) atTop (𝓝 ρ))
    {K : ℝ} (hE : ∀ n, ∑ u ∈ s n, w n u * u.internalEnergy ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Submodule ℂ (SpaceDHilbertSpace (N * 3))) (_ : FiniteDimensional ℂ V),
      ∀ n, ∑ u ∈ s n, w n u * (Metric.infDist u.state.val (V : Set _)) ^ 2 < ε := by
  classical
  let c := ((2 * Real.pi) ^ 2)⁻¹ * 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let M := 1 + c * max K 0
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := Real.sqrt (ε / (8 * M))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδM : δ ^ 2 * M = ε / 8 := by
    rw [show δ ^ 2 = ε / (8 * M) from Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨B, hB, hfin, ht⟩ := exists_region_mean_tail s w hw hρ (show 0 < ε / 8 by positivity)
  obtain ⟨U, hU, hloc⟩ := exists_subspace_regionCut hB hfin hδ
  obtain ⟨m, hm⟩ := eventually_atTop.mp ht
  let early := ((Finset.range m).biUnion s).image (fun u => u.state.val)
  let W := Submodule.span ℂ (early : Set (SpaceDHilbertSpace (N * 3)))
  let V := U ⊔ W
  let : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ early.finite_toSet
  refine ⟨V, inferInstanceAs (FiniteDimensional ℂ ↥(U ⊔ W)), ?_⟩
  intro n
  by_cases hn : n < m
  · have hzero u (hu : u ∈ s n) : Metric.infDist u.state.val (V : Set _) = 0 := by
      apply Metric.infDist_zero_of_mem
      apply (show W ≤ V from le_sup_right)
      exact Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr
        ⟨n, Finset.mem_range.mpr hn, hu⟩))
    rw [Finset.sum_eq_zero (fun u hu => by rw [hzero u hu]; simp)]
    exact hε
  have hk n : ∑ u ∈ s n, w n u * formKinetic u.memH1 ≤ max K 0 :=
    (Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (kinetic_le_internal u)
      (hw n u hu)).trans ((hE n).trans (le_max_left _ _))
  let tail (u : MolecularFormTrial N) := ‖u.state.val - regionCut hB u.state.val‖ ^ 2
  have hpoint (u : MolecularFormTrial N) :
      Metric.infDist u.state.val (V : Set _) ^ 2 ≤
        2 * tail u + 2 * δ ^ 2 * (1 + c * formKinetic u.memH1) := by
    obtain ⟨y, hy, he⟩ := hloc _ u.memH1
    rw [show ‖u.state.val‖ = 1 from u.normalized, one_pow, ← mul_assoc] at he
    have hdist := (Metric.infDist_le_dist_of_mem (x := u.state.val)
      (show y ∈ (V : Set _) from (show U ≤ V from le_sup_left) hy)).trans
      (dist_triangle _ (regionCut hB u.state.val) _)
    simp only [dist_eq_norm] at hdist
    have hsq := pow_le_pow_left₀ Metric.infDist_nonneg hdist 2
    dsimp only [tail, c]
    nlinarith [sq_nonneg
      (‖u.state.val - regionCut hB u.state.val‖ - ‖regionCut hB u.state.val - y‖)]
  have heq : ∑ u ∈ s n, w n u * (2 * tail u + 2 * δ ^ 2 * (1 + c * formKinetic u.memH1)) =
      2 * (∑ u ∈ s n, w n u * tail u) + 2 * δ ^ 2 *
        ((s n).sum (w n) + c * ∑ u ∈ s n, w n u * formKinetic u.memH1) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, mul_add, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    ring
  have htot := Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hpoint u) (hw n u hu)
  rw [heq, h1] at htot
  have hbound : 1 + c * (∑ u ∈ s n, w n u * formKinetic u.memH1) ≤ M :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (hk n) hc)
  have htail : ∑ u ∈ s n, w n u * tail u < ε / 8 := hm n (by omega)
  nlinarith [mul_le_mul_of_nonneg_left hbound (show 0 ≤ 2 * δ ^ 2 by positivity)]

/-- The density operator of a finite ensemble, in the trace norm. -/
def mixtureOperator {N : ℕ} (s : Finset (MolecularFormTrial N)) (w : MolecularFormTrial N → ℝ) :
    TraceClass (SpaceDHilbertSpace (N * 3)) := ∑ u ∈ s, w u • vectorDensity u.state.val

/-- A continuous real linear functional evaluates a mixture by averaging its pure-state values. -/
lemma map_mixtureOperator {N : ℕ} (s : Finset (MolecularFormTrial N))
    (w : MolecularFormTrial N → ℝ) (A : TraceClass (SpaceDHilbertSpace (N * 3)) →L[ℝ] ℝ) :
    A (mixtureOperator s w) = ∑ u ∈ s, w u * A (vectorDensity u.state.val) := by
  simp only [mixtureOperator, map_sum, map_smul, smul_eq_mul]

lemma mixtureOperator_nonneg {N : ℕ} (s : Finset (MolecularFormTrial N))
    (w : MolecularFormTrial N → ℝ) (hw : ∀ u ∈ s, 0 ≤ w u) :
    0 ≤ (mixtureOperator s w).val := by
  change 0 ≤ (densityInclusion.restrictScalars ℝ) (mixtureOperator s w)
  rw [mixtureOperator, map_sum]
  apply Finset.sum_nonneg
  intro u hu
  rw [map_smul]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), ContinuousLinearMap.nonneg_iff_isPositive]
  exact (InnerProductSpace.isPositive_rankOne_self u.state.val).smul_of_nonneg
    (Complex.zero_le_real.mpr (hw u hu))

/-- Finite ensembles of uniformly bounded mean energy whose densities converge
in L¹ admit a subsequence converging in trace norm. -/
theorem exists_subseq_mixtureOperator {N : ℕ} (s : ℕ → Finset (MolecularFormTrial N))
    (w : ℕ → MolecularFormTrial N → ℝ) (hw : ∀ n, ∀ u ∈ s n, 0 ≤ w n u)
    (h1 : ∀ n, (s n).sum (w n) = 1) {ρ : R3 →₁[volume] ℝ}
    (hρ : Tendsto (fun n => ∑ u ∈ s n, w n u • u.densityL1) atTop (𝓝 ρ))
    {K : ℝ} (hE : ∀ n, ∑ u ∈ s n, w n u * u.internalEnergy ≤ K) :
    ∃ (D : TraceClass (SpaceDHilbertSpace (N * 3))) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => mixtureOperator (s (φ n)) (w (φ n))) atTop (𝓝 D) := by
  classical
  let X n := mixtureOperator (s n) (w n)
  have ht : TotallyBounded (Set.range X) := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    let δ := ε / 8
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨V, hV, hproj⟩ := exists_subspace_ensemble_approx s w hw h1 hρ hE (sq_pos_of_pos hδ)
    let ball := Metric.closedBall (0 : V) 1
    let F (v : V) := vectorDensity v.val
    let C := convexHull ℝ (F '' ball)
    have hc : TotallyBounded C := ((isCompact_closedBall (0 : V) 1).image
      (continuous_vectorDensity.comp continuous_subtype_val)).totallyBounded.convexHull
    obtain ⟨t, htf, htn⟩ := Metric.totallyBounded_iff.mp hc (ε / 2) (by positivity)
    refine ⟨t, htf, ?_⟩
    rintro _ ⟨n, rfl⟩
    let p (u : MolecularFormTrial N) := V.orthogonalProjectionOnto u.state.val
    let Y := ∑ u ∈ s n, w n u • F (p u)
    have hp u : ‖p u‖ ≤ 1 := (V.norm_orthogonalProjectionOnto_apply_le _).trans
      (show ‖(u : MolecularFormTrial N).state.val‖ = 1 from u.normalized).le
    have hy : Y ∈ C := (convex_convexHull ℝ _).sum_mem (hw n) (h1 n) fun u _ =>
      subset_convexHull ℝ _ ⟨p u, by simpa [ball] using hp u, rfl⟩
    have hdiff u : ‖u.state.val - (p u).val‖ = Metric.infDist u.state.val (V : Set _) := by
      simpa only [dist_eq_norm, Submodule.starProjection_apply] using
        V.dist_starProjection_eq_infDist _
    let d (u : MolecularFormTrial N) := Metric.infDist u.state.val (V : Set _)
    have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s n) (r := fun u => w n u * d u)
      (hw n) (g := fun u => w n u * d u ^ 2)
      (fun u hu => mul_nonneg (hw n u hu) (sq_nonneg _)) (fun u _ => by ring_nf; rfl)
    rw [h1, one_mul] at hCS
    have hsmall : (∑ u ∈ s n, w n u * d u) < δ :=
      lt_of_pow_lt_pow_left₀ 2 hδ.le (hCS.trans_lt (hproj n))
    have hclose : dist (X n) Y ≤ 2 * ∑ u ∈ s n, w n u * d u := by
      rw [dist_eq_norm, Finset.mul_sum]
      change ‖(∑ u ∈ s n, _) - ∑ u ∈ s n, _‖ ≤ _
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw n u hu)]
      have hb := norm_vectorDensity_sub_le u.state.val (p u).val
      rw [hdiff, show ‖u.state.val‖ = 1 from u.normalized] at hb
      calc
        _ ≤ w n u * ((1 + ‖p u‖) * d u) := mul_le_mul_of_nonneg_left hb (hw n u hu)
        _ ≤ w n u * (2 * d u) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith [hp u]) Metric.infDist_nonneg) (hw n u hu)
        _ = _ := by ring
    obtain ⟨y, hy'⟩ := Set.mem_iUnion.mp (htn hy)
    obtain ⟨hyt, hyd⟩ := Set.mem_iUnion.mp hy'
    refine Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hyt, ?_⟩⟩
    apply Metric.mem_ball.mpr
    have := Metric.mem_ball.mp hyd
    change dist Y y < ε / 2 at this
    dsimp only [δ] at hsmall
    linarith [dist_triangle (X n) Y y]
  have hcompact := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨ht.closure, isClosed_closure.isComplete⟩
  obtain ⟨D, _, φ, hφ, hD⟩ := hcompact.tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self n))
  exact ⟨D, φ, hφ, hD⟩

end DFT.Continuum.Coulomb
