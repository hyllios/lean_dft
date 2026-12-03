/-
Copyright (c) 2026 Miguel A. L. Marques and Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Eigenvectors and energy cutoffs for a compact positive inverse

The construction of the basis from the individual eigenspaces adapts the real Hilbert-space
argument in Miguel A. L. Marques's `CompactEigenbasis` module.

## Main results

A compact positive injective operator on a complex Hilbert space admits an orthonormal eigenbasis
with positive reciprocal eigenvalues and finite energy sublevels. In a Hilbert basis with finite
energy sublevels, the corresponding finite-rank orthogonal projections converge strongly.
-/

open Filter Module Module.End Submodule Metric
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace ContinuousLinearMap

omit [CompleteSpace E] in
/-- Images of distinct unit eigenvectors above a positive threshold are uniformly separated. -/
private theorem finite_eigenvalue_ge {ι : Type*} (b : HilbertBasis ι ℂ E)
    (T : E →L[ℂ] E) (hc : IsCompactOperator T) (μ : ι → ℝ)
    (he : ∀ i, T (b i) = (μ i : ℂ) • b i) {δ : ℝ} (hδ : 0 < δ) :
    {i | δ ≤ μ i}.Finite := by
  classical
  by_contra hinf
  let s := Set.Infinite.natEmbedding _ hinf
  let j (n : ℕ) : ι := (s n).1
  obtain ⟨K, hK, hk⟩ := hc.image_closedBall_subset_compact (f := T.toLinearMap) 1
  have hmem (n : ℕ) : T (b (j n)) ∈ K :=
    hk ⟨b (j n), by simp [Metric.mem_closedBall, b.orthonormal.1], rfl⟩
  obtain ⟨_, _, φ, hφ, hconv⟩ := hK.tendsto_subseq hmem
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff'.mp hconv.cauchySeq δ hδ
  have hlt := hn (n + 1) (Nat.le_succ n)
  let i := j (φ (n + 1))
  let k := j (φ n)
  have hik : i ≠ k := fun h => (hφ (Nat.lt_succ_self n)).ne' (s.injective (Subtype.ext h))
  have hge : δ ≤ μ i := (s (φ (n + 1))).2
  have hh : inner ℂ (b i) (T (b i) - T (b k)) = μ i := by
    rw [he, he, inner_sub_right, inner_smul_right, inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal, orthonormal_iff_ite.mp b.orthonormal]
    simp [hik]
  have hbound := norm_inner_le_norm (𝕜 := ℂ) (b i) (T (b i) - T (b k))
  rw [hh, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hδ.trans_le hge),
    b.orthonormal.1, one_mul] at hbound
  change dist (T (b i)) (T (b k)) < δ at hlt
  rw [dist_eq_norm] at hlt
  exact (not_lt_of_ge (hge.trans hbound)) hlt

/-- A spectral resolution of a positive compact injective inverse. The energy parameter is the
reciprocal of its eigenvalue; a constant shift can be subtracted afterwards.
(statement pending approval) -/
theorem exists_hilbertBasis_reciprocal_eigenvalues (T : E →L[ℂ] E)
    (hc : IsCompactOperator T) (hs : T.IsSymmetric) (hi : Function.Injective T)
    (hp : ∀ x, 0 ≤ (inner ℂ x (T x)).re) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ E) (e : ι → ℝ),
      (∀ i, 0 < e i) ∧ (∀ i, T (b i) = ((e i)⁻¹ : ℂ) • b i) ∧
      ∀ L : ℝ, {i | e i ≤ L}.Finite := by
  classical
  let Eig := {μ₀ : ℂ // HasEigenvalue (T : End ℂ E) μ₀}
  let V (μ₀ : Eig) := eigenspace (T : End ℂ E) (μ₀ : ℂ)
  have hne (μ₀ : Eig) : (μ₀ : ℂ) ≠ 0 := by
    intro hz
    obtain ⟨v, hv, hnv⟩ := μ₀.2.exists_hasEigenvector
    rw [hz, mem_genEigenspace_one, zero_smul] at hv
    exact hnv (hi (hv.trans (map_zero T).symm))
  have hreal (μ₀ : Eig) : ((μ₀.1.re : ℝ) : ℂ) = μ₀.1 :=
    RCLike.conj_eq_iff_re.mp (hs.conj_eigenvalue_eq_self μ₀.2)
  have hpos (μ₀ : Eig) : 0 < μ₀.1.re := by
    have hev : HasEigenvalue (T : End ℂ E) (μ₀.1.re : ℂ) := (hreal μ₀).symm ▸ μ₀.2
    have hn := eigenvalue_nonneg_of_nonneg hev hp
    exact lt_of_le_of_ne hn fun h => hne μ₀ (by rw [← hreal μ₀, ← h]; simp)
  let d (μ₀ : Eig) := finrank ℂ (V μ₀)
  let ob (μ₀ : Eig) : OrthonormalBasis (Fin (d μ₀)) ℂ (V μ₀) :=
    haveI := T.finite_dimensional_eigenspace hc μ₀.1 (hne μ₀)
    stdOrthonormalBasis ℂ (V μ₀)
  let Idx := Σ μ₀ : Eig, Fin (d μ₀)
  let v (i : Idx) : E := ob i.1 i.2
  have hv : Orthonormal ℂ v :=
    ((hs.orthogonalFamily_eigenspaces).comp (Subtype.val_injective (p := fun μ₀ =>
      HasEigenvalue (T : End ℂ E) μ₀))).orthonormal_sigma_orthonormal fun μ₀ => (ob μ₀).orthonormal
  have hdense : (span ℂ (Set.range v))ᗮ = ⊥ := by
    have hle : (⨆ μ₀, eigenspace (T : End ℂ E) μ₀) ≤ span ℂ (Set.range v) := by
      refine iSup_le fun μ₀ => ?_
      by_cases hμ₀ : HasEigenvalue (T : End ℂ E) μ₀
      · intro x hx
        let μ₀' : Eig := ⟨μ₀, hμ₀⟩
        have heq := congrArg Subtype.val ((ob μ₀').sum_repr (⟨x, hx⟩ : V μ₀'))
        have hx' : x = ∑ j, (ob μ₀').repr ⟨x, hx⟩ j • v ⟨μ₀', j⟩ := by
          simpa [v] using heq.symm
        rw [hx']
        exact sum_mem fun j _ => smul_mem _ _ (subset_span ⟨⟨μ₀', j⟩, rfl⟩)
      · rw [hasEigenvalue_iff, not_not] at hμ₀
        rw [hμ₀]
        exact bot_le
    exact eq_bot_iff.mpr ((orthogonal_le hle).trans
      (orthogonalComplement_iSup_eigenspaces_eq_bot hc hs).le)
  let b : HilbertBasis Idx ℂ E := HilbertBasis.mkOfOrthogonalEqBot hv hdense
  have hb : ⇑b = v := HilbertBasis.coe_mkOfOrthogonalEqBot _ _
  let μ (i : Idx) := i.1.1.re
  have he (i : Idx) : T (b i) = (μ i : ℂ) • b i := by
    have h := (ob i.1 i.2).2
    rw [mem_eigenspace_iff] at h
    rw [hb]
    change T (v i) = (i.1.1.re : ℂ) • v i
    rw [hreal]
    exact h
  refine ⟨Idx, b, fun i => (μ i)⁻¹, fun i => inv_pos.mpr (hpos i.1), ?_, ?_⟩
  · intro i
    simpa using he i
  · intro L
    by_cases hL : 0 < L
    · refine (finite_eigenvalue_ge b T hc μ he (inv_pos.mpr hL)).subset ?_
      intro i hiL
      exact (inv_anti₀ (inv_pos.mpr (hpos i.1)) hiL).trans_eq (inv_inv _)
    · refine Set.finite_empty.subset ?_
      intro i hiL
      exact False.elim (hL ((inv_pos.mpr (hpos i.1)).trans_le hiL))

end ContinuousLinearMap

namespace HilbertBasis

variable {ι : Type*} (b : HilbertBasis ι ℂ E) (e : ι → ℝ)

/-- The finite-energy spectral subspace at the inclusive threshold.
(statement pending approval) -/
noncomputable def energySubspace (L : ℝ) : Submodule ℂ E :=
  span ℂ (b '' {i | e i ≤ L})

/-- The energy subspace has finite dimension whenever its index set is finite.
(statement pending approval) -/
theorem finiteDimensional_energySubspace (L : ℝ) (hf : {i | e i ≤ L}.Finite) :
    FiniteDimensional ℂ (b.energySubspace e L) := by
  exact FiniteDimensional.span_of_finite ℂ (hf.image b)

/-- The orthogonal spectral projection onto the span of basis vectors of energy at most `L`.
(statement pending approval) -/
noncomputable def energyProjection (hf : ∀ L : ℝ, {i | e i ≤ L}.Finite) (L : ℝ) : E →L[ℂ] E :=
  letI := b.finiteDimensional_energySubspace e L (hf L)
  (b.energySubspace e L).starProjection

variable (hf : ∀ L : ℝ, {i | e i ≤ L}.Finite)

/-- The projection is the finite partial sum of the Hilbert expansion.
(statement pending approval) -/
theorem energyProjection_apply (L : ℝ) (x : E) :
    b.energyProjection e hf L x = ∑ i ∈ (hf L).toFinset, b.repr x i • b i := by
  classical
  let := b.finiteDimensional_energySubspace e L (hf L)
  let S := (hf L).toFinset
  let v := ∑ i ∈ S, b.repr x i • b i
  change (b.energySubspace e L).starProjection x = v
  apply eq_starProjection_of_mem_of_inner_eq_zero
  · exact sum_mem fun i hi => smul_mem _ _ (subset_span ⟨i, (hf L).mem_toFinset.mp hi, rfl⟩)
  · suffices h : b.energySubspace e L ≤ (innerSL ℂ (x - v)).ker by
      exact fun w hw => h hw
    apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change inner ℂ (x - v) (b i) = 0
    rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero, ← b.repr_apply_apply]
    exact (b.orthonormal.inner_right_sum (b.repr x) ((hf L).mem_toFinset.mpr hi)).symm

/-- The energy cutoff keeps precisely the basis coefficients at or below its threshold. -/
theorem repr_energyProjection (L : ℝ) (x : E) (i : ι) :
    b.repr (b.energyProjection e hf L x) i = if e i ≤ L then b.repr x i else 0 := by
  classical
  rw [b.energyProjection_apply e hf, b.repr_apply_apply]
  by_cases hi : e i ≤ L
  · simp only [hi, ite_true]
    exact b.orthonormal.inner_right_sum _ ((hf L).mem_toFinset.mpr hi)
  · have hm : i ∉ (hf L).toFinset := fun h => hi ((hf L).mem_toFinset.mp h)
    simp [hi, inner_sum, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, hm]

/-- Strong convergence as the threshold increases. (statement pending approval) -/
theorem tendsto_energyProjection (x : E) :
    Tendsto (fun L : ℝ => b.energyProjection e hf L x) atTop (𝓝 x) := by
  simp_rw [b.energyProjection_apply e hf]
  apply (b.hasSum_repr x).comp
  apply Filter.tendsto_atTop_finset_of_monotone
  · intro L M h i hi
    exact (hf M).mem_toFinset.mpr (((hf L).mem_toFinset.mp hi : e i ≤ L).trans h)
  · exact fun i => ⟨e i, (hf (e i)).mem_toFinset.mpr (show e i ≤ e i from le_rfl)⟩

/-- Each cutoff commutes with a bounded symmetric operator diagonal in the same basis.
(statement pending approval) -/
theorem energyProjection_commute (T : E →L[ℂ] E) (hs : T.IsSymmetric)
    (μ : ι → ℝ) (hμ : ∀ i, T (b i) = (μ i : ℂ) • b i) (L : ℝ) (x : E) :
    T (b.energyProjection e hf L x) = b.energyProjection e hf L (T x) := by
  simp_rw [b.energyProjection_apply e hf, map_sum, map_smul, hμ, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  have h : inner ℂ (T (b i)) x = inner ℂ (b i) (T x) := hs (b i) x
  rw [b.repr_apply_apply, b.repr_apply_apply, ← h, hμ, inner_smul_left]
  simp [mul_comm]

end HilbertBasis
