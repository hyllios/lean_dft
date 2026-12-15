/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import ForMathlib.Analysis.Matrix.DiagonalInverse
import QM.ManyBody.BoseMode

/-!
# Displaced thermal data summed over all mode occupations

## Main results

* `normalized_modes` and `thermal_data` sum the product distribution and
  site observables over the unrestricted occupation vectors.
-/

namespace DFT.Lattice.Bridge.BoseLattice

open Matrix Matrix.Spectral QM.ManyBody.BoseMode Filter Topology
open scoped ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T A : Matrix ι ι ℂ}
  {β ε : ℝ} {d : ι → ℝ}

omit [DecidableEq ι] in
lemma product_sum {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hn : ∀ i m, 0 ≤ f i m) (hs : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun m : ι → ℕ ↦ ∏ i, f i (m i)) (∏ i, a i) := by
  classical
  let box (N : ℕ) := Fintype.piFinset fun _ : ι ↦ Finset.range N
  have ht : Tendsto (fun N ↦ ∑ m ∈ box N, ∏ i, f i (m i)) atTop (𝓝 (∏ i, a i)) := by
    simpa only [Finset.prod_univ_sum, box] using
      tendsto_finsetProd Finset.univ (fun i _ ↦ (hs i).tendsto_sum_nat)
  have hp (m : ι → ℕ) : 0 ≤ ∏ i, f i (m i) := Finset.prod_nonneg fun i _ ↦ hn _ _
  apply hasSum_of_isLUB_of_nonneg _ hp
  constructor
  · rintro _ ⟨s, rfl⟩
    have hu : ∀ᶠ N in atTop, ∀ m ∈ s, m ∈ box N := by
      refine (eventually_all_finset s).mpr fun m _ ↦ ?_
      simp only [box, Fintype.mem_piFinset, Finset.mem_range, eventually_all]
      exact fun i ↦ eventually_gt_atTop (m i)
    apply ge_of_tendsto ht
    filter_upwards [hu] with N hN
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun {m} hm ↦ hN m hm) (fun m _ _ ↦ hp m)
  · intro b hb
    exact le_of_tendsto ht (Eventually.of_forall fun N ↦ hb ⟨box N, rfl⟩)

/-- Probability of the occupation vector in the displaced normal modes. -/
def probability (β : ℝ) (e : ι → ℝ) (m : ι → ℕ) := ∏ k, weight β (e k) (m k)

omit [DecidableEq ι] in
theorem normalized_modes {e : ι → ℝ} (hb : 0 < β) (he : ∀ k, 0 < e k) :
    HasSum (probability β e) 1 := by
  unfold probability
  simpa only [Finset.prod_const_one] using product_sum (fun i m ↦ (weight_pos hb (he i) m).le)
    (fun i ↦ normalized hb (he i))

omit [DecidableEq ι] in
lemma occupations {e : ι → ℝ} (hb : 0 < β) (he : ∀ k, 0 < e k) (k : ι) :
    HasSum (fun m ↦ probability β e m * m k) (depletion β (e k)) := by
  classical
  let f (i : ι) (m : ℕ) := weight β (e i) m * (if i = k then (m : ℝ) else 1)
  have hf (i : ι) : HasSum (f i) (if i = k then depletion β (e i) else 1) := by
    by_cases h : i = k
    · simpa [h, f] using mean_number hb (he k)
    · simpa [h, f] using normalized hb (he i)
  have hp (i : ι) (m : ℕ) : 0 ≤ f i m :=
    mul_nonneg (weight_pos hb (he i) m).le (by split <;> positivity)
  simpa only [probability, f, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.mem_univ, ite_true] using product_sum hp hf

lemma site_expansion (hA : A.IsHermitian) (f : ℝ → ℝ) (i : ι) :
    site (cfc f A) i =
      ∑ k, f (hA.eigenvalues k) * ‖(hA.eigenvectorBasis k).ofLp i‖ ^ 2 := by
  rw [site, hA.cfc_eq_sum hA.eigenvectorBasis (E := hA.eigenvalues) (basis_eigen hA),
    Matrix.sum_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_apply, vecMulVec_apply, Pi.star_apply]
  change ((f (hA.eigenvalues k) : ℂ) * (_ * star _)).re = _
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

lemma site_pos (ha : A.PosDef) (hb : 0 < β) (i : ι) :
    0 < site (cfc (depletion β) A) i := by
  let hA := ha.isHermitian
  have hn : ∑ k, ‖(hA.eigenvectorBasis k).ofLp i‖ ^ 2 = 1 := by
    simpa [site, cfc_const_one ℝ A hA.isSelfAdjoint] using
      (site_expansion hA (fun _ ↦ 1) i).symm
  have hp (k : ι) : 0 < depletion β (hA.eigenvalues k) :=
    inv_pos.mpr (depletion_den_pos hb (ha.eigenvalues_pos k))
  rw [site_expansion hA]
  apply Finset.sum_pos'
  · exact fun k _ ↦ mul_nonneg (hp k).le (sq_nonneg _)
  · obtain ⟨k, hk, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hn ▸ one_ne_zero :
      ∑ k, ‖(hA.eigenvectorBasis k).ofLp i‖ ^ 2 ≠ 0)
    exact ⟨k, hk, mul_pos (hp k) (lt_of_le_of_ne (sq_nonneg _) h.symm)⟩

/-- Site number in a displaced occupation eigenstate. -/
def siteNumber (hA : A.IsHermitian) (φ : ι → ℂ) (i : ι) (m : ι → ℕ) :=
  ‖φ i‖ ^ 2 + ∑ k, (m k : ℝ) * ‖(hA.eigenvectorBasis k).ofLp i‖ ^ 2

/-- Site expectations from the full product distribution, with no occupation cutoff. -/
theorem thermal_data (ha : A.PosDef) (hb : 0 < β) (φ : ι → ℂ) (i : ι) :
    HasSum (fun m ↦ probability β ha.isHermitian.eigenvalues m • φ i) (φ i) ∧
    HasSum (fun m ↦ probability β ha.isHermitian.eigenvalues m *
      siteNumber ha.isHermitian φ i m) (‖φ i‖ ^ 2 + site (cfc (depletion β) A) i) := by
  have hn := normalized_modes hb ha.eigenvalues_pos
  constructor
  · simpa only [one_smul] using hn.smul_const (φ i)
  rw [site_expansion ha.isHermitian]
  have hs := hasSum_sum (s := Finset.univ) fun k _ ↦
    (occupations hb ha.eigenvalues_pos k).mul_right
      (‖(ha.isHermitian.eigenvectorBasis k).ofLp i‖ ^ 2)
  simpa only [siteNumber, mul_add, Finset.mul_sum, mul_assoc, one_mul] using
    (hn.mul_right (‖φ i‖ ^ 2)).add hs

end

end DFT.Lattice.Bridge.BoseLattice
