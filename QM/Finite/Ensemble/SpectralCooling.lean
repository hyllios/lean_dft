/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Galerkin.Ritz
import QM.Finite.Gibbs

/-!
# Resolving the low-energy spectrum by cooling

## Main results

* `ordered_bound` controls ordered eigenvalues by operator norm.
* `gibbs_ordered` pairs ascending energies with descending occupations.
* `scaled_limit` and `scaled_escape` characterize excitations in thermal units.
-/

namespace QM.Finite.SpectralCooling

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {d : Type*} [Fintype d] [DecidableEq d]
  {A B : Matrix d d ℂ}

/-- Weyl's estimate for ordered Hermitian eigenvalues, counting multiplicity. -/
theorem ordered_bound (ha : A.IsHermitian) (hb : B.IsHermitian)
    (i : Fin (Fintype.card d)) :
    |ha.eigenvalues₀ i - hb.eigenvalues₀ i| ≤ ‖A - B‖ := by
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, map_sub]
  exact Galerkin.ordered_lipschitz (isSymmetric_toEuclideanLin_iff.mpr hb)
    (isSymmetric_toEuclideanLin_iff.mpr ha) finrank_euclideanSpace i

/-- Decreasing functions reverse the ordering of the eigenvalues. -/
lemma decreasing_cfc (ha : A.IsHermitian) (f : ℝ → ℝ) (hf : Antitone f)
    (he : B = cfc f A) (hb : B.IsHermitian) :
    hb.eigenvalues₀ = fun i => f (ha.eigenvalues₀ i.rev) := by
  have hr : B.charpoly.roots =
      Multiset.map (fun i => (↑(f (ha.eigenvalues i)) : ℂ)) Finset.univ.val := by
    rw [he, ha.charpoly_cfc_eq, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  let g (i : Fin (Fintype.card d)) := f (ha.eigenvalues₀ i.rev)
  have hg : Antitone g :=
    fun _ _ h => hf (ha.eigenvalues₀_antitone (Fin.rev_le_rev.mpr h))
  have hr' : B.charpoly.roots = Multiset.map (fun i => (g i : ℂ)) Finset.univ.val := by
    let e : d ≃ Fin (Fintype.card d) :=
      (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans Fin.revPerm
    rw [hr]
    have hcomp (i : d) : (f (ha.eigenvalues i) : ℂ) = (g (e i) : ℂ) := by
      simp [g, e, IsHermitian.eigenvalues]
    simp_rw [hcomp, ← Function.comp_apply (f := fun i => (g i : ℂ))]
    rw [← Multiset.map_map]
    simp
  change hb.eigenvalues₀ = g
  rw [← List.ofFn_inj, ← hb.sort_roots_charpoly_eq_eigenvalues₀, hr']
  simp_rw [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
    RCLike.re_to_complex, Complex.ofReal_re, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hg.sortedGE_ofFn

/-- The order on the energy labels is increasing. -/
def energy (ha : A.IsHermitian) (i : Fin (Fintype.card d)) :=
  ha.eigenvalues₀ i.rev

variable [Nonempty d]

theorem gibbs_ordered (ha : A.IsHermitian) {β : ℝ} (hb : 0 < β)
    (i : Fin (Fintype.card d)) :
    (gibbs_isHermitian (K := A) β).eigenvalues₀ i =
      (partitionFn A β)⁻¹ * Real.exp (-β * energy ha i) := by
  let f (x : ℝ) := (partitionFn A β)⁻¹ * Real.exp (-β * x)
  have hf : Antitone f := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hb.le))) (inv_pos.mpr (partitionFn_pos ha β)).le
  have he : gibbs A β = cfc f A := by
    unfold f
    rw [cfc_const_mul, gibbs, boltzmann, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.ofReal_inv]
    rfl
  exact congrFun (decreasing_cfc ha f hf he (gibbs_isHermitian β)) i

private lemma log_ratio (ha : A.IsHermitian) {β : ℝ} (hb : 0 < β)
    (i j : Fin (Fintype.card d)) :
    Real.log ((gibbs_isHermitian (K := A) β).eigenvalues₀ i /
        (gibbs_isHermitian (K := A) β).eigenvalues₀ j) =
      β * (energy ha j - energy ha i) := by
  rw [gibbs_ordered ha hb, gibbs_ordered ha hb, mul_div_mul_left _ _
    (inv_pos.mpr (partitionFn_pos ha β)).ne', ← Real.exp_sub, Real.log_exp]
  ring

variable {H : ℝ → Matrix d d ℂ} {X : Matrix d d ℂ} (hH : ∀ β, (H β).IsHermitian)
    (hX : X.IsHermitian) (ht : Tendsto (fun β => gibbs (H β) β) atTop (𝓝 X))

omit [Nonempty d] in
include ht in
theorem occupations (i : Fin (Fintype.card d)) :
    Tendsto (fun β => (gibbs_isHermitian (K := H β) β).eigenvalues₀ i)
      atTop (𝓝 (hX.eigenvalues₀ i)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_iff_norm_sub_tendsto_zero.mp ht)
  intro β
  rw [Real.norm_eq_abs]
  exact ordered_bound (gibbs_isHermitian β) hX i

include hH ht

theorem leading_pos : 0 < hX.eigenvalues₀ 0 := by
  have hc : Continuous (fun Y : Matrix d d ℂ => Y.trace) := continuous_id.matrix_trace
  have he : X.trace = 1 :=
    tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto X).comp ht) tendsto_const_nhds
      (Eventually.of_forall fun β => trace_gibbs (hH β) β)
  rw [hX.trace_eq_sum_eigenvalues] at he
  have hs : ∑ i, hX.eigenvalues i = 1 := by
    simpa [Complex.re_sum] using congrArg Complex.re he
  by_contra! h
  have hn : ∑ i, hX.eigenvalues i ≤ 0 := Finset.sum_nonpos fun i _ =>
    (hX.eigenvalues₀_antitone (Fin.zero_le _)).trans h
  exact one_pos.not_ge (hs ▸ hn)

/-- A positive limiting occupation fixes the energy above the bottom in thermal units. -/
theorem scaled_limit (i : Fin (Fintype.card d)) (hi : 0 < hX.eigenvalues₀ i) :
    Tendsto (fun β => β * (energy (hH β) i - energy (hH β) 0)) atTop
      (𝓝 (Real.log (hX.eigenvalues₀ 0 / hX.eigenvalues₀ i))) := by
  have h0 := leading_pos hH hX ht
  apply (((occupations hX ht 0).div (occupations hX ht i) hi.ne').log
    (div_pos h0 hi).ne').congr'
  filter_upwards [eventually_gt_atTop 0] with β hb
  exact log_ratio (hH β) hb 0 i

/-- A zero limiting occupation pushes the excitation beyond the thermal scale. -/
theorem scaled_escape (i : Fin (Fintype.card d)) (hi : hX.eigenvalues₀ i = 0) :
    Tendsto (fun β => β * (energy (hH β) i - energy (hH β) 0)) atTop atTop := by
  have hz : Tendsto (fun β => (gibbs_isHermitian (K := H β) β).eigenvalues₀ i)
      atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hi ▸ occupations hX ht i, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with β hb
    rw [Set.mem_Ioi, gibbs_ordered (hH β) hb]
    exact mul_pos (inv_pos.mpr (partitionFn_pos (hH β) β)) (Real.exp_pos _)
  have hr := (occupations hX ht 0).pos_mul_atTop (leading_pos hH hX ht)
    (tendsto_inv_nhdsGT_zero.comp hz)
  apply (Real.tendsto_log_atTop.comp hr).congr'
  filter_upwards [eventually_gt_atTop 0] with β hb
  simpa only [Function.comp_apply, div_eq_mul_inv] using log_ratio (hH β) hb 0 i

end
end QM.Finite.SpectralCooling
