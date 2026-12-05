/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Positive operators with summable eigenvalues

## Main results

* `HilbertBasis.traceSeries_trace` computes the trace of the positive rank-one
  series in any Hilbert basis.
-/

noncomputable section

open InnerProductSpace
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (b : HilbertBasis ι ℂ E)

def traceSeries (p : ι → ℝ) : E →L[ℂ] E :=
  ∑' i, (p i : ℂ) • rankOne ℂ (b i) (b i)

private lemma operator_sum {p : ι → ℝ} (hp : Summable p) :
    HasSum (fun i => (p i : ℂ) • rankOne ℂ (b i) (b i)) (b.traceSeries p) := by
  apply Summable.hasSum
  apply Summable.of_norm
  simpa only [norm_smul, Complex.norm_real, norm_rankOne, b.orthonormal.1, mul_one] using hp.norm

theorem traceSeries_eigen {p : ι → ℝ} (hp : Summable p) (j : ι) :
    b.traceSeries p (b j) = (p j : ℂ) • b j := by
  classical
  have H := (b.operator_sum hp).mapL (ContinuousLinearMap.apply ℂ E (b j))
  apply H.unique
  apply (hasSum_ite_eq j ((p j : ℂ) • b j)).congr_fun
  intro i
  simp only [ContinuousLinearMap.apply_apply, smul_apply, rankOne_apply,
    orthonormal_iff_ite.mp b.orthonormal]
  split_ifs with h <;> simp_all

private lemma inner_re (x y : E) :
    (⟪x,y⟫_ℂ * ⟪y,x⟫_ℂ).re = ‖⟪x,y⟫_ℂ‖^2 := by
  rw [← inner_conj_symm x y, Complex.conj_mul']
  simp [← Complex.ofReal_pow, norm_inner_symm]

theorem traceSeries_diagonal {p : ι → ℝ} (hp : Summable p) (x : E) :
    HasSum (fun i => p i * ‖⟪x,b i⟫_ℂ‖^2) (⟪x,b.traceSeries p x⟫_ℂ).re := by
  have H := ((b.operator_sum hp).mapL (ContinuousLinearMap.apply ℂ E x)).mapL (innerSL ℂ x)
  apply (RCLike.hasSum_re ℂ H).congr_fun
  intro i
  simp only [innerSL_apply_apply, ContinuousLinearMap.apply_apply, smul_apply,
    rankOne_apply, inner_smul_right]
  change p i * _ = ((p i : ℂ) * (⟪b i,x⟫_ℂ * ⟪x,b i⟫_ℂ)).re
  rw [mul_comm (⟪b i,x⟫_ℂ), Complex.mul_re, inner_re]
  simp

theorem traceSeries_positive {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp : Summable p) :
    (b.traceSeries p).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  intro x
  have H := b.traceSeries_diagonal hp x
  have nn : 0 ≤ ∑' i, p i * ‖⟪x,b i⟫_ℂ‖^2 := tsum_nonneg (fun i => mul_nonneg (hp0 i) (sq_nonneg ‖⟪x,b i⟫_ℂ‖))
  rw [H.tsum_eq] at nn
  have complexSum := ((b.operator_sum hp).mapL (ContinuousLinearMap.apply ℂ E x)).mapL (innerSL ℂ x)
  have he : (((⟪x,b.traceSeries p x⟫_ℂ).re : ℝ) : ℂ) = ⟪x,b.traceSeries p x⟫_ℂ := by
    apply (Complex.hasSum_ofReal.mpr H).unique
    apply complexSum.congr_fun
    intro i
    change ((p i * ‖⟪x,b i⟫_ℂ‖^2 : ℝ) : ℂ) = ⟪x,(p i : ℂ) • (⟪b i,x⟫_ℂ • b i)⟫_ℂ
    rw [inner_smul_right, inner_smul_right, ← inner_conj_symm x (b i), mul_comm
      (⟪b i,x⟫_ℂ) _, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
    simp [norm_inner_symm]
  have flip : ⟪b.traceSeries p x,x⟫_ℂ = ⟪x,b.traceSeries p x⟫_ℂ := by
    calc
      _ = (starRingEnd ℂ) ⟪x,b.traceSeries p x⟫_ℂ := (inner_conj_symm _ _).symm
      _ = (starRingEnd ℂ) (((⟪x,b.traceSeries p x⟫_ℂ).re : ℝ) : ℂ) := congrArg _ he.symm
      _ = _ := by simpa only [Complex.conj_ofReal] using he
  change (((⟪b.traceSeries p x,x⟫_ℂ).re : ℝ) : ℂ) = _ ∧ 0 ≤ _
  rw [flip]
  exact ⟨he,nn⟩

theorem traceSeries_injective {p : ι → ℝ} (hp0 : ∀ i, 0 < p i) (hp : Summable p) :
    Function.Injective (b.traceSeries p) := by
  intro f g h
  apply sub_eq_zero.mp
  let x := f - g
  change x = 0
  have hz : b.traceSeries p x = 0 := by simp [x, h]
  have H := b.traceSeries_diagonal hp x
  rw [hz, inner_zero_right, Complex.zero_re] at H
  apply b.repr.injective
  ext i
  have hh := H.summable.le_tsum i (fun j _ => mul_nonneg (hp0 j).le (sq_nonneg _))
  rw [H.tsum_eq] at hh
  have h : ‖⟪x,b i⟫_ℂ‖^2 ≤ 0 := nonpos_of_mul_nonpos_right hh (hp0 i)
  have hi : ⟪b i,x⟫_ℂ = 0 := norm_eq_zero.mp (by rw [norm_inner_symm]; nlinarith [norm_nonneg ⟪x,b i⟫_ℂ])
  simp [b.repr_apply_apply, hi]

/-- Every diagonal sum agrees with the sum of the nonnegative eigenvalues. -/
theorem traceSeries_trace {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp : Summable p)
    (u : HilbertBasis κ ℂ E) :
    HasSum (fun j => (⟪u j,b.traceSeries p (u j)⟫_ℂ).re) (∑' i, p i) := by
  let f (z : ι × κ) := p z.1 * ‖⟪u z.2,b z.1⟫_ℂ‖^2
  have row i : HasSum (fun j => f (i,j)) (p i) := by
    have H := RCLike.hasSum_re ℂ (u.hasSum_inner_mul_inner (b i) (b i))
    change HasSum (fun j => (⟪b i,u j⟫_ℂ * ⟪u j,b i⟫_ℂ).re) (⟪b i,b i⟫_ℂ).re at H
    have hh : HasSum (fun j => ‖⟪u j,b i⟫_ℂ‖^2) 1 := by
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1] at H
      have h1 : (((1 : ℝ) : ℂ)^2).re = 1 := by norm_num
      rw [show (RCLike.ofReal (K := ℂ) 1 ^ 2).re = 1 from h1] at H
      apply H.congr_fun
      intro j
      rw [inner_re, norm_inner_symm (b i)]
    simpa [f] using hh.mul_left (p i)
  have nn z : 0 ≤ f z := mul_nonneg (hp0 _) (sq_nonneg _)
  have hs : Summable f := (summable_prod_of_nonneg nn).mpr
    ⟨fun i => (row i).summable, by simpa only [(row _).tsum_eq] using hp⟩
  have total : ∑' z, f z = ∑' i, p i := by
    rw [hs.tsum_prod]; simp only [(row _).tsum_eq]
  have H := hs.prod_symm.hasSum
  have col j : HasSum (fun i => f (i,j)) (⟪u j,b.traceSeries p (u j)⟫_ℂ).re :=
    b.traceSeries_diagonal hp (u j)
  have ht := H.prod_fiberwise col
  have e := (Equiv.prodComm κ ι).tsum_eq f
  exact (e.trans total) ▸ ht

/-- The diagonal sum over any orthonormal family is at most the full trace. -/
theorem traceSeries_bessel {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp : Summable p)
    {u : κ → E} (hu : Orthonormal ℂ u) :
    let d j := (⟪u j,b.traceSeries p (u j)⟫_ℂ).re
    Summable d ∧ ∑' j, d j ≤ ∑' i, p i := by
  let f (z : ι × κ) := p z.1 * ‖⟪u z.2,b z.1⟫_ℂ‖^2
  have row i : Summable (fun j => f (i,j)) := (hu.inner_products_summable (x := b i)).mul_left (p i)
  have bound i : ∑' j, f (i,j) ≤ p i := by
    change ∑' j, p i * ‖⟪u j,b i⟫_ℂ‖^2 ≤ p i
    rw [tsum_mul_left]
    apply mul_le_of_le_one_right (hp0 _)
    simpa only [b.orthonormal.1, one_pow] using hu.tsum_inner_products_le (x := b i)
  have nn z : 0 ≤ f z := mul_nonneg (hp0 _) (sq_nonneg _)
  have hr := hp.of_nonneg_of_le (fun i => tsum_nonneg fun j => nn (i,j)) bound
  have hs : Summable f := (summable_prod_of_nonneg nn).mpr ⟨row,hr⟩
  have eq := (Equiv.prodComm κ ι).tsum_eq f
  have col j : HasSum (fun i => f (i,j)) (⟪u j,b.traceSeries p (u j)⟫_ℂ).re :=
    b.traceSeries_diagonal hp (u j)
  have hd := hs.prod_symm.hasSum.prod_fiberwise col
  exact ⟨hd.summable, hd.tsum_eq.le.trans (eq.le.trans
    (hs.tsum_prod.le.trans (hr.tsum_le_tsum bound hp)))⟩

/-- A faithful positive operator has strictly positive expectation on each nonzero vector. -/
theorem traceSeries_strict {p : ι → ℝ} (hp0 : ∀ i, 0 < p i) (hp : Summable p) {z : E}
    (hz : z ≠ 0) : 0 < (⟪z,b.traceSeries p z⟫_ℂ).re := by
  obtain ⟨i,hi⟩ : ∃ i, b.repr z i ≠ 0 := by
    by_contra! h
    apply hz
    apply b.repr.injective
    ext i
    simp [h]
  have H := b.traceSeries_diagonal hp z
  rw [← H.tsum_eq]
  apply (mul_pos (hp0 i) (sq_pos_of_pos (norm_pos_iff.mpr hi))).trans_le
  rw [b.repr_apply_apply, norm_inner_symm (b i)]
  exact H.summable.le_tsum i (fun j _ => mul_nonneg (hp0 j).le (sq_nonneg _))

/-- Saturation of the trace by an orthonormal family of a faithful operator forces completeness. -/
theorem traceSeries_complete {p : ι → ℝ} (hp0 : ∀ i, 0 < p i) (hp : Summable p)
    {u : κ → E} (hu : Orthonormal ℂ u)
    (sat : HasSum (fun i => (⟪u i,b.traceSeries p (u i)⟫_ℂ).re) (∑' i, p i)) :
    (Submodule.span ℂ (Set.range u))ᗮ = ⊥ := by
  classical
  apply (Submodule.eq_bot_iff _).mpr
  intro z hz
  by_contra hn
  let w := (‖z‖⁻¹ : ℂ) • z
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, hn]
  have hperp i : ⟪u i,w⟫_ℂ = 0 := by
    rw [inner_smul_right, hz (u i) (Submodule.subset_span (Set.mem_range_self i)), mul_zero]
  let a : Unit ⊕ κ → E := Sum.elim (fun _ => w) u
  have ha : Orthonormal ℂ a := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i <;> cases j <;> simp [a, inner_self_eq_norm_sq_to_K, hw, hperp,
      inner_eq_zero_symm.mpr (hperp _), orthonormal_iff_ite.mp hu]
  let g i := (⟪a i,b.traceSeries p (a i)⟫_ℂ).re
  obtain ⟨hg,hbound⟩ := b.traceSeries_bessel (fun i => (hp0 i).le) hp ha
  change ∑' i, g i ≤ _ at hbound
  have hl := (hasSum_fintype (g ∘ Sum.inl)).summable
  have hr : Summable (g ∘ Sum.inr) := sat.summable
  rw [hl.tsum_sum hr] at hbound
  rw [show (∑' j : Unit, g (.inl j)) = g (.inl ()) by simp] at hbound
  change (⟪w,b.traceSeries p w⟫_ℂ).re + ∑' i, (⟪u i,b.traceSeries p (u i)⟫_ℂ).re ≤ _ at hbound
  rw [sat.tsum_eq] at hbound
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  linarith [b.traceSeries_strict hp0 hp hw0]

end HilbertBasis
