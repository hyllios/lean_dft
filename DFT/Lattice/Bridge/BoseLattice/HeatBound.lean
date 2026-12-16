/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Lattice.Bridge.BoseLattice.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# A mesh-independent heat bound for thermal Bose inverses

## Main results

* `heat_bound` bounds every scaled site depletion from below in terms of
  an upper bound on the scalar potential. No bound on the hopping scale
  is needed for a real graph Laplacian.
-/

namespace DFT.Lattice.Bridge.BoseLattice

open Matrix Matrix.Spectral QM.ManyBody.BoseMode Filter Topology
open scoped ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T A : Matrix ι ι ℂ}
  {β C : ℝ}

private lemma row_pow (h : ∀ i j, 0 ≤ A i j) {r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ i, (r : ℂ) ≤ ∑ j, A i j) (n : ℕ) (i : ι) :
    (r : ℂ) ^ n ≤ ∑ j, (A ^ n) i j := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, pow_succ' A]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    have hr' : 0 ≤ (r : ℂ) := Complex.nonneg_iff.mpr ⟨hr, rfl⟩
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_right (hs i) (pow_nonneg hr' n)).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (ih j) (h i j)

private lemma diagonal_sq (ha : A.IsHermitian) (i : ι) :
    (∑ j, (A i j).re) ^ 2 ≤ Fintype.card ι * site (A ^ 2) i := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : ι ↦ (1 : ℝ)) (fun j ↦ (A i j).re)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at cs
  apply cs.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [site, sq, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← ha.apply j i, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_apply]
  nlinarith [sq_nonneg (A i j).im]

private lemma step_bound (ha : A.IsHermitian) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hs : ∀ i, ∑ j, A i j ≤ (C : ℂ)) {t : ℝ} (ht : 0 ≤ t)
    (hr : 0 ≤ 1 - t * C) (hd : ∀ j, 0 ≤ 1 - t * (A j j).re) (n : ℕ) (i : ι) :
    ((1 - t * C) ^ n) ^ 2 ≤ Fintype.card ι *
      site (cfc (fun x : ℝ ↦ ((1 - t * x) ^ n) ^ 2) A) i := by
  let P := 1 - t • A
  have hp : P.IsHermitian := isHermitian_one.sub (ha.smul (star_trivial t))
  have ht' : 0 ≤ (t : ℂ) := Complex.nonneg_iff.mpr ⟨ht, rfl⟩
  have pos (j k) : 0 ≤ P j k := by
    simp only [P, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Complex.real_smul]
    split
    · subst k
      have him : (A j j).im = 0 := by
        have h := congrArg Complex.im (ha.apply j j)
        simp only [Complex.star_def, Complex.conj_im] at h
        linarith
      rw [Complex.nonneg_iff]
      simp [him, (sub_nonneg.mp (hd j))]
    · rw [zero_sub, neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos ht' (hoff j k ‹_›)
  have row (j) : ((1 - t * C : ℝ) : ℂ) ≤ ∑ k, P j k := by
    simp only [P, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Complex.real_smul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hs j) ht') _
  have low := (Complex.le_def.mp (row_pow pos hr row n i)).1
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.re_sum] at low
  refine (pow_le_pow_left₀ (pow_nonneg hr n) low 2).trans ?_
  rw [cfc_pow _ 2 A (by fun_prop) ha.isSelfAdjoint,
    cfc_pow _ n A (by fun_prop) ha.isSelfAdjoint,
    cfc_sub (fun _ ↦ 1) (t * ·) A, cfc_const_one ℝ A ha.isSelfAdjoint,
    cfc_const_mul_id t A ha.isSelfAdjoint]
  exact diagonal_sq (hp.pow n) i

private lemma step_limit (β x : ℝ) :
    Tendsto (fun n : ℕ ↦ ((1 - β / 2 / n * x) ^ n) ^ 2) atTop
      (𝓝 (Real.exp (-β * x))) := by
  have h := (Real.tendsto_one_add_div_pow_exp (-β * x / 2)).pow 2
  rw [sq (Real.exp _), ← Real.exp_add, add_halves] at h
  exact h.congr fun n ↦ by
    rw [show (1 : ℝ) - β / 2 / n * x = 1 + -β * x / 2 / n by ring]

private lemma heat_diagonal (ha : A.IsHermitian) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hs : ∀ i, ∑ j, A i j ≤ (C : ℂ)) (hb : 0 < β) (i : ι) :
    Real.exp (-β * C) ≤ Fintype.card ι * site (cfc (fun x : ℝ ↦ Real.exp (-β * x)) A) i := by
  have ev (x : ℝ) : ∀ᶠ n : ℕ in atTop, 0 ≤ 1 - β / 2 / n * x := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
        (a := β / 2)).mul_const x)
    exact h.eventually (le_mem_nhds (by simp))
  rw [site_expansion ha]
  refine le_of_tendsto_of_tendsto (step_limit β C) (tendsto_const_nhds.mul
    (tendsto_finsetSum _ fun k _ ↦ (step_limit β (ha.eigenvalues k)).mul_const
      (‖(ha.eigenvectorBasis k).ofLp i‖ ^ 2))) ?_
  filter_upwards [ev C, eventually_all.mpr fun j ↦ ev (A j j).re] with n hc hd
  simpa only [site_expansion ha] using step_bound ha hoff hs (by positivity) hc hd n i

/-- The diagonal of the thermal occupation dominates the heat diagonal.
A real Laplacian has zero row sums before adding the potential. -/
theorem heat_bound {n : ι → ℝ} {φ : ι → ℂ} {p : (ι → ℝ) × (ι → ℂ)}
    (hoff : ∀ i j, i ≠ j → T i j ≤ 0) (hs : ∀ i, ∑ j, T i j = 0)
    (hb : 0 < β) (fit : Thermal T β n φ p) (hu : ∀ i, p.1 i ≤ C) (i : ι) :
    Real.exp (-β * C) ≤ Fintype.card ι * (n i - ‖φ i‖ ^ 2) := by
  obtain ⟨⟨ha, he⟩, _⟩ := (thermal_iff hb).mp fit
  have off (j k) (h : j ≠ k) : field T p.1 j k ≤ 0 := by
    simpa [field, h] using hoff j k h
  have row (j) : ∑ k, field T p.1 j k ≤ (C : ℂ) := by
    simp [field, diagonal_apply, Finset.sum_add_distrib, hs, Complex.le_def, hu]
  refine (heat_diagonal ha.isHermitian off row hb i).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← show site (cfc (depletion β) (field T p.1)) i = n i - ‖φ i‖ ^ 2 from congrFun he i,
    site_expansion ha.isHermitian, site_expansion ha.isHermitian]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [neg_mul, Real.exp_neg, depletion]
  exact (inv_le_inv₀ (Real.exp_pos _) (depletion_den_pos hb (ha.eigenvalues_pos k))).mpr
    (sub_le_self _ zero_le_one)

end

end DFT.Lattice.Bridge.BoseLattice
