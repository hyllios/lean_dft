/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank and squared entries of a unitary submatrix

## Main results

* `Matrix.sum_sq_norm_submatrix_le_rank` bounds the squared Frobenius norm of any
  block of a unitary matrix by its rank.
-/

namespace Matrix

open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A positive Hermitian contraction has trace at most its rank. -/
theorem PosSemidef.re_trace_le_rank {A : Matrix ι ι ℂ} (ha : A.PosSemidef)
    (hc : (1 - A).PosSemidef) : A.trace.re ≤ A.rank := by
  classical
  let U := ha.1.eigenvectorUnitary
  have hd := ha.1.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hd
  have h := hc.conjTranspose_mul_mul_same (U : Matrix ι ι ℂ)
  rw [mul_sub, sub_mul, mul_one, ← star_eq_conjTranspose, Unitary.coe_star_mul_self] at h
  change (1 - star (U : Matrix ι ι ℂ) * A * U).PosSemidef at h
  rw [show star (U : Matrix ι ι ℂ) * A * U = _ from hd] at h
  have hle (i : ι) : ha.1.eigenvalues i ≤ 1 := by
    have := (Complex.nonneg_iff.mp (h.diag_nonneg (i := i))).1
    simpa [sub_apply, Function.comp_def] using this
  rw [ha.1.trace_eq_sum_eigenvalues, ha.1.rank_eq_card_non_zero_eigs, Complex.re_sum]
  calc
    _ ≤ ∑ i, (if ha.1.eigenvalues i ≠ 0 then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h
      · simpa using hle i
      · simp_all
    _ = _ := by rw [Finset.sum_boole, Fintype.card_subtype]

/-- The squared Frobenius norm of a block of a unitary matrix is at most its rank. -/
theorem sum_sq_norm_submatrix_le_rank {u : Matrix ι ι ℂ} (hu : u ∈ unitaryGroup ι ℂ)
    (s t : Finset ι) :
    ∑ i ∈ s, ∑ j ∈ t, ‖u i j‖ ^ 2 ≤ (u.submatrix ((↑) : s → ι) ((↑) : t → ι)).rank := by
  classical
  let A := u.submatrix ((↑) : s → ι) ((↑) : t → ι)
  let B := u.submatrix ((↑) : s → ι) ((↑) : ↥(tᶜ) → ι)
  have he : A * Aᴴ + B * Bᴴ = 1 := by
    ext i j
    have h := congrFun (congrFun (mem_unitaryGroup_iff.mp hu) i.val) j.val
    let f (k : ι) := u i.val k * star (u j.val k)
    change (∑ k : t, f k.val) + (∑ k : ↥(tᶜ), f k.val) = _
    rw [Finset.sum_coe_sort t f, Finset.sum_coe_sort tᶜ f, Finset.sum_add_sum_compl]
    change (∑ k, f k) = (1 : Matrix ι ι ℂ) i.val j.val at h
    apply h.trans
    by_cases hij : i = j
    · subst j; rw [one_apply_eq, one_apply_eq]
    · have hval : i.val ≠ j.val := fun he => hij (Subtype.ext he)
      rw [one_apply_ne hval, one_apply_ne hij]
  have hc : (1 - A * Aᴴ).PosSemidef := by
    rw [← he, add_sub_cancel_left]
    exact posSemidef_self_mul_conjTranspose B
  have h := (posSemidef_self_mul_conjTranspose A).re_trace_le_rank hc
  rw [rank_self_mul_conjTranspose] at h
  have hd (i : s) : ((A * Aᴴ) i i).re = ∑ j ∈ t, ‖u i.val j‖ ^ 2 := by
    change (∑ k : t, u i.val k.val * star (u i.val k.val)).re = _
    rw [Complex.re_sum, ← Finset.sum_coe_sort t (fun j => ‖u i.val j‖ ^ 2)]
    simp [Complex.mul_conj, Complex.sq_norm]
  change (∑ i : s, (A * Aᴴ) i i).re ≤ _ at h
  rw [Complex.re_sum] at h
  simpa only [hd, Finset.sum_coe_sort s (fun i => ∑ j ∈ t, ‖u i j‖ ^ 2)] using h

end Matrix
