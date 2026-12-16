/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Boundary.Opposite

/-!
# Summing boundary intensities over a spectral subspace

Cauchy–Schwarz on the mode index keeps the estimate uniform
in the number of cells.

## Main results

* `edge_weight` applies to any subset of modes on the
  opposite side of zero from the boundary field.
-/

namespace QM.Finite.Bands.Boundary

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace

namespace SSH

variable {N : ℕ} {r w h e : ℝ}

def mass (r h : ℝ) (s : Finset (Site N)) (x : Site N) :=
  ∑ i ∈ s, ‖mode r h i x‖^2

lemma total (r h : ℝ) (x : Site N) : mass r h Finset.univ x = 1 := by
  unfold mass mode
  generalize (hermitian N r 0 h).eigenvectorUnitary = U
  exact sum_norm_sq_row_eq_one (U := U.val) U.2 x

lemma mass_le_one (r h : ℝ) (s : Finset (Site N)) (x : Site N) : mass r h s x ≤ 1 := by
  rw [← total r h x]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

lemma cross (r h : ℝ) (s : Finset (Site N)) (x y : Site N) :
    (∑ i ∈ s, ‖mode r h i x‖*‖mode r h i y‖) ≤ √(mass r h s x) := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖mode r h i x‖)
    (fun i => ‖mode r h i y‖)).trans ?_
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (mass_le_one r h s y))

lemma tail_cross (hr : 0 < r) (hr' : r < 1) (h : ℝ) (s : Finset (Site N)) (x : Site N) :
    (∑ i ∈ s, ‖mode r h i x‖*tail r h i) ≤ r/(1-r)*√(mass r h s x) := by
  simp only [tail,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (tail_mass N hr hr') (Real.sqrt_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  simp_rw [mul_left_comm _ (r^(j.val+1)),← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (cross r h s x (a j.succ)) (by positivity)

def budget (r : ℝ) := r/(1-r)+r

theorem edge_weight (hr : 0 < r) (hr' : r < 1) (hh : r ^ N ≤ |h|)
    {s : Finset (Site N)} (he : ∀ i ∈ s, energy r h i * h ≤ 0) :
    mass r h s (a 0) ≤ (budget r)^2 := by
  let m := mass r h s (a 0)
  have he' : m ≤ budget r * √m := by
    calc
      m ≤ ∑ i ∈ s, ‖mode r h i (a 0)‖ *
          (r*‖mode r h i (b (Fin.last N))‖ + tail r h i) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_left (mode_bound hr hh i (he i hi)) (norm_nonneg _)
      _ ≤ r*√m + r/(1-r)*√m := by
        simp_rw [mul_add,mul_left_comm _ r,Finset.sum_add_distrib,← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left (cross r h s (a 0) (b (Fin.last N))) hr.le)
          (tail_cross hr hr' h s (a 0))
      _ = budget r * √m := by unfold budget; ring
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change m ≤ _
  nlinarith [Real.sq_sqrt hm,sq_nonneg (√m-budget r)]

end SSH

end

end QM.Finite.Bands.Boundary
