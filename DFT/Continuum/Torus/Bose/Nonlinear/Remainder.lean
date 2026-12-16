/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.Density
import DFT.Continuum.Torus.Bose.Nonlinear.Series

/-!
# Quadratic remainder in the target Sobolev norm

## Main results

* `mode_remainder` compares the error at each wavevector with a single attractive gas.
* `quadratic_remainder` bounds the full nonlinear error in H², uniformly in the cutoff.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

variable {S : Finset (Mom D)} {V : Fn D} {t : ℝ}

lemma density_along (β c g : ℝ) (V : Fn D) (q : Mom D) (S : Finset (Mom D)) (z : ℂ) :
    density β c g S (along V z) q = cutoffDensity β c g V q S z := by
  have he : localMatrix S (along V z) = z • localMatrix S V := by
    ext i j : 1
    rfl
  have hh (M : Matrix S S ℂ) (E : S → ℝ) :
      occupation β E (z • M) 1 = occupation β E M z := by
    unfold occupation
    rw [one_smul]
  unfold density cutoffDensity
  change (∑ p : pairs q S, occupation β (fun i : S ↦ energy c g i.val)
    (localMatrix S (along V z)) 1 _ _) = _
  rw [he, hh]
  rfl

lemma density_major (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hs : Small c g V) (hr : IsReal V) (S : Finset (Mom D)) (q : Mom D) :
    Major (cutoffDensity β c g V q S) (density β c g S (attractive V) q) := by
  let P := fun i : pairs q S ↦ (⟨i.val, (Finset.mem_filter.mp i.property).1⟩ : S)
  let R := fun i : pairs q S ↦ (⟨i.val-q, (Finset.mem_filter.mp i.property).2⟩ : S)
  rw [show cutoffDensity β c g V q S = fun z ↦ density β c g S (along V z) q from
    funext fun z ↦ (density_along β c g V q S z).symm]
  exact Major.sum Finset.univ fun i ↦ population_major hD hb hc hg hs hr (P i) (R i)

/-- Error after subtracting the finite background and its own first variation. -/
def remainder (β c g : ℝ) (S : Finset (Mom D)) (V : Fn D) (t : ℝ) : Fn D :=
  fun q ↦ cutoffDensity β c g V q S t - cutoffDensity β c g V q S 0 -
    (t : ℂ) * deriv (cutoffDensity β c g V q S) 0

theorem mode_remainder (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hs : Small c g V) (hr : IsReal V) (ht : 0 ≤ t) (hu : t ≤ 1) (S : Finset (Mom D))
    (q : Mom D) :
    ‖remainder β c g S V t q‖ ≤ t ^ 2 * ‖density β c g S (attractive V) q‖ := by
  rw [remainder, (cutoff_deriv hb hc hg V q S).deriv]
  exact (density_major hD hb hc hg hs hr S q).remainder ht hu (cutoff_deriv hb hc hg V q S)

theorem remainder_bound (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hs : Small c g V) (hr : IsReal V) (ht : 0 ≤ t) (hu : t ≤ 1) (S : Finset (Mom D)) :
    MemHsB 2 (remainder β c g S V t) ∧
      normHsBSq 2 (remainder β c g S V t) ≤ t ^ 4 * densityConstant D β c g := by
  let e := remainder β c g S V t
  let d := density β c g S (attractive V)
  obtain ⟨hm, hd⟩ := density_bound hD hb hc hg (attractive_small hs) (attractive_real hr) S
  have he (q : Mom D) : w q ^ 2 * ‖e q‖ ^ 2 ≤ t ^ 4 * (w q ^ 2 * ‖d q‖ ^ 2) := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (mode_remainder hD hb hc hg hs hr ht hu S q) 2) (sq_nonneg (w q))) ?_
    rw [mul_pow]
    unfold d
    exact le_of_eq (by ring)
  simp only [MemHsB, normHsBSq, Real.rpow_two] at hm hd ⊢
  have hsum : Summable fun q ↦ t ^ 4 * (w q ^ 2 * ‖d q‖ ^ 2) := hm.mul_left _
  have hs' := hsum.of_nonneg_of_le (fun q ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) he
  refine ⟨hs', (hs'.tsum_le_tsum he hsum).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

/-- The H² norm of the error is quadratic on a fixed L² ball, with the same
constants for arbitrary plane-wave cutoffs. -/
theorem quadratic_remainder (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ K : ℝ, 0 < K ∧ ∀ V : Fn D, MemL2 V → IsReal V →
      normL2Sq V ≤ ε ^ 2 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ S : Finset (Mom D),
      MemHsB 2 (remainder β c g S V t) ∧
        normHsBSq 2 (remainder β c g S V t) ≤ (K * t ^ 2) ^ 2 := by
  have he := embed_pos hD
  have hm : 0 < min c g := lt_min hc hg
  have ht : 0 < densityConstant D β c g := by unfold densityConstant traceFactor; positivity
  refine ⟨min c g / 4 / √(embed D), by positivity,
    √(densityConstant D β c g), by positivity, fun V hv hr hs t hlo hhi S ↦ ?_⟩
  rw [div_pow, Real.sq_sqrt he.le, le_div_iff₀ he] at hs
  rw [mul_pow, Real.sq_sqrt ht.le, mul_comm, ← pow_mul]
  exact remainder_bound hD hb hc hg ⟨hv, hs⟩ hr hlo hhi S

end DFT.Continuum.Torus.Bose.Box
