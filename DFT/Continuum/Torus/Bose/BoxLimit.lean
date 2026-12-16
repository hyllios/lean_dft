/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.BoxCutoff
import DFT.Continuum.Torus.Bose.BoxInverse
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Strong convergence of the static density response

## Main results

* `response_limit` proves convergence of finite derivatives in the full target Sobolev norm.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

/-- Error of the projected density derivative for a fixed perturbation. -/
def cutoffError (β c g : ℝ) (V : Fn D) (S : Finset (Mom D)) : Fn D :=
  fun q ↦ deriv (cutoffDensity β c g V q S) 0 - response β c g V q

private lemma error_le (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (V : Fn D) (S : Finset (Mom D)) (q : Mom D) :
    ‖cutoffError β c g V S q‖ ≤ ‖response β c g V q‖ := by
  let t := ∑ p ∈ pairs q S, kernel β c g q p
  have ht : 0 ≤ t := Finset.sum_nonneg fun p _ ↦ (kernel_pos hb hc hg q p).le
  have hl : t ≤ susceptibility β c g q :=
    (kernel_sum hD hb hc hg q).sum_le_tsum _ fun p _ ↦ (kernel_pos hb hc hg q p).le
  rw [cutoffError, (cutoff_deriv hb hc hg V q S).deriv, response, scale, Complex.ofReal_neg,
    ← sub_mul, neg_sub_neg, norm_mul, norm_mul, norm_neg, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hl), abs_of_pos (susceptibility_pos hD hb hc hg q)]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ ht) (norm_nonneg _)

/-- The finite derivatives converge strongly for each input in Hˢ. Summability
of the squared error is part of the result, so the norm sum is well defined. -/
theorem response_limit (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    {s : ℝ} {V : Fn D} (hV : MemHsB s V) :
    (∀ S, MemHsB (s + 2) (cutoffError β c g V S)) ∧
    Tendsto (fun S ↦ normHsBSq (s + 2) (cutoffError β c g V S)) atTop (𝓝 0) := by
  have hm : MemHsB (s + 2) (response β c g V) := (scale_iff (response_symbol hD hb hc hg) V).mpr hV
  let f := fun S q ↦ (1 + kSq q) ^ (s + 2) * ‖cutoffError β c g V S q‖ ^ 2
  have hp (S) (q : Mom D) : 0 ≤ f S q :=
    mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _) (sq_nonneg _)
  have hle (S) (q : Mom D) : f S q ≤ (1 + kSq q) ^ (s + 2) * ‖response β c g V q‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (error_le hD hb hc hg V S q) _)
      (Real.rpow_nonneg (bracket_pos q).le _)
  refine ⟨fun S ↦ Summable.of_nonneg_of_le (hp S) (hle S) hm, ?_⟩
  have lim (q : Mom D) : Tendsto (fun S ↦ f S q) atTop (𝓝 0) := by
    have hu : Tendsto (fun S ↦ cutoffError β c g V S q) atTop (𝓝 0) := by
      simpa only [cutoffError, response, scale, Complex.ofReal_neg, sub_self] using
        (cutoff_limit hD hb hc hg V q).sub_const (response β c g V q)
    simpa using (hu.norm.pow 2).const_mul ((1 + kSq q) ^ (s + 2))
  have hs := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ ↦ 0)
    hm lim (Eventually.of_forall fun S q ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp S q)]
      exact hle S q)
  rw [tsum_zero] at hs
  exact hs

end DFT.Continuum.Torus.Bose.Box
