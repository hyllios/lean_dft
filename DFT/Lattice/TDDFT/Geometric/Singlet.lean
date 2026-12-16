/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.TDDFT.Geometric.Branches
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.DiscreteSubset

/-!
# Speed and empty sites in an interacting Hubbard singlet

## Main results

* `Singlet.speed` gives the sharp pointwise speed bound from the Schrödinger equation.
* `Singlet.finite_poles` shows that empty sites occur only finitely often on a compact interval.
* `Singlet.profile` produces the regular profiles for geometric continuation.
-/

namespace DFT.Lattice.TDDFT.Geometric
namespace Bloch

open Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

/-- Left and right doublons flank the normalized covalent singlet.
The three real diagonal entries may vary arbitrarily with time. -/
structure Singlet (J : Set ℝ) (τ : ℝ) (A B C : ℝ → ℂ) : Prop where
  hopping : 0 < τ
  unit : ∀ t ∈ J, ‖A t‖ ^ 2 + ‖B t‖ ^ 2 + ‖C t‖ ^ 2 = 1
  motion : ∀ t ∈ J, ∃ d e f : ℝ,
    HasDerivAt A (Complex.I * (↑(√2 * τ) * B t - d * A t)) t ∧
    HasDerivAt B (Complex.I * (↑(√2 * τ) * (A t + C t) - e * B t)) t ∧
    HasDerivAt C (Complex.I * (↑(√2 * τ) * B t - f * C t)) t

def imbalance (A C : ℝ → ℂ) (t : ℝ) := ‖A t‖ ^ 2 - ‖C t‖ ^ 2

def radius (A C : ℝ → ℂ) (t : ℝ) := √(1 - imbalance A C t ^ 2)

variable {J : Set ℝ} {τ t : ℝ} {A B C : ℝ → ℂ}

private lemma diagonal (a b : ℂ) (d k : ℝ) :
    ⟪a, Complex.I * (↑k * b - d * a)⟫ = ⟪a, Complex.I * (↑k * b)⟫ := by
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ]
  change ((Complex.I * (↑k * b - d * a)) * (star a)).re =
    ((Complex.I * (↑k * b)) * (star a)).re
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma Singlet.derivative (h : Singlet J τ A B C) (ht : t ∈ J) :
    HasDerivAt (imbalance A C)
      (2 * ⟪A t, Complex.I * (↑(√2 * τ) * B t)⟫ -
       2 * ⟪C t, Complex.I * (↑(√2 * τ) * B t)⟫) t := by
  obtain ⟨d, e, f, ha, _, hc⟩ := h.motion t ht
  exact (ha.norm_sq.sub hc.norm_sq).congr_deriv (by rw [diagonal, diagonal (C t)])

lemma Singlet.spare (h : Singlet J τ A B C) (ht : t ∈ J) :
    1 - imbalance A C t ^ 2 =
      (√2 * ‖B t‖ * (‖A t‖ + ‖C t‖)) ^ 2 + (‖B t‖ ^ 2 - 2 * ‖A t‖ * ‖C t‖) ^ 2 := by
  unfold imbalance
  rw [show (1 : ℝ) = (‖A t‖ ^ 2 + ‖B t‖ ^ 2 + ‖C t‖ ^ 2) ^ 2 by rw [h.unit t ht]; norm_num,
    mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem Singlet.speed (h : Singlet J τ A B C) (ht : t ∈ J) :
    |deriv (imbalance A C) t| ≤ 2 * τ * radius A C t := by
  have hτ := h.hopping
  have hR : √2 * ‖B t‖ * (‖A t‖ + ‖C t‖) ≤ radius A C t := by
    unfold radius
    rw [h.spare ht]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  rw [(h.derivative ht).deriv]
  apply (abs_sub ..).trans
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  let q := Complex.I * (↑(√2 * τ) * B t)
  calc
    _ ≤ 2 * (‖A t‖ * ‖q‖) + 2 * (‖C t‖ * ‖q‖) := by
      exact add_le_add (by gcongr; exact abs_real_inner_le_norm _ _)
        (by gcongr; exact abs_real_inner_le_norm _ _)
    _ = 2 * τ * (√2 * ‖B t‖ * (‖A t‖ + ‖C t‖)) := by
      simp only [q, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hτ, abs_of_nonneg (Real.sqrt_nonneg _)]
      ring
    _ ≤ _ := by gcongr

lemma Singlet.at_pole (h : Singlet J τ A B C) (ht : t ∈ J)
    (hz : imbalance A C t ^ 2 = 1) : B t = 0 ∧ A t + C t ≠ 0 := by
  have hn := h.unit t ht
  have ha := sq_nonneg ‖A t‖
  have hc := sq_nonneg ‖C t‖
  have hb := sq_nonneg ‖B t‖
  unfold imbalance at hz
  have hB : B t = 0 := by
    apply norm_eq_zero.mp
    rcases sq_eq_one_iff.mp hz with he | he <;> nlinarith
  refine ⟨hB, fun he => ?_⟩
  rw [eq_neg_of_add_eq_zero_left he, norm_neg, sub_self] at hz
  norm_num at hz

/-- At a pole the hopping immediately populates the covalent state. -/
theorem Singlet.isolated (h : Singlet J τ A B C) (ht : t ∈ J)
    (hz : imbalance A C t ^ 2 = 1) :
    ∀ᶠ u in 𝓝[≠] t, u ∈ J → imbalance A C u ^ 2 ≠ 1 := by
  obtain ⟨hb, ha⟩ := h.at_pole ht hz
  obtain ⟨d, e, f, _, db, _⟩ := h.motion t ht
  rw [hb, mul_zero, sub_zero] at db
  have hk : 0 < √2 * τ := mul_pos (by positivity) h.hopping
  have hn : ∀ᶠ u in 𝓝[≠] t, B u ≠ 0 :=
    db.eventually_ne (mul_ne_zero Complex.I_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne') ha))
  filter_upwards [hn] with u hu
  exact fun hu' he => hu (h.at_pole hu' he).1

theorem Singlet.finite_poles (h : Singlet J τ A B C) (hj : IsCompact J) :
    {t ∈ J | imbalance A C t ^ 2 = 1}.Finite := by
  have hd : ContinuousOn (fun t => imbalance A C t ^ 2) J :=
    fun t ht => ((h.derivative ht).continuousAt.pow 2).continuousWithinAt
  apply (hj.of_isClosed_subset (hj.isClosed.isClosed_eq hd continuousOn_const)
    (fun _ ht => ht.1)).finite
  rw [isDiscrete_iff_nhdsNE]
  rintro t ⟨ht, hz⟩
  rw [← empty_mem_iff_bot]
  filter_upwards [mem_inf_of_left (h.isolated ht hz), mem_inf_of_right
    (mem_principal_self {u ∈ J | imbalance A C u ^ 2 = 1})] with u hu hmem
  exact (hu hmem.1 hmem.2).elim

theorem Singlet.profile (h : Singlet J τ A B C) :
    Profile {t ∈ J | imbalance A C t ^ 2 ≠ 1} (radius A C) (imbalance A C) := by
  have pos (t : ℝ) (ht : t ∈ J) (hn : imbalance A C t ^ 2 ≠ 1) :
      0 < 1 - imbalance A C t ^ 2 := by
    apply lt_of_le_of_ne _ (Ne.symm (sub_ne_zero.mpr hn.symm))
    rw [h.spare ht]
    positivity
  refine ⟨fun t ht => Real.sqrt_pos.2 (pos t ht.1 ht.2), ?_, ?_,
    fun t ht => (h.derivative ht.1).differentiableAt⟩
  · intro t ht
    unfold radius
    rw [Real.sq_sqrt (pos t ht.1 ht.2).le, sub_add_cancel]
  · intro t ht
    exact (differentiableAt_const (1 : ℝ) |>.sub
      ((h.derivative ht.1).differentiableAt.pow 2)).sqrt (pos t ht.1 ht.2).ne'

end
end Bloch

end DFT.Lattice.TDDFT.Geometric
