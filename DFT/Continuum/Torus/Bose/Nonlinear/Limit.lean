/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.Exhaustion
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Strong nonlinear limit at small potentials

## Main results

* `mode_limit` proves existence of every coefficient by an increasing majorant.
* `density_limit` proves strong H² convergence along all finite plane-wave sets.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

variable {V : Fn D}

/-- Continuum density defined through the net of all plane-wave compressions.
`mode_limit` justifies this definition on the small real L² ball. -/
def continuum (β c g : ℝ) (V : Fn D) : Fn D :=
  fun q ↦ limUnder atTop (fun S ↦ density β c g S V q)

lemma limit_bound {F : Finset (Mom D) → Fn D} {u : Fn D} {C : ℝ}
    (h : ∀ S, MemHsB 2 (F S) ∧ normHsBSq 2 (F S) ≤ C)
    (ht : ∀ q, Tendsto (fun S ↦ F S q) atTop (𝓝 (u q))) :
    MemHsB 2 u ∧ normHsBSq 2 u ≤ C := by
  simp only [MemHsB, normHsBSq, Real.rpow_two] at h ⊢
  let f := fun q ↦ w q ^ 2 * ‖u q‖ ^ 2
  have hp : 0 ≤ f := fun q ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have he (Q : Finset (Mom D)) : ∑ q ∈ Q, f q ≤ C := by
    have hl := tendsto_finsetSum Q (fun q _ ↦ ((ht q).norm.pow 2).const_mul (w q ^ 2))
    refine le_of_tendsto hl (Eventually.of_forall fun S ↦ ?_)
    exact ((h S).1.sum_le_tsum Q fun q _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans (h S).2
  have hm := summable_of_sum_le hp he
  exact ⟨hm, hm.tsum_le_of_sum_le he⟩

theorem mode_limit (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hs : Small c g V) (hr : IsReal V) (q : Mom D) :
    Tendsto (fun S ↦ density β c g S V q) atTop (𝓝 (continuum β c g V q)) := by
  let m := fun S ↦ (density β c g S (attractive V) q).re
  have hmono : Monotone m := fun S T h ↦ sub_nonneg.mp
    ((norm_nonneg _).trans (density_difference hD hb hc hg hs hr h q))
  have hbd : BddAbove (Set.range m) := by
    refine ⟨√(densityConstant D β c g), ?_⟩
    rintro _ ⟨S, rfl⟩
    obtain ⟨hm,hk⟩ := density_bound hD hb hc hg (attractive_small hs) (attractive_real hr) S
    simp only [MemHsB, normHsBSq, Real.rpow_two] at hm hk
    have hh := (hm.le_tsum q (fun p _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans hk
    exact (Complex.re_le_norm _).trans (Real.le_sqrt_of_sq_le
      ((le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (one_le_bracket q))).trans hh))
  have hcy : CauchySeq (fun S ↦ density β c g S V q) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨N,hn⟩ := (Metric.tendsto_nhds.mp (tendsto_atTop_ciSup hmono hbd) ε hε).exists
    refine ⟨N,fun S hS ↦ ?_⟩
    rw [dist_eq_norm]
    rw [Real.dist_eq, abs_sub_comm] at hn
    exact (density_difference hD hb hc hg hs hr hS q).trans_lt
      ((sub_le_sub_right (le_ciSup hbd S) (m N)).trans_lt ((le_abs_self _).trans_lt hn))
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hcy
  unfold continuum
  rw [hx.limUnder_eq]
  exact hx

theorem continuum_bound (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hs : Small c g V) (hr : IsReal V) :
    MemHsB 2 (continuum β c g V) ∧ normHsBSq 2 (continuum β c g V) ≤ densityConstant D β c g :=
  limit_bound (density_bound hD hb hc hg hs hr) (mode_limit hD hb hc hg hs hr)


private lemma tail_bound (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hs : Small c g V) (hr : IsReal V) (S : Finset (Mom D)) (q : Mom D) :
    ‖density β c g S V q - continuum β c g V q‖ ≤ ‖continuum β c g (attractive V) q‖ := by
  rw [norm_sub_rev]
  have h := (density_major hD hb hc hg hs hr S q).at_one
  have hn := (norm_nonneg _).trans h
  have hm := mode_limit hD hb hc hg (attractive_small hs) (attractive_real hr) q
  refine le_of_tendsto (((mode_limit hD hb hc hg hs hr q).sub_const _).norm) ?_
  filter_upwards [eventually_ge_atTop S] with T ht
  have hT : (density β c g T (attractive V) q).re ≤ (continuum β c g (attractive V) q).re := by
    refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hm) ?_
    filter_upwards [eventually_ge_atTop T] with U hu
    exact sub_nonneg.mp ((norm_nonneg _).trans (density_difference hD hb hc hg hs hr hu q))
  exact (density_difference hD hb hc hg hs hr ht q).trans
    ((sub_le_self _ hn).trans (hT.trans (Complex.re_le_norm _)))

/-- Strong H² convergence of the full thermal depletion. -/
theorem density_limit (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hs : Small c g V) (hr : IsReal V) :
    (∀ S, MemHsB 2 (density β c g S V - continuum β c g V)) ∧
    Tendsto (fun S ↦ normHsBSq 2 (density β c g S V - continuum β c g V)) atTop (𝓝 0) := by
  have hm := (continuum_bound hD hb hc hg (attractive_small hs) (attractive_real hr)).1
  let f := fun S q ↦ w q ^ 2 * ‖density β c g S V q - continuum β c g V q‖ ^ 2
  have hp (S) (q : Mom D) : 0 ≤ f S q := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hle (S) (q : Mom D) : f S q ≤ w q ^ 2 * ‖continuum β c g (attractive V) q‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (tail_bound hD hb hc hg hs hr S q) _)
      (sq_nonneg _)
  simp only [MemHsB, normHsBSq, Real.rpow_two, Pi.sub_apply] at hm ⊢
  refine ⟨fun S ↦ Summable.of_nonneg_of_le (hp S) (hle S) hm, ?_⟩
  have lim (q : Mom D) : Tendsto (fun S ↦ f S q) atTop (𝓝 0) := by
    have hu := (mode_limit hD hb hc hg hs hr q).sub_const (continuum β c g V q)
    simpa using (hu.norm.pow 2).const_mul (w q ^ 2)
  have h := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ ↦ 0)
    hm lim (Eventually.of_forall fun S q ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp S q)]
      exact hle S q)
  rw [tsum_zero] at h
  exact h

end DFT.Continuum.Torus.Bose.Box
