/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.LiebOxford.Gaussian
import QM.ManyBody.LiebOxford.Scale

/-!
# Local control of the indirect energy

The variance inequality controls probes with mean occupancy above one.
For dilute probes positivity of the pair count gives a better estimate.
-/

open Filter Set MeasureTheory Finset
open scoped Real ENNReal

namespace QM.ManyBody.LiebOxford
noncomputable section

variable {N : ℕ} {ρ : X → ℝ} {t : ℝ} {P : Measure (Fin N → X)} [IsProbabilityMeasure P]

/-- Expected occupancy from the one-body density. -/
def mean (ρ : X → ℝ) (u : Param) := ∫ x, g u.1 u.2 x * ρ x

/-- Probe occupancy of a configuration. -/
def count (u : Param) (a : Fin N → X) := ∑ i, g u.1 u.2 (a i)

/-- Weighted ordered pairs of different particles. -/
def pairs (u : Param) (a : Fin N → X) :=
  ∑ i, ∑ j ∈ univ.erase i, g u.1 u.2 (a i) * g u.1 u.2 (a j)

/-- Error charged to the density for one probe. -/
def loss (ρ : X → ℝ) (u : Param) := ∫ x, g u.1 u.2 x * bound u.1 (ρ x)

theorem integrable_mean (hi : Integrable ρ) (u : Param) :
    Integrable (fun x => g u.1 u.2 x * ρ x) :=
  hi.bdd_mul (by unfold g; fun_prop) <| .of_forall fun x => by
    rw [Real.norm_of_nonneg (g_pos _ _ _).le]
    exact g_le _ _ _

theorem integrable_loss (ht : 0 < t) (hn : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ)
    (hm : Measurable ρ) (z : X) : Integrable (fun x => g t z x * bound t (ρ x)) := by
  refine (hi.const_mul 2).mono' (Measurable.aestronglyMeasurable <|
    (show Measurable (g t z) by unfold g; fun_prop).mul
      (measurable_bound measurable_const hm)) <| .of_forall fun x => ?_
  have hb := bound_nonneg ht (hn x)
  rw [Real.norm_of_nonneg (mul_nonneg (g_pos _ _ _).le hb)]
  exact (mul_le_of_le_one_left hb (g_le _ _ _)).trans (bound_le ht (hn x))

theorem pairs_nonneg (u : Param) (a : Fin N → X) : 0 ≤ pairs u a :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (g_pos _ _ _).le (g_pos _ _ _).le

theorem integrable_pairs (P : Measure (Fin N → X)) [IsProbabilityMeasure P] (u : Param) :
    Integrable (pairs u) P := by
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  refine (integrable_const (1 : ℝ)).mono' (by
      apply Measurable.aestronglyMeasurable; unfold g; fun_prop) <| .of_forall fun a => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (g_pos _ _ _).le (g_pos _ _ _).le)]
  exact (mul_le_of_le_one_left (g_pos _ _ _).le (g_le _ _ _)).trans (g_le _ _ _)

private theorem diagonal (u : Param) (a : Fin N → X) :
    count u a ^ 2 ≤ pairs u a + count u a := by
  unfold count pairs
  rw [sq, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, ← add_sum_erase _ _ (mem_univ i), add_comm]
  exact add_le_add_right (mul_le_of_le_one_left (g_pos _ _ _).le (g_le _ _ _)) _

private theorem variance {u : Param} {m : ℝ} (h : ∫ a, count u a ∂P = m) :
    m ^ 2 ≤ (∫ a, pairs u a ∂P) + m := by
  have hi : Integrable (count u) P := by
    apply integrable_finsetSum
    intro i _
    refine (integrable_const (1 : ℝ)).mono' (by
      apply Measurable.aestronglyMeasurable; unfold g; fun_prop) <| .of_forall fun a => ?_
    rw [Real.norm_of_nonneg (g_pos _ _ _).le]
    exact g_le _ _ _
  have hp := integrable_pairs P u
  have hl := integral_mono ((hi.const_mul (2 * m)).sub (integrable_const (m ^ 2)))
    (hp.add hi) fun a => by
      change 2 * m * count u a - m ^ 2 ≤ pairs u a + count u a
      nlinarith only [diagonal u a, sq_nonneg (count u a - m)]
  simp only [Pi.sub_apply, Pi.add_apply] at hl
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_add hp hi,
    integral_const_mul, h, integral_const, probReal_univ, one_smul] at hl
  linarith

private theorem lower (ht : 0 < t) (hn : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ)
    (hm : Measurable ρ) (z : X) {s : ℝ} (hs : s ≤ 1) :
    2 * s * mean ρ (t, z) - s ^ 2 ≤ loss ρ (t, z) := by
  have h₁ := (integrable_mean hi (t, z)).const_mul (2 * s)
  have h₂ := (integrable_g ht z).const_mul (s ^ 2 * t ^ 3)
  have hu := integral_mono (h₁.sub h₂) (integrable_loss ht hn hi hm z) fun x => by
    dsimp
    convert mul_le_mul_of_nonneg_left (tangent ht (hn x) hs) (g_pos t z x).le using 1
    ring
  simp only [Pi.sub_apply] at hu
  rw [integral_sub h₁ h₂, integral_const_mul, integral_const_mul, mass' ht,
    show s ^ 2 * t ^ 3 * (1 / t ^ 3) = s ^ 2 by field_simp] at hu
  exact hu

theorem single_probe (ht : 0 < t) (hn : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ)
    (hm : Measurable ρ) (z : X) (h : ∫ a, count (t, z) a ∂P = mean ρ (t, z)) :
    mean ρ (t, z) ^ 2 ≤ (∫ a, pairs (t, z) a ∂P) + loss ρ (t, z) := by
  rcases le_total (mean ρ (t, z)) 1 with hm' | hm'
  · have hp : 0 ≤ ∫ a, pairs (t, z) a ∂P := integral_nonneg (pairs_nonneg _)
    linarith [lower ht hn hi hm z hm']
  · linarith [variance h, lower ht hn hi hm z le_rfl]

end
end QM.ManyBody.LiebOxford
