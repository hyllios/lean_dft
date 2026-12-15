/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Local
import QM.ManyBody.UniformGas.LocalError

/-! # A quantitative upper bound relative to the finite uniform gas -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

open scoped Topology

variable {a δ : ℝ} {k N : ℕ}

open scoped NNReal

variable {ρ : X → ℝ} {L : ℝ≥0} {z : Index} {x : X}

private lemma finite_bound (h : Profile ρ) (hd : 0 < δ) (hN : 0 < N) (F : Finset Index) :
    search (dense ρ N) / (N : ℝ) ^ (4 / 3 : ℝ) ≤ ∑ i ∈ F, contribution ρ δ N i := by
  have he := packed h hd (F.filter (fun i ↦ 0 < level ρ δ i))
    (fun i hi ↦ (Finset.mem_filter.mp hi).2) hN
  have hu := div_le_div_of_nonneg_right he
    (by positivity : 0 ≤ (N : ℝ) ^ (4 / 3 : ℝ))
  rwa [Finset.sum_div, Finset.sum_filter] at hu

/-- All particle numbers, reference cubes and mesh sizes. -/
theorem quantitative (h : Profile ρ) (hl : Slope ρ L) (hd : 0 < δ)
    (hN : 0 < N) (hk : 0 < k) :
    search (measure (slow ρ N)) / N ≤
      perVolume k * (∫ x, ρ x ^ (4 / 3 : ℝ)) +
        |perVolume k| * penalty L δ N k * ∫ x, ρ x := by
  have ht := hasSum_integral_iUnion (s := grid δ)
    (fun i ↦ cell_measurable (corner δ i) δ) (grid_partition hd)
    (estimate_integrable h L δ N k).integrableOn
  rw [grid_covers hd, Measure.restrict_univ] at ht
  have hi : (∫ x, estimate ρ L δ N k x) =
      perVolume k * (∫ x, ρ x ^ (4 / 3 : ℝ)) +
        |perVolume k| * penalty L δ N k * ∫ x, ρ x := by
    unfold estimate
    rw [integral_add (h.power.const_mul _) (h.integrable.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [slow_energy h hN, ← hi]
  apply ge_of_tendsto' ht
  exact fun F ↦ (finite_bound h hd hN F).trans
    (Finset.sum_le_sum fun i _ ↦ cell_estimate h hl hd hN hk i)

private lemma balance (L : ℝ≥0) (hN : 0 < N) (hk : 0 < k) :
    penalty L √(k / radius N) N k = (8 * L + 3) * √(k / radius N) := by
  have hr := radius_pos hN
  have he := Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) / radius N)
  have hu : 3 * k / (√(k / radius N) * radius N) = 3 * √(k / radius N) := by
    rw [div_eq_iff (by positivity)]
    calc
      _ = 3 * (√(k / radius N) ^ 2 * radius N) := by
        rw [he, div_mul_cancel₀ _ hr.ne']
      _ = _ := by ring
  rw [penalty, hu]
  ring

/-- With mesh width √(k/R), the explicit remainder is proportional to the total mass.
The reference energy still has a separate finite-volume error. -/
theorem balanced (h : Profile ρ) (hl : Slope ρ L) (hN : 0 < N) (hk : 0 < k) :
    search (measure (slow ρ N)) / N ≤
      perVolume k * (∫ x, ρ x ^ (4 / 3 : ℝ)) +
        9 / 2 * (8 * L + 3) * √(k / radius N) * ∫ x, ρ x := by
  have hr := radius_pos hN
  have he := quantitative h hl (by positivity : 0 < √(k / radius N)) hN hk
  have hb : |perVolume k| ≤ 9 / 2 := by
    rw [abs_of_nonpos (perVolume_nonpos k)]
    exact neg_le.mp (bounds.1.trans (bulk_le hk))
  rw [balance L hN hk, ← mul_assoc |perVolume k|] at he
  have hi : 0 ≤ ∫ x, ρ x := integral_nonneg h.nonneg
  exact he.trans (by gcongr)

end QM.ManyBody.UniformGas
end
