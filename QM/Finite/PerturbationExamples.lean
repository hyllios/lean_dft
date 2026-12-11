/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.DegeneratePerturbation

/-!
# Finite examples of the thermal perturbation anomaly

## Main results

* `split_curvature` and `split_ground` treat a doublet split at first order.
* `three_curvature` and `three_ground` compare the thermal average and the lowest branch
  when the ground doublet first splits at second order.
-/
namespace QM.Finite.PerturbationExamples

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

private abbrev split := diagonal (![-1, 1] : Fin 2 → ℂ)

/-- A split doublet has a quadratic thermal coefficient linear in inverse temperature. -/
theorem split_curvature {β : ℝ} (hβ : 0 < β) :
    deriv (deriv (fun t : ℝ => freeEnergy ((t : ℂ) • split) β)) 0 / 2 = -β / 2 := by
  have hh : split.IsHermitian := isHermitian_diagonal_iff.mpr (by intro i; fin_cases i <;> simp [IsSelfAdjoint])
  have h := freeEnergy_diagonal_curvature (fun _ : Fin 2 => 0) split hh hβ
  simpa [split, thermalWeight, Fin.sum_univ_two, diagonal_apply] using
    congrArg (fun x : ℝ => x / 2) h

/-- The lower of the two branches is `-|t|`. -/
theorem split_ground (t : ℝ) : groundEnergy ((t : ℂ) • split) = -|t| := by
  rw [groundEnergy, ← spectrum.preimage_algebraMap ℂ, split, ← diagonal_smul, spectrum_diagonal]
  apply IsLeast.csInf_eq
  constructor
  · rcases le_total 0 t with ht | ht
    · exact ⟨0, by simp [abs_of_nonneg ht]⟩
    · exact ⟨1, by simp [abs_of_nonpos ht]⟩
  · rintro x ⟨i,hi⟩
    fin_cases i <;> simp at hi
    · have h : -t = x := Complex.ofReal_injective (by simpa using hi)
      rw [← h]; exact neg_le_neg (le_abs_self t)
    · rw [← hi]; exact neg_abs_le t

private abbrev levels : Fin 3 → ℝ := ![0,0,1]
private abbrev coupling : Matrix (Fin 3) (Fin 3) ℂ := !![0,0,1;0,0,0;1,0,0]
private abbrev three (t : ℝ) := diagonal (fun i => (levels i : ℂ)) + (t : ℂ) • coupling

/-- The three-level thermal curvature averages the two second-order shifts. -/
theorem three_curvature :
    Tendsto (fun β => deriv (deriv (fun t : ℝ => freeEnergy (three t) β)) 0 / 2)
      atTop (𝓝 (-1 / 2 : ℝ)) := by
  have hh : coupling.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [coupling]
  have hg (i : Fin 3) : levels 0 ≤ levels i := by fin_cases i <;> norm_num [levels]
  have h := degenerate_curvature_limit levels 0 coupling hh hg
  norm_num [levels, coupling, groundWeight, Fin.sum_univ_three] at h
  simpa [three, levels, coupling, div_eq_mul_inv] using h

private lemma three_spectrum (t x : ℝ) : x ∈ spectrum ℝ (three t) ↔
    x = 0 ∨ x^2 - x - t^2 = 0 := by
  rw [← spectrum.algebraMap_mem_iff ℂ, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_ne_iff, Matrix.det_fin_three]
  simp [three, levels, coupling, Algebra.algebraMap_eq_smul_one]
  constructor <;> intro h
  · have he : x * (x^2-x-t^2) = 0 := by
      apply Complex.ofReal_injective; push_cast
      linear_combination h
    exact mul_eq_zero.mp he
  · rcases h with rfl | h
    · simp
    · have he := congrArg Complex.ofReal h; push_cast at he
      linear_combination (x : ℂ) * he

/-- The lowest energy in the three-level model, including its value at zero. -/
theorem three_ground (t : ℝ) : groundEnergy (three t) = (1-Real.sqrt (1+4*t^2))/2 := by
  let r := Real.sqrt (1+4*t^2)
  have hr : r^2 = 1+4*t^2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : 1 ≤ r := by nlinarith [sq_nonneg t]
  apply IsLeast.csInf_eq
  constructor
  · apply (three_spectrum ..).mpr; right; change ((1-r)/2)^2 - (1-r)/2 - t^2 = 0; nlinarith
  · intro x hx
    rcases (three_spectrum ..).mp hx with rfl | hx
    · change (1-r)/2 ≤ 0; linarith
    · change (1-r)/2 ≤ x
      by_contra! h
      nlinarith [mul_pos (by linarith : 0 < 1-r-2*x) (by linarith : 0 < 1+r-2*x)]

/-- The true quadratic shift of the lowest branch is minus one. -/
theorem three_ground_coefficient :
    Tendsto (fun t => groundEnergy (three t) / t^2) (𝓝[>] 0) (𝓝 (-1 : ℝ)) := by
  have hc : ContinuousAt (fun t : ℝ => -2 / (1 + Real.sqrt (1 + 4*t^2))) 0 := by fun_prop (disch := norm_num)
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hlim : Tendsto (fun t : ℝ => -2 / (1 + Real.sqrt (1 + 4*t^2))) (𝓝[>] 0) (𝓝 (-1)) := by
    convert ht using 2; norm_num
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [three_ground]
  have hr := Real.sq_sqrt (by positivity : 0 ≤ 1 + 4*t^2)
  field_simp [hp.ne', show 1+Real.sqrt (1+4*t^2) ≠ 0 by positivity]
  nlinarith

end QM.Finite.PerturbationExamples
