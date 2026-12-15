/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import QM.ManyBody.Torus.Ring.Thermal
import QM.ManyBody.Torus.Ring.DiscreteKinetic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Continuum limit of the free-ring partition function

Centering the Fourier indices counts every lattice mode once and gives a Gaussian
bound independent of the mesh. The physical circumference is fixed at one.

## Main results

* `tendsto_discreteHeatTrace` gives the limit at every positive inverse temperature.
-/

public section

namespace QM.ManyBody.Torus.Ring

open Filter Real Finset
open scoped Topology

private noncomputable def energy (M : ℕ) (k : ℤ) : ℝ :=
  4 * (M : ℝ) ^ 2 * sin (π * k / M) ^ 2

/-- All lattice modes, with the positive endpoint included for even mesh sizes. -/
private def modes (M : ℕ) : Finset ℤ := Ioc ((M : ℤ) / 2 - M) ((M : ℤ) / 2)

private theorem centered_sum (β : ℝ) {M : ℕ} (hM : 0 < M) :
    ∑ j ∈ range M, exp (-β * energy M j) = ∑ k ∈ modes M, exp (-β * energy M k) := by
  let center (j : ℕ) : ℤ := if (j : ℤ) ≤ (M : ℤ) / 2 then j else (j : ℤ) - M
  let index (k : ℤ) := (if 0 ≤ k then k else k + M).toNat
  apply sum_nbij' center index
  · intro j hj
    simp only [mem_range] at hj
    simp only [modes, mem_Ioc, center]
    split <;> omega
  · intro k hk
    simp only [modes, mem_Ioc] at hk
    simp only [mem_range, index]
    split <;> omega
  · intro j hj
    simp only [mem_range] at hj
    simp only [center, index]
    split <;> split <;> omega
  · intro k hk
    simp only [modes, mem_Ioc] at hk
    simp only [center, index]
    split <;> split <;> omega
  · intro j _
    dsimp only [center]
    split
    · rfl
    · have hangle : π * ((j : ℝ) - M) / M = π * j / M - π := by
        field_simp
      simp [energy, Int.cast_sub, hangle, sin_sub_pi]

private theorem energy_lower {M : ℕ} (hM : 0 < M) {k : ℤ} (hk : k ∈ modes M) :
    16 * (k : ℝ) ^ 2 ≤ energy M k := by
  simp only [modes, mem_Ioc] at hk
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have habs : 2 * |(k : ℝ)| ≤ M := by
    rcases le_total (0 : ℝ) k with h | h
    · rw [abs_of_nonneg h]
      exact_mod_cast (show 2 * k ≤ (M : ℤ) by omega)
    · rw [abs_of_nonpos h]
      exact_mod_cast (show 2 * -k ≤ (M : ℤ) by omega)
  have heq : |π * k / (M : ℝ)| = π * |(k : ℝ)| / M := by
    rw [abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hM']
  have hangle : |π * k / (M : ℝ)| ≤ π / 2 := by
    rw [heq, div_le_iff₀ hM']
    nlinarith [mul_le_mul_of_nonneg_left habs pi_pos.le]
  have hs := mul_abs_le_abs_sin hangle
  rw [heq] at hs
  have hlin : 2 * |(k : ℝ)| ≤ (M : ℝ) * |sin (π * k / M)| := by
    field_simp [pi_ne_zero, hM'.ne'] at hs
    nlinarith
  have hsq := pow_le_pow_left₀ (by positivity) hlin 2
  simp only [mul_pow, sq_abs] at hsq
  unfold energy
  linarith

/-- The partition function of the finite-difference Laplacian on the unit ring
converges to the free continuum heat trace as the mesh is refined. -/
theorem tendsto_discreteHeatTrace {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun M : ℕ ↦ ∑ j ∈ range M,
      exp (-β * (4 * (M : ℝ) ^ 2 * sin (π * j / M) ^ 2))) atTop (𝓝 (freeHeatTrace β)) := by
  let weight (M : ℕ) (k : ℤ) := if k ∈ modes M then exp (-β * energy M k) else 0
  have hbound : Summable (fun k : ℤ ↦ exp (-β * (16 * (k : ℝ) ^ 2))) := by
    apply (hasSum_freeHeatTrace (β := 4 * β / π ^ 2) (by positivity)).summable.congr
    intro k
    rw [fluxModeEnergy_zero_flux]
    congr 1
    field_simp [pi_ne_zero]
    ring
  have hlim (k : ℤ) : Tendsto (fun M ↦ weight M k) atTop (𝓝 (exp (-β * fluxModeEnergy 0 k))) := by
    rw [fluxModeEnergy_zero_flux]
    apply (continuous_exp.continuousAt.tendsto.comp
      ((tendsto_discreteKineticEnergy k).const_mul (-β))).congr'
    filter_upwards [eventually_ge_atTop (2 * (k.toNat + (-k).toNat) + 2)] with M hM
    have hk : k ∈ modes M := by
      simp only [modes, mem_Ioc]
      omega
    simp [weight, hk, energy]
  have hdom : ∀ᶠ M : ℕ in atTop, ∀ k, ‖weight M k‖ ≤ exp (-β * (16 * (k : ℝ) ^ 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM k
    by_cases hk : k ∈ modes M
    · simp only [weight, ite_eq_left hk, Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
      exact mul_le_mul_of_nonpos_left (energy_lower hM hk) (by linarith)
    · simp [weight, hk, (exp_pos _).le]
  apply (tendsto_tsum_of_dominated_convergence hbound hlim hdom).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
  change (∑' k, weight M k) = ∑ j ∈ range M, exp (-β * energy M j)
  rw [centered_sum β hM, tsum_eq_sum (s := modes M) (fun k hk ↦ by simp [weight, hk])]
  exact sum_congr rfl fun k hk ↦ ite_eq_left hk

/-- Uniform coercivity for frequencies in a centered odd grid. -/
theorem odd_energy_lower (b : ℕ) {k : ℤ} (hk : k ∈ Icc (-(b : ℤ)) b) :
    16 * (k : ℝ) ^ 2 ≤ 4 * ((2 * b + 1 : ℕ) : ℝ) ^ 2 * sin (π * k / (2 * b + 1 : ℕ)) ^ 2 := by
  apply energy_lower (show 0 < 2 * b + 1 by omega)
  simp only [modes, mem_Ioc, mem_Icc] at *
  omega

end QM.ManyBody.Torus.Ring
