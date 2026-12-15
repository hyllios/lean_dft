/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseCubic.Repulsive.Equation
import QM.ManyBody.Bose.Fluctuations

/-!
# Finite-volume number equation with repulsion in momentum space

## Main results

* `exists_calibration` fixes the mean density exactly for every sufficiently
  large box at each small positive source.
* `zero` gives vanishing order at zero source for every finite box.
-/

namespace DFT.Lattice.Bridge.BoseCloud.Cubic.Repulsive

open Filter Topology Set Real
noncomputable section
open QM.ManyBody.Bose.Repulsive QM.Finite

variable {β u h : ℝ} (hb : 0 < β) (hu : 0 < u)

/-- Side length is (j+1)². Cubic grids are indexed by side minus one. -/
def grid (j : ℕ) := (j + 1) ^ 2 - 1

/-- The repulsive-mode construction uses the square root of the volume. -/
def scale (j : ℕ) := (j + 1) ^ 3

theorem volume (j : ℕ) : (grid j + 1) ^ 3 = scale j ^ 2 := by
  rw [grid, Nat.sub_add_cancel (Nat.one_le_pow 2 (j + 1) (by omega)), scale,
    ← pow_mul, ← pow_mul]

lemma grid_limit : Tendsto grid atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro j
  unfold grid
  simp only [id_eq]
  have hh : j + 1 ≤ (j + 1) ^ 2 := by nlinarith
  omega

lemma scale_limit : Tendsto scale atTop atTop :=
  (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp (tendsto_add_atTop_nat 1)

/-- The physical Gibbs data are the mode averages of the independent factors. -/
def coherent (β h : ℝ) (j : ℕ) (μ : ℝ) :=
  QM.ManyBody.Bose.Repulsive.amplitude (scale j) β μ h

def condensateMode (β h : ℝ) (j : ℕ) (μ : ℝ) :=
  QM.ManyBody.Bose.Repulsive.density (scale j) β μ h

def totalDensity (β h : ℝ) (j : ℕ) (μ : ℝ) :=
  condensateMode β h j μ + bath β (grid j) μ

def Calibrated (β u h : ℝ) (j : ℕ) (μ : ℝ) :=
  μ ∈ Icc (u / 2) (2 * u) ∧ totalDensity β h j μ = target β u

lemma zero (β μ : ℝ) (j : ℕ) : coherent β 0 j μ = 0 := zero_source _ _ _

lemma continuous_total (β h : ℝ) (j : ℕ) : Continuous (totalDensity β h j) := by
  have he : Continuous (fun μ ↦ QM.ManyBody.Bose.Repulsive.energy (scale j) μ h) := by
    unfold QM.ManyBody.Bose.Repulsive.energy
    fun_prop
  have hh : Continuous (fun μ ↦ ρ (scale j) β μ h) :=
    continuous_gibbs he (fun μ ↦ hermitian _ μ _) (β * (scale j : ℝ) ^ 2)
  exact (Complex.continuous_re.comp (hh.matrix_mul
    (continuous_const (y := D (scale j)))).matrix_trace).add (bath_continuous β (grid j))

include hb in
lemma total_limit {μ : ℝ} (hp : 0 < μ) (hh : 0 < h) :
    Tendsto (fun j ↦ totalDensity β h j μ) atTop (𝓝 (branch μ h ^ 2 + population β μ)) :=
  ((QM.ManyBody.Bose.Repulsive.bulk hb hp hh).2.comp scale_limit).add
    ((bath_limit hb μ).comp grid_limit)

include hb hu

theorem exists_calibration : ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ᶠ j in atTop, ∃ μ, Calibrated β u h j μ := by
  have ha : 0 < u / 2 := by positivity
  have hb' : 0 < 2 * u := by positivity
  have hl : radius (u / 2) ^ 2 + population β (u / 2) < target β u := by
    rw [radius_sq ha, target]
    linarith [population_mono hb (show u / 2 ≤ u by linarith)]
  have hr : target β u < radius (2 * u) ^ 2 + population β (2 * u) := by
    rw [radius_sq hb', target]
    linarith [population_mono hb (show u ≤ 2 * u by linarith)]
  filter_upwards [self_mem_nhdsWithin,
    (((branch_limit ha).pow 2).add_const _).eventually (gt_mem_nhds hl),
    (((branch_limit hb').pow 2).add_const _).eventually (lt_mem_nhds hr)] with h hh h1 h2
  filter_upwards [(total_limit hb ha hh).eventually (gt_mem_nhds h1),
    (total_limit hb hb' hh).eventually (lt_mem_nhds h2)] with j hj hj'
  exact intermediate_value_Icc (by linarith : u / 2 ≤ 2 * u)
    (continuous_total β h j).continuousOn (show target β u ∈ _ from ⟨le_of_lt hj, le_of_lt hj'⟩)

end
end DFT.Lattice.Bridge.BoseCloud.Cubic.Repulsive
