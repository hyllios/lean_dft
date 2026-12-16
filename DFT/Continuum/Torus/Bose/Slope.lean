/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Pressure

/-!
# Summing the linear response of the heat traces

## Main results

* `slope_sum` identifies the sum of the heat-trace coefficients with the Bose
  depletion tested against an arbitrary element of the ring dual.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open Set Real Filter Topology ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState Thermal QM.ManyBody.BoseMode

variable {v w : RingDual} {s : RingSpectrum free v} {u : RingSpectrum free w} {β : ℝ}

private lemma bose_series (hb : 0 < β) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n ↦ exp (-time β n * x)) (depletion β x) := by
  have h := (hasSum_geometric_of_norm_lt_one (geom_lt hb hx)).mul_right (exp (-β * x))
  rw [show (1 - exp (-β * x))⁻¹ * exp (-β * x) = depletion β x by
    rw [neg_mul, exp_neg, ← mul_inv, sub_mul, one_mul, inv_mul_cancel₀ (exp_pos _).ne']
    rfl] at h
  exact h.congr_fun (fun n ↦ heat_factor β x n)

/-- Heat trace times the action of the perturbation on the canonical density. -/
def slope (s : RingSpectrum free v) (hb : 0 < β) (k : RingDual) (n : ℕ) :=
  s.partition (time β n) * k (s.gibbs_ensemble (time_pos hb n)).density

theorem slope_sum (hb : 0 < β) (he : ∀ i, 0 < s.E i) (k : RingDual) :
    HasSum (slope s hb k) (2 * k (density s β)) := by
  let d (i : s.Index) := k (stateDensity (s.u i))
  let f (i : s.Index) (n : ℕ) := exp (-time β n * s.E i) * d i
  have hs : HasSum (fun i ↦ depletion β (s.E i) * d i) (2 * k (density s β)) := by
    apply (((density_series s hb he).mapL k).mul_left 2).congr_fun
    intro i
    rw [map_smul, smul_eq_mul]
    dsimp [d]
    ring
  have hf : Summable (Function.uncurry f) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    have H (i : s.Index) : HasSum (fun n ↦ ‖f i n‖) ‖depletion β (s.E i) * d i‖ := by
      have hd : 0 < depletion β (s.E i) := inv_pos.mpr (depletion_den_pos hb (he i))
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos hd]
      apply ((bose_series hb (he i)).mul_right ‖d i‖).congr_fun
      intro n
      unfold f
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact ⟨fun i ↦ (H i).summable, hs.summable.norm.congr fun i ↦ (H i).tsum_eq.symm⟩
  have row (n : ℕ) : HasSum (fun i ↦ f i n) (slope s hb k n) := by
    have ht := time_pos hb n
    apply (((s.gibbs_ensemble ht).density_series.hasSum.mapL k).mul_left
      (s.partition (time β n))).congr_fun
    intro (i : s.Index)
    change f i n = _ * k (s.probability (time β n) i • stateDensity (s.u i))
    rw [map_smul, smul_eq_mul, RingSpectrum.probability]
    dsimp [f, d]
    field_simp [(s.partition_pos ht).ne']
  have hh := hf.prod_symm.hasSum.prod_fiberwise row
  rw [hf.prod_symm.tsum_prod] at hh
  change HasSum _ (∑' n, ∑' i, f i n) at hh
  rw [hf.tsum_comm, show (∑' i, ∑' n, f i n) = 2 * k (density s β) by
    rw [← hs.tsum_eq]
    exact tsum_congr fun i ↦ ((bose_series hb (he i)).mul_right (d i)).tsum_eq] at hh
  exact hh

end DFT.Continuum.Torus.Bose
