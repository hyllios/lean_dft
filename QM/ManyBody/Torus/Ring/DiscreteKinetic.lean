/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Continuum limit of the discrete ring kinetic energy

On the unit ring with mesh spacing `1/M`, the negative centered second
difference has Fourier symbol `4 M² sin²(π k / M)`.

## Main results

* `tendsto_discreteKineticEnergy` proves convergence of this symbol to the
  kinetic energy of each fixed continuum Fourier mode.
-/

open Filter Real
open scoped Topology

public section

namespace QM.ManyBody.Torus.Ring

/-- Refining the mesh on the unit ring recovers the continuum kinetic energy
of each fixed integer Fourier mode. -/
theorem tendsto_discreteKineticEnergy (k : ℤ) :
    Tendsto (fun M : ℕ ↦ 4 * (M : ℝ) ^ 2 * sin (π * k / M) ^ 2)
      atTop (𝓝 ((2 * π * k) ^ 2)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hs : Tendsto (fun M : ℕ ↦ sinc (π * k / M)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using continuous_sinc.continuousAt.tendsto.comp
      (tendsto_const_div_atTop_nhds_zero_nat (π * k))
  apply Tendsto.congr' _ (by simpa using (hs.pow 2).const_mul ((2 * π * k) ^ 2))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
  have hangle : π * (k : ℝ) / M ≠ 0 := by positivity
  rw [sinc_of_ne_zero hangle]
  field_simp
  ring

end QM.ManyBody.Torus.Ring
