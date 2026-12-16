/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.ThermalDimer.Susceptibility

/-!
# The minimum Fermi slope in a spectral window

Subtract the minimum response on a bounded energy interval.
The remaining population law is still decreasing there.

## Main results

* `remainder_anti` gives the scalar inequality for simultaneous errors.
-/

namespace DFT.Lattice.Bridge.ThermalDimer

noncomputable section
open Real Filter Topology Propagator QM.Finite.Bands.Response

variable {t v a β n x d : ℝ}

variable {B y : ℝ}

def window (β B z : ℝ) := fermi β z + slope β B * z

lemma window_bound (hb : 0 < β) (hx : |x| ≤ B) : slope β B ≤ slope β x := by
  have he : slope β |x| = slope β x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,even_slope]
  rw [← he]
  have hh : exp (β * |x|) ≤ exp (β * B) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hb.le)
  have hl : 1 ≤ exp (β * |x|) := Real.one_le_exp (by positivity)
  have hp := one_le_mul_of_one_le_of_one_le hl (hl.trans hh)
  unfold QM.Finite.Bands.Response.slope
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination β * (mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hp))

theorem remainder_anti (hb : 0 < β) (B : ℝ) :
    AntitoneOn (window β B) (Set.Icc (-B) B) := by
  have hh : ∀ z, HasDerivAt (window β B) (-slope β z + slope β B) z := by
    intro z
    have he := (fermi_derivative β z).add ((hasDerivAt_id' z).const_mul (slope β B))
    rw [mul_one] at he
    exact he
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun z _ => (hh z).continuousAt.continuousWithinAt)
    (fun z _ => (hh z).differentiableAt.differentiableWithinAt) ?_
  intro z hz
  rw [(hh z).deriv]
  linarith [window_bound hb (abs_le.mpr (show z ∈ Set.Icc (-B) B from interior_subset hz))]

lemma monotonicity (hb : 0 < β) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    0 ≤ (x-y) * (window β B y - window β B x) := by
  rcases le_total y x with h|h
  · exact mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (remainder_anti hb B (abs_le.mp hy) (abs_le.mp hx) h))
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
    (sub_nonpos.mpr (remainder_anti hb B (abs_le.mp hx) (abs_le.mp hy) h))

end

end DFT.Lattice.Bridge.ThermalDimer
