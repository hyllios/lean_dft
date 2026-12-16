/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.ThermalDimer.Window

/-!
# Simultaneous stability at all fillings

After the minimum slope is removed, both the two shifts of the
energies and the rotations of the orbitals have the correct sign.
This gives a finite inverse estimate anywhere in a spectral window.

## Main results

* `joint` controls both potential errors by both density errors.
-/

namespace DFT.Lattice.Bridge.ThermalDimer

noncomputable section
open Real Filter Topology Propagator QM.Finite.Bands.Response

variable {t v a β n x d : ℝ}

variable {u b B : ℝ}

def BoundedLevels (B t a v : ℝ) :=
  |a - energy t v| ≤ B ∧ |a + energy t v| ≤ B

lemma tilt (ht : 0 < t) (v u : ℝ) :
    0 ≤ (u - v) * Mixing.density t v - (energy t v - energy t u) := by
  have hv := energy_pos ht v
  have hu := energy_pos ht u
  have hh : t ^ 2 + u * v ≤ energy t u * energy t v := by
    have hc : (t ^ 2 + u * v) ^ 2 ≤ (energy t u * energy t v) ^ 2 := by
      rw [mul_pow,Mixing.gap_sq,Mixing.gap_sq]
      nlinarith [sq_nonneg (t * (v-u))]
    nlinarith [mul_pos hu hv]
  rw [Mixing.density,sub_nonneg,← mul_div_assoc,le_div_iff₀ hv]
  nlinarith [Mixing.gap_sq t v]

def sumW (β B t a v : ℝ) :=
  window β B (a - energy t v) + window β B (a + energy t v)

def diffW (β B t a v : ℝ) :=
  window β B (a - energy t v) - window β B (a + energy t v)

lemma signW (hb : 0 < β) (ht : 0 < t) (hv : BoundedLevels B t a v) :
    0 ≤ diffW β B t a v := by
  exact sub_nonneg.mpr (remainder_anti hb B (abs_le.mp hv.1) (abs_le.mp hv.2)
    (by linarith [energy_pos ht v]))

lemma residual (hb : 0 < β) (ht : 0 < t)
    (hv : BoundedLevels B t a v) (hu : BoundedLevels B t b u) :
    0 ≤ (a-b) * (sumW β B t b u - sumW β B t a v) +
      (v-u) * (Mixing.density t u * diffW β B t b u - Mixing.density t v * diffW β B t a v) := by
  have hl := monotonicity hb hv.1 hu.1
  have hr := monotonicity hb hv.2 hu.2
  have hp := mul_nonneg (tilt ht v u) (signW hb ht hv)
  have hq := mul_nonneg (tilt ht u v) (signW hb ht hu)
  unfold sumW diffW at *
  linear_combination hl + hr + hp + hq

lemma shift (β B t a v : ℝ) :
    sumW β B t a v = number β t a v + 2 * slope β B * a := by
  unfold sumW window number
  ring

lemma rotate (ht : 0 < t) (β B a v : ℝ) :
    Mixing.density t v * diffW β B t a v = moment β t a v + 2 * slope β B * v := by
  have hh := energy_pos ht v
  unfold diffW window moment split Mixing.density
  field_simp
  ring

theorem joint (hb : 0 < β) (ht : 0 < t)
    (hv : BoundedLevels B t a v) (hu : BoundedLevels B t b u) :
    4 * slope β B ^ 2 * ((a-b)^2 + (v-u)^2) ≤
      (number β t b u - number β t a v)^2 + (moment β t b u - moment β t a v)^2 := by
  have hh := residual hb ht hv hu
  rw [shift,shift,rotate ht,rotate ht] at hh
  have hp := mul_nonneg (slope_pos hb B).le hh
  linear_combination 4 * hp +
    sq_nonneg (number β t b u - number β t a v - 2 * slope β B * (a-b)) +
    sq_nonneg (moment β t b u - moment β t a v - 2 * slope β B * (v-u))

end

end DFT.Lattice.Bridge.ThermalDimer
