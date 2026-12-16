/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.ThermalDimer.Charge

/-!
# Static charge and bias response on the dimer

The derivative contains both changes of level populations and
rotation of the occupied orbital. The latter contributes only
to the bias response.

## Main results

* `scalar_column` and `bias_column` compute the negative Jacobian.
* `determinant` and `positive` establish invertibility.
-/

namespace DFT.Lattice.Bridge.ThermalDimer

noncomputable section
open Real Filter Topology Propagator QM.Finite.Bands.Response

variable {t v a β n x d : ℝ}

def total (β t a v : ℝ) :=
  slope β (a - energy t v) + slope β (a + energy t v)

def cross (β t a v : ℝ) :=
  Mixing.density t v * (slope β (a - energy t v) - slope β (a + energy t v))

def rotation (β t a v : ℝ) := t ^ 2 / energy t v ^ 3 * split β t a v

def longitudinal (β t a v : ℝ) :=
  rotation β t a v + Mixing.density t v ^ 2 * total β t a v

lemma slope_eq (β z : ℝ) : slope β z = β * fermi β z * (1 - fermi β z) := by
  unfold QM.Finite.Bands.Response.slope fermi
  field_simp
  ring

theorem scalar_column (β t a v : ℝ) :
    HasDerivAt (fun z => number β t z v) (-total β t a v) a ∧
    HasDerivAt (fun z => moment β t z v) (-cross β t a v) a := by
  have hp := (fermi_derivative β _).comp a ((hasDerivAt_id' a).sub_const (energy t v))
  have hq := (fermi_derivative β _).comp a ((hasDerivAt_id' a).add_const (energy t v))
  constructor
  · convert hp.add hq using 1
    · rfl
    unfold total
    ring
  convert (hp.sub hq).const_mul (Mixing.density t v) using 1
  · rfl
  unfold cross
  ring

theorem bias_column (ht : 0 < t) (β a v : ℝ) :
    HasDerivAt (number β t a) (-cross β t a v) v ∧
    HasDerivAt (moment β t a) (-longitudinal β t a v) v := by
  have hp := (fermi_derivative β _).comp v ((Mixing.gap_derivative ht v).const_sub a)
  have hq := (fermi_derivative β _).comp v ((Mixing.gap_derivative ht v).const_add a)
  constructor
  · convert hp.add hq using 1
    · rfl
    unfold cross Mixing.density
    ring
  convert (Mixing.response ht v).mul (hp.sub hq) using 1
  · rfl
  unfold longitudinal rotation total Mixing.slope Mixing.density split
  simp only [Function.comp_apply,Pi.sub_apply]
  ring

def det (β t a v : ℝ) :=
  total β t a v * longitudinal β t a v - cross β t a v ^ 2

theorem determinant (β t a v : ℝ) :
    det β t a v = total β t a v * rotation β t a v +
      4 * Mixing.density t v ^ 2 * slope β (a - energy t v) * slope β (a + energy t v) := by
  unfold det longitudinal cross total
  ring

lemma slope_pos (hb : 0 < β) (z : ℝ) : 0 < slope β z := by
  unfold QM.Finite.Bands.Response.slope
  positivity

theorem positive (hb : 0 < β) (ht : 0 < t) (a v : ℝ) :
    0 < total β t a v ∧ 0 < longitudinal β t a v ∧ 0 < det β t a v := by
  have hp := slope_pos hb (a - energy t v)
  have hq := slope_pos hb (a + energy t v)
  have he := energy_pos ht v
  have hr : 0 < rotation β t a v := mul_pos (by positivity) (split_pos hb ht a v)
  have hs : 0 < total β t a v := add_pos hp hq
  rw [determinant,longitudinal]
  exact ⟨hs,by positivity,by positivity⟩

end

end DFT.Lattice.Bridge.ThermalDimer
