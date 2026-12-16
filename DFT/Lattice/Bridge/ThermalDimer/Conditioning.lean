/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.ThermalDimer.Susceptibility

/-!
# Stability of the inverse at unit filling

The derivative from rotation of the eigenvectors supplies a
uniform lower bound on both thermal responses in a bias window.
The mean value theorem then controls finite changes in the bias.

## Main results

* `stability` bounds bias errors by occupation errors.
-/

namespace DFT.Lattice.Bridge.ThermalDimer

noncomputable section
open Real Filter Topology Propagator QM.Finite.Bands.Response

variable {t v a β n x d : ℝ}

variable {V u : ℝ}

def floorResponse (β t V : ℝ) := t ^ 2 / energy t V ^ 3 * tanh (β * t)

lemma floor_pos (hb : 0 < β) (ht : 0 < t) (V : ℝ) : 0 < floorResponse β t V :=
  mul_pos (div_pos (sq_pos_of_pos ht) (pow_pos (energy_pos ht V) _))
    (((Mixing.thermal hb).range t ht).1)

lemma lower (hb : 0 < β) (ht : 0 < t) (hv : |v| ≤ V) :
    floorResponse β t V ≤ longitudinal (2 * β) t 0 v := by
  have he := energy_pos ht v
  have hl : t ≤ energy t v := by nlinarith [Mixing.gap_sq t v]
  have hu : energy t v ≤ energy t V := by
    unfold energy
    exact Real.sqrt_le_sqrt (by nlinarith [abs_nonneg v,sq_abs v])
  have hs : split (2 * β) t 0 v = tanh (β * energy t v) := by
    rw [split,zero_add,zero_sub,Mixing.thermal_difference,show 2 * β / 2 = β by ring]
  have hp := (positive (show 0 < 2 * β by positivity) ht 0 v).1
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hp.le))
  rw [rotation,hs]
  exact mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos he _)
      (pow_le_pow_left₀ he.le hu 3))
    (Mixing.tanh_strict.monotone (mul_le_mul_of_nonneg_left hl hb.le))
    (((Mixing.thermal hb).range t ht).1.le) (by positivity)

lemma biased (β t v : ℝ) :
    moment (2 * β) t 0 v = Mixing.output t (fun r => tanh (β * r)) v := by
  rw [unit_moment,show 2 * β / 2 = β by ring]

lemma difference (hb : 0 < β) (ht : 0 < t) (hu : |u| ≤ V) (hv : |v| ≤ V) (h : u < v) :
    floorResponse β t V * |v - u| ≤ |moment (2 * β) t 0 v - moment (2 * β) t 0 u| := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (moment (2 * β) t 0)
    (fun z => -longitudinal (2 * β) t 0 z) h
    (fun z _ => (bias_column ht (2 * β) 0 z).2.continuousAt.continuousWithinAt)
    (fun z _ => (bias_column ht (2 * β) 0 z).2)
  have hz' : |z| ≤ V := abs_le.mpr
    ⟨(abs_le.mp hu).1.trans hz.1.le,hz.2.le.trans (abs_le.mp hv).2⟩
  have ha := lower hb ht hz'
  rw [← (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he,abs_mul,abs_neg,
    abs_of_pos ((floor_pos hb ht V).trans_le ha)]
  exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

theorem stability (hb : 0 < β) (ht : 0 < t) (hu : |u| ≤ V) (hv : |v| ≤ V) :
    |v - u| ≤ |Mixing.output t (fun r => tanh (β * r)) v -
      Mixing.output t (fun r => tanh (β * r)) u| / floorResponse β t V := by
  rw [le_div_iff₀ (floor_pos hb ht V),mul_comm,← biased,← biased]
  rcases lt_trichotomy u v with h|rfl|h
  · exact difference hb ht hu hv h
  · simp
  rw [abs_sub_comm v u,abs_sub_comm (moment _ _ _ v)]
  exact difference hb ht hv hu h

end

end DFT.Lattice.Bridge.ThermalDimer
