/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SquareCooling.Gibbs
import DFT.Lattice.Bridge.Ensemble.SquareInverse

/-!
# Thermal weights relative to the visible ground level

The lightest correction at zero hidden field has exponent
twice the difference between the two positive radii.

## Main results

* `scaled` expresses the density in terms of four excitation weights.
* `below` compares the positive bias response with its cold value.
-/

namespace DFT.Lattice.Bridge.SquareCooling

noncomputable section
open Real Matrix Filter Topology
open DFT.Lattice.HK DFT.Lattice.KohnSham.Thermal Square
open Ensemble.SquareGOK (radius radius_pos radius_sq)

variable {u a β : ℝ}

def decay (β y : ℝ) := exp (-2 * β * y)

def den (β u a : ℝ) := 1 + decay β (2 * radius u) + 2 * decay β (radius u) +
  decay β (radius u - radius a) + decay β (radius u + radius a)

def ratio (u : ℝ) := u / radius u

lemma decay_pos (β y : ℝ) : 0 < decay β y := exp_pos _

lemma den_gt (β u a : ℝ) : 1 < den β u a := by
  unfold den decay
  linarith [exp_pos (-2 * β * (2 * radius u)),exp_pos (-2 * β * radius u),
    exp_pos (-2 * β * (radius u - radius a)),exp_pos (-2 * β * (radius u + radius a))]

lemma scaled_partition (β u a : ℝ) :
    partition β u a * exp (-scale β u) = den β u a := by
  simp only [partition,den,decay,scale,add_mul,← Real.exp_add]
  rw [add_neg_cancel,Real.exp_zero]
  have he : -(2 * β * radius u) = -2 * β * radius u := by ring
  rw [he,show -2 * β * radius u + -2 * β * radius u = -2 * β * (2 * radius u) by ring,
    show 2 * β * radius a + -2 * β * radius u = -2 * β * (radius u - radius a) by ring,
    show -(2 * β * radius a) + -2 * β * radius u = -2 * β * (radius u + radius a) by ring]
  ring

theorem scaled (β u a : ℝ) : contrast β u a =
    ratio u * ((1 - decay β (2 * radius u)) / den β u a) := by
  rw [contrast,← mul_div_mul_right _ (partition β u a) (exp_pos (-scale β u)).ne',
    scaled_partition,sub_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,← Real.exp_add,
    show -scale β u + -scale β u = -2 * β * (2 * radius u) by unfold scale; ring]
  rfl

theorem below (β a : ℝ) (hu : 0 < u) : contrast β u a < ratio u := by
  have hp := den_gt β u a
  rw [scaled]
  exact mul_lt_of_lt_one_right (div_pos hu (radius_pos u))
    ((div_lt_one (by linarith)).mpr (by linarith [decay_pos β (2 * radius u)]))

lemma central : radius (3 / 4) = 5 / 4 := by
  rw [radius,Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
  norm_num

lemma at_center : ratio (3 / 4) = 3 / 5 := by rw [ratio,central]; norm_num

lemma trivial_radius : radius 0 = 1 := by simp [radius]

lemma ratio_strict : StrictMono ratio := by
  have hh (u : ℝ) : HasDerivAt ratio (1 / (radius u)^3) u := by
    have hp := radius_pos u
    have hd := (hasDerivAt_id' u).div (Ensemble.SquareGOK.radius_deriv u) hp.ne'
    convert hd using 1
    · rfl
    field_simp
    linarith [radius_sq u]
  apply strictMono_of_deriv_pos
  intro u
  rw [(hh u).deriv]
  exact one_div_pos.mpr (pow_pos (radius_pos u) _)

end

end DFT.Lattice.Bridge.SquareCooling
