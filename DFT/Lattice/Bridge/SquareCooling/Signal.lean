/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SquareCooling.Center

/-!
# The hidden thermal signal near a square crossing

Normalize by the same visible level on both coordinates.
The remaining relative weight controls the entire crossover.

## Main results

* `coordinates` determines both limits from one relative weight.
* `scaled_hidden` retains the coefficient of an exponentially small signal.
-/

namespace DFT.Lattice.Bridge.SquareCooling

noncomputable section
open Real Matrix Filter Topology
open DFT.Lattice.HK DFT.Lattice.KohnSham.Thermal Square
open Ensemble.SquareGOK (radius radius_pos radius_sq)

variable {u a β : ℝ}

lemma hidden_formula (β u a : ℝ) : contrast β a u =
    decay β (radius u - radius a) *
      (ratio a * ((1 - decay β (2 * radius a)) / den β u a)) := by
  rw [contrast,partition_comm,← mul_div_mul_right _ (partition β u a) (exp_pos (-scale β u)).ne',
    scaled_partition,sub_mul,← Real.exp_add,← Real.exp_add]
  have he : exp (scale β a + -scale β u) = decay β (radius u - radius a) := by
    unfold scale decay
    congr 1
    ring
  have hh : exp (-scale β a + -scale β u) =
      decay β (radius u - radius a) * decay β (2 * radius a) := by
    unfold scale decay
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he,hh,ratio]
  ring

lemma fixed_decay {x : ℝ} (hx : 0 < x) :
    Tendsto (fun β => decay β x) atTop (𝓝 0) := by
  have hh := (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_mul_const
    (mul_pos (two_pos : (0 : ℝ) < 2) hx)
  exact (tendsto_exp_neg_atTop_nhds_zero.comp hh).congr fun β => by
    change exp (-(β * (2 * x))) = exp _
    congr 1
    ring

lemma variable_decay {f : ℝ → ℝ} (hf : ∀ β, 1 ≤ f β) :
    Tendsto (fun β => decay β (f β)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (fixed_decay one_pos) (Eventually.of_forall fun β => (decay_pos _ _).le) ?_
  filter_upwards [eventually_gt_atTop 0] with β hb using decay_anti hb (hf β)

lemma radius_one (a : ℝ) : 1 ≤ radius a := by
  have := radius_pos a
  nlinarith [radius_sq a]

variable {f : ℝ → ℝ} {w : ℝ}

lemma den_limit (hw : Tendsto (fun β => decay β (radius u - radius (f β))) atTop (𝓝 w)) :
    Tendsto (fun β => den β u (f β)) atTop (𝓝 (1 + w)) := by
  have hu := radius_pos u
  have hl := fixed_decay (mul_pos two_pos hu)
  have hr := fixed_decay hu
  have hx := variable_decay (f := fun β => radius u + radius (f β))
    (fun β => by linarith [radius_one (f β)])
  have he := ((((hl.const_add 1).add (hr.const_mul 2)).add hw).add hx)
  simpa [den] using he

theorem coordinates (hf : Tendsto f atTop (𝓝 a)) (hp : 0 ≤ w)
    (hw : Tendsto (fun β => decay β (radius u - radius (f β))) atTop (𝓝 w)) :
    Tendsto (fun β => contrast β u (f β)) atTop (𝓝 (ratio u / (1 + w))) ∧
    Tendsto (fun β => contrast β (f β) u) atTop (𝓝 (w * (ratio a / (1 + w)))) := by
  have hd := den_limit hw
  have hn : 1 + w ≠ 0 := by positivity
  have hr := variable_decay (f := fun β => 2 * radius (f β))
    (fun β => by linarith [radius_one (f β)])
  have hc : Continuous ratio := continuous_id.div
    (show Continuous radius by unfold radius; fun_prop) (fun u => (radius_pos u).ne')
  constructor
  · have hh := (((fixed_decay (mul_pos two_pos (radius_pos u))).const_sub 1).div hd hn).const_mul
      (ratio u)
    rw [sub_zero,← mul_div_assoc,mul_one] at hh
    exact hh.congr fun β => (scaled _ _ _).symm
  have hh := hw.mul (((hc.tendsto a).comp hf).mul ((hr.const_sub 1).div hd hn))
  rw [sub_zero,← mul_div_assoc,mul_one] at hh
  exact hh.congr fun β => (hidden_formula _ _ _).symm

theorem scaled_hidden (ha : radius a < radius u) :
    Tendsto (fun β => exp (2 * β * (radius u - radius a)) * contrast β a u)
      atTop (𝓝 (ratio a)) := by
  have hd := den_limit (f := fun _ => a) (fixed_decay (sub_pos.mpr ha))
  have hh := (((fixed_decay (mul_pos two_pos (radius_pos a))).const_sub 1).div hd
    (by norm_num)).const_mul (ratio a)
  rw [sub_zero,add_zero,div_one,mul_one] at hh
  refine hh.congr fun β => ?_
  rw [hidden_formula,← mul_assoc,decay,← Real.exp_add]
  rw [show 2 * β * (radius u - radius a) + -2 * β * (radius u - radius a) = 0 by ring,
    Real.exp_zero,one_mul]
  rfl

end

end DFT.Lattice.Bridge.SquareCooling
