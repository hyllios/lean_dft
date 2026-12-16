/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.DimerLimit.Support

/-!
# Density scale of the atomic plateau

The field remains finite while the charge shrinks quadratically
with hopping. The scaled curve is strictly increasing on the
entire parameter interval.

## Main results

* `fixed_ratio` gives the field and the leading density coefficient.
* `strict_scale` orders the limiting coefficients.
-/

namespace DFT.Lattice.Bridge.DimerLimit

noncomputable section
open Matrix Real Filter Topology HubbardDimer
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z : ℝ}

def profile (U r : ℝ) := 8 * r / (U ^ 2 * (1 - r ^ 2) ^ 2)

lemma rational (ht : 0 < t) (hu : 0 ≤ U) (hr : |r| < 1) :
    charge t U r / t ^ 2 = 16 * r / ((1 - r ^ 2) * (gap t U r + U) * den t U r) := by
  have hd := den_pos ht hu hr
  have hg := hu.trans_lt (strict ht _ hr)
  have he := margin hr
  rw [charge,root]
  field_simp
  linear_combination r * identity t U hr

lemma gap_limit {f : ℝ → ℝ} (hu : 0 ≤ U) (hr : |r| < 1)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 r)) :
    Tendsto (fun t => gap t U (f t)) (𝓝[>] 0) (𝓝 U) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := ((((ht.pow 2).const_mul 16).div ((hf.pow 2).const_sub 1)
    (margin hr).ne').const_add (U ^ 2)).sqrt
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,add_zero,Real.sqrt_sq hu] at hh
  exact hh

lemma potential_limit {f : ℝ → ℝ} (hu : 0 ≤ U) (hr : |r| < 1)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 r)) :
    Tendsto (fun t => potential t U (f t)) (𝓝[>] 0) (𝓝 (-U*r)) := by
  have hh := (hf.neg.mul ((gap_limit hu hr hf).const_add U)).div_const 2
  rw [show -r * (U + U) / 2 = -U * r by ring] at hh
  exact hh

theorem fixed_ratio (hu : 0 < U) (hr : |r| < 1) :
    Tendsto (fun t => potential t U r) (𝓝[>] 0) (𝓝 (-U*r)) ∧
    Tendsto (fun t => charge t U r / t ^ 2) (𝓝[>] 0) (𝓝 (profile U r)) := by
  refine ⟨potential_limit hu.le hr tendsto_const_nhds,?_⟩
  have hh := gap_limit hu.le hr (f := fun _ => r) tendsto_const_nhds
  have hg : 0 < U - U * r ^ 2 := by linarith [mul_pos hu (margin hr)]
  have he := margin hr
  have hd := (((hh.add_const U).const_mul (1 - r ^ 2)).mul (hh.sub_const (U * r ^ 2)))
  have ha := (tendsto_const_nhds (x := 16 * r)).div hd (by positivity)
  have eq : 16 * r / ((1 - r ^ 2) * (U + U) * (U - U * r ^ 2)) = profile U r := by
    unfold profile
    field_simp
    ring
  rw [eq] at ha
  refine ha.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (rational ht hu.le hr).symm

theorem strict_scale (hu : 0 < U) : StrictMonoOn (profile U) (Set.Ioo (-1) 1) := by
  have hh := radial (f := fun r => 8 / (U ^ 2 * (1 - r ^ 2) ^ 2))
    (fun r hr => by have he := margin hr; positivity) (by
      intro r s hs he
      have hp := margin hs
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact pow_le_pow_left₀ hp.le (by nlinarith [sq_abs r,sq_abs s,abs_nonneg r]) _)
  convert hh using 1
  funext r
  unfold profile
  ring

end

end DFT.Lattice.Bridge.DimerLimit
