/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Polariton.Response

/-!
# Transfer of oscillator strength

The fractions below divide energy-weighted spectral strengths. Equal
fractions need not mean equal squared transition amplitudes.

## Main results

* `resolved` gives the partial fractions for both diagonal responses.
* `transfer_at_resonance` proves that equal sharing occurs exactly at resonance.
-/

namespace DFT.Lattice.Bridge.Polariton

noncomputable section
open Matrix Real
open Crossing

def fraction (d g : ℝ) := (c d g-lo d g^2)/(hi d g^2-lo d g^2)

variable {d g s : ℝ}

lemma sum_sq (hd : 0 < d) (g : ℝ) :
    lo d g ^ 2 + hi d g ^ 2 = b₀ d g + c d g := by
  rw [sum_zeros hd]
  unfold lo hi
  linarith [P_sq d g,M_sq d g]

lemma gap_sq (hd : 0 < d) (hg : 0 < g) : 0 < hi d g^2-lo d g^2 := by
  obtain ⟨hl,hu⟩ := gap_order hd hg
  exact sub_pos.mpr (pow_lt_pow_left₀ hu hl.le (by norm_num))

lemma split_line {l h x : ℝ} (hp : 0 < h - l) (hl : s ≠ l) (hh : s ≠ h) :
    (s-x)/((s-l)*(s-h)) =
      ((x-l)/(h-l))/(s-l) + (1-(x-l)/(h-l))/(s-h) := by
  have ha := sub_ne_zero.mpr hl
  have hb := sub_ne_zero.mpr hh
  field_simp
  ring

theorem resolved (hd : 0 < d) (hg : 0 < g) (hl : s ≠ lo d g ^ 2) (hh : s ≠ hi d g ^ 2) :
    entry d g s (electronic d g) (electronic d g) = 2*d*n d g *
      (fraction d g/(s-lo d g^2)+(1-fraction d g)/(s-hi d g^2)) ∧
    entry d g s (bosonic d g) (bosonic d g) = 2*n d g *
      ((1-fraction d g)/(s-lo d g^2)+fraction d g/(s-hi d g^2)) := by
  have hp := gap_sq hd hg
  have he : (b₀ d g-lo d g^2)/(hi d g^2-lo d g^2) = 1-fraction d g := by
    unfold fraction
    field_simp
    linarith [sum_sq hd g]
  rw [zz hd hg hl hh,qq hd hg hl hh,denom,mul_div_assoc,mul_div_assoc (2*n d g),
    split_line hp hl hh,split_line hp hl hh,he,sub_sub_cancel]
  exact ⟨rfl,rfl⟩

theorem transfer_at_resonance (hd : 0 < d) (hg : 0 < g) :
    fraction d g ∈ Set.Ioo (0 : ℝ) 1 ∧
    (1/2 < fraction d g ↔ d < 1) ∧ (fraction d g = 1/2 ↔ d = 1) ∧
    (fraction d g < 1/2 ↔ 1 < d) := by
  have hp := gap_sq hd hg
  obtain ⟨hl,hu⟩ := (between hd hg).1
  have hz : c d g - b₀ d g = (1-d)*(1+d+4*g^2/(d+1)) := by
    unfold c b₀
    field_simp
    ring
  have hn : 0 < 1+d+4*g^2/(d+1) := by positivity
  have he : (fraction d g - 1/2)*(2*(hi d g^2-lo d g^2)) =
      (1-d)*(1+d+4*g^2/(d+1)) := by
    rw [← hz,fraction]
    field_simp
    linarith [sum_sq hd g]
  have hr : 0 < 2*(hi d g^2-lo d g^2) := mul_pos two_pos hp
  refine ⟨⟨div_pos (sub_pos.mpr hl) hp,(div_lt_iff₀ hp).mpr (by linarith)⟩,?_,?_,?_⟩
  · rw [← sub_pos,← mul_pos_iff_of_pos_right hr,he,mul_pos_iff_of_pos_right hn,sub_pos]
  · rw [← sub_eq_zero,← mul_eq_zero_iff_right hr.ne',he,mul_eq_zero_iff_right hn.ne',sub_eq_zero,
      eq_comm]
  have he' : (1/2-fraction d g)*(2*(hi d g^2-lo d g^2)) =
      (d-1)*(1+d+4*g^2/(d+1)) := by linarith
  rw [← sub_pos,← mul_pos_iff_of_pos_right hr,he',mul_pos_iff_of_pos_right hn,sub_pos]

end
end DFT.Lattice.Bridge.Polariton
