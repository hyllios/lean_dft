/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Polariton.Lines

/-!
# Response zeros and the mixed determinant

## Main results

* `factor` writes the two-line denominator in the two probe coordinates.
* `between` locates both diagonal response zeros strictly inside the gap.
-/

namespace DFT.Lattice.Bridge.Polariton

noncomputable section
open Matrix Real
open Crossing

def c (d g : ℝ) := 1 + 4*g^2/(d+1)
def b₀ (d g : ℝ) := d^2 + 4*d*g^2/(d+1)
def couplingSq (d g : ℝ) := 4*d*g^2 / (n d g)^2

variable {d g : ℝ}

lemma n_pos (hd : 0 < d) (hg : 0 < g) : 0 < n d g :=
  div_pos (by linarith) (P_pos hg _)

lemma coupled (hd : 0 < d) (hg : 0 < g) : 0 < couplingSq d g := by
  have hn := n_pos hd hg
  unfold couplingSq
  positivity

lemma expanded (d g s : ℝ) :
    denom d g s = s^2 - (d^2+1+4*g^2)*s + d^2 := by
  have h : lo d g ^ 2 + hi d g ^ 2 = d^2+1+4*g^2 := by
    unfold lo hi
    linarith [P_sq d g,M_sq d g]
  rw [denom]
  linear_combination -s*h + (lo d g*hi d g+d)*gap_product d g

lemma sum_zeros (hd : 0 < d) (g : ℝ) :
    b₀ d g + c d g = d^2+1+4*g^2 := by
  unfold b₀ c
  field_simp
  ring

lemma product_zeros (hd : 0 < d) (hg : 0 < g) :
    b₀ d g * c d g - couplingSq d g = d^2 := by
  have hp := P_pos hg d
  unfold b₀ c couplingSq n
  field_simp
  linear_combination -4*g^2 * P_sq d g

theorem factor (hd : 0 < d) (hg : 0 < g) (s : ℝ) :
    denom d g s = (s-b₀ d g)*(s-c d g) - couplingSq d g := by
  rw [expanded]
  linear_combination s * sum_zeros hd g - product_zeros hd hg

theorem between (hd : 0 < d) (hg : 0 < g) :
    c d g ∈ Set.Ioo (lo d g ^ 2) (hi d g ^ 2) ∧
    b₀ d g ∈ Set.Ioo (lo d g ^ 2) (hi d g ^ 2) := by
  obtain ⟨hl,hh⟩ := gap_order hd hg
  have hu := pow_lt_pow_left₀ hh hl.le (show 2 ≠ 0 by norm_num)
  have he (s : ℝ) (h : denom d g s < 0) : s ∈ Set.Ioo (lo d g ^ 2) (hi d g ^ 2) := by
    rcases mul_neg_iff.mp h with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact ⟨by linarith,by linarith⟩
    exfalso
    linarith
  constructor <;> apply he <;> rw [factor hd hg] <;> simpa using coupled hd hg

end
end DFT.Lattice.Bridge.Polariton
