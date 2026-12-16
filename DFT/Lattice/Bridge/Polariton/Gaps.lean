/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Crossing.Splitting

/-!
# Parity splittings of the electron–oscillator dimer

The bare electronic gap is d and the oscillator frequency is one.
Use the same two-level rotation for both parity sectors.

## Main results

* `gap_product` fixes the product of the mixed gaps.
* `avoidance` gives the sharp splitting at resonance.
-/

namespace DFT.Lattice.Bridge.Polariton

noncomputable section
open Matrix Real
open Crossing

def center (d : ℝ) := (1+d)/2
def detune (d : ℝ) := (1-d)/2
def P (d g : ℝ) := 2 * radius g (center d)
def M (d g : ℝ) := 2 * radius g (detune d)
def lo (d g : ℝ) := (P d g - M d g)/2
def hi (d g : ℝ) := (P d g + M d g)/2
def bottom (d g : ℝ) := center d - P d g / 2

variable {d g : ℝ}

lemma P_sq (d g : ℝ) : P d g ^ 2 = (d+1)^2 + 4*g^2 := by
  rw [P,mul_pow,radius_sq,center]
  ring

lemma M_sq (d g : ℝ) : M d g ^ 2 = (d-1)^2 + 4*g^2 := by
  rw [M,mul_pow,radius_sq,detune]
  ring

lemma P_pos (hg : 0 < g) (d : ℝ) : 0 < P d g := mul_pos two_pos (radius_pos hg _)
lemma M_pos (hg : 0 < g) (d : ℝ) : 0 < M d g := mul_pos two_pos (radius_pos hg _)

theorem gap_product (d g : ℝ) : lo d g * hi d g = d := by
  unfold lo hi
  linarith [P_sq d g,M_sq d g]

lemma gap_sum (d g : ℝ) : lo d g + hi d g = P d g := by unfold lo hi; ring

lemma gap_order (hd : 0 < d) (hg : 0 < g) : 0 < lo d g ∧ lo d g < hi d g := by
  have hp := P_pos hg d
  have hm := M_pos hg d
  have h : 0 < hi d g := by unfold hi; positivity
  exact ⟨pos_of_mul_pos_left (by rwa [gap_product]) h.le,by unfold lo hi; linarith⟩

theorem avoidance (hg : 0 < g) (d : ℝ) :
    2*g ≤ hi d g - lo d g ∧ (hi d g - lo d g = 2*g ↔ d = 1) := by
  have hh := repulsion hg (detune d)
  unfold upper lower detune at hh
  unfold hi lo M detune
  refine ⟨by linarith [hh.1],fun h => ?_,fun h => ?_⟩
  · have := hh.2.mp (by linarith)
    linarith
  have := hh.2.mpr (by linarith)
  linarith

end
end DFT.Lattice.Bridge.Polariton
