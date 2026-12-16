/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Polariton.Response

/-!
# A memory pole from eliminating the oscillator

The joint inverse is affine in squared frequency. Taking only the
electronic response and then inverting leaves a simple pole. At
this cutoff there is also a change of the high-frequency coefficient.

## Main results

* `joint_inverse` recovers the two-channel inverse.
* `memory` gives the electronic pole with its exact coefficient.
* `no_static` rules out any constant scalar Dyson correction.
-/

namespace DFT.Lattice.Bridge.Polariton

noncomputable section
open Matrix Real
open Crossing

variable {d g s : ℝ}

lemma regular (hl : s ≠ lo d g ^ 2) (hh : s ≠ hi d g ^ 2) :
    denom d g s ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr hl) (sub_ne_zero.mpr hh)

lemma invert {d g n x y D : ℝ} (hd : 0 < d) (hn : 0 < n) (hD : D ≠ 0)
    (he : D = x * y - 4 * d * g ^ 2 / n ^ 2) :
    (!![2*d*n*y/D,4*d*g/D;4*d*g/D,2*n*x/D] : Two)⁻¹ =
      !![x/(2*d*n),-g/n^2;-g/n^2,y/(2*n)] := by
  apply Matrix.inv_eq_right_inv
  have ha : x*y*n^2 - 4*d*g^2 = D*n^2 := by rw [he]; field_simp
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mul_apply,Fin.sum_univ_succ,one_apply] <;>
    field_simp <;> linarith only [ha]

theorem joint_inverse (hd : 0 < d) (hg : 0 < g) (hl : s ≠ lo d g ^ 2)
    (hh : s ≠ hi d g ^ 2) :
    (spectrum d g s)⁻¹ =
      !![(s-b₀ d g)/(2*d*n d g),-g/n d g^2;-g/n d g^2,(s-c d g)/(2*n d g)] := by
  rw [both_channels hd hg hl hh]
  exact invert hd (n_pos hd hg) (regular hl hh) (factor hd hg s)

def kernel (d g s : ℝ) :=
  (s-d^2)/(2*d) - (entry d g s (electronic d g) (electronic d g))⁻¹

def residue (d g : ℝ) := 2*g^2 / (n d g)^3

theorem memory (hd : 0 < d) (hg : 0 < g) (hl : s ≠ lo d g ^ 2)
    (hh : s ≠ hi d g ^ 2) (hc : s ≠ c d g) :
    kernel d g s = (s-d^2)/(2*d) - (s-b₀ d g)/(2*d*n d g) + residue d g/(s-c d g) := by
  have hn := n_pos hd hg
  have hp := sub_ne_zero.mpr hc
  rw [kernel,zz hd hg hl hh,inv_div,factor hd hg,couplingSq,residue]
  field_simp
  ring

theorem positive_residue (hd : 0 < d) (hg : 0 < g) : 0 < residue d g := by
  have hn := n_pos hd hg
  unfold residue
  positivity

theorem no_static (hd : 0 < d) (hg : 0 < g) :
    ¬ ∃ k : ℝ, ∀ s : ℝ, s ≠ lo d g ^ 2 → s ≠ hi d g ^ 2 →
      ((s-d^2)/(2*d)-k)*entry d g s (electronic d g) (electronic d g) = 1 := by
  rintro ⟨k,h⟩
  obtain ⟨hl,hh⟩ := (between hd hg).1
  have he := h _ hl.ne' hh.ne
  rw [zz hd hg hl.ne' hh.ne,sub_self,mul_zero,zero_div,mul_zero] at he
  exact zero_ne_one he

end
end DFT.Lattice.Bridge.Polariton
