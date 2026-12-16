/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Polariton.Zeros

/-!
# Mixed electronic and oscillator spectra

## Main results

* `both_channels` gives the full Lehmann matrix as a rational function.
* `visible` rules out a vanishing numerator at either line for both probes.
-/

namespace DFT.Lattice.Bridge.Polariton

noncomputable section
open Matrix Real
open Crossing

abbrev Two := Matrix (Fin 2) (Fin 2) ℝ

def spectrum (d g s : ℝ) : Two :=
  let x := electronic d g
  let y := bosonic d g
  !![entry d g s x x,entry d g s x y; entry d g s y x,entry d g s y y]

variable {d g s : ℝ}

lemma off_diagonal (hg : 0 < g) (hl : s ≠ lo d g ^ 2) (hh : s ≠ hi d g ^ 2) :
    entry d g s (electronic d g) (bosonic d g) = 4*d*g/denom d g s := by
  obtain ⟨ha,hb⟩ := mixed_moment hg d
  rw [two_lines hg (odd_probes d g).1 _ hl hh,ha,hb]
  congr 1
  have hp := P_pos hg d
  field_simp
  ring

lemma zz (hd : 0 < d) (hg : 0 < g) (hl : s ≠ lo d g ^ 2) (hh : s ≠ hi d g ^ 2) :
    entry d g s (electronic d g) (electronic d g) =
      2*d*n d g*(s-c d g)/denom d g s := by
  obtain ⟨ha,hb⟩ := charge_moment hg d
  rw [two_lines hg (odd_probes d g).1 _ hl hh,ha,hb]
  congr 1
  have hp := P_pos hg d
  unfold n c
  field_simp
  linarith [P_sq d g]

lemma qq (hd : 0 < d) (hg : 0 < g) (hl : s ≠ lo d g ^ 2) (hh : s ≠ hi d g ^ 2) :
    entry d g s (bosonic d g) (bosonic d g) =
      2*n d g*(s-b₀ d g)/denom d g s := by
  obtain ⟨ha,hb⟩ := position_moment hg d
  rw [two_lines hg (odd_probes d g).2 _ hl hh,ha,hb]
  congr 1
  have hp := P_pos hg d
  unfold n b₀
  field_simp
  linarith [congrArg (d * ·) (P_sq d g)]

theorem both_channels (hd : 0 < d) (hg : 0 < g) (hl : s ≠ lo d g ^ 2)
    (hh : s ≠ hi d g ^ 2) :
    spectrum d g s =
      !![2*d*n d g*(s-c d g)/denom d g s,4*d*g/denom d g s;
        4*d*g/denom d g s,2*n d g*(s-b₀ d g)/denom d g s] := by
  have he (x y : Vector4) : entry d g s x y = entry d g s y x := by
    unfold entry
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm (amplitudes d g x i)]
  simp only [spectrum,zz hd hg hl hh,qq hd hg hl hh,he (bosonic d g) (electronic d g),
    off_diagonal hg hl hh]

theorem visible (hd : 0 < d) (hg : 0 < g) :
    ∀ x ∈ ({c d g,b₀ d g} : Set ℝ), lo d g^2 - x < 0 ∧ 0 < hi d g^2 - x := by
  intro x hx
  have hh : x ∈ Set.Ioo (lo d g ^ 2) (hi d g ^ 2) := by
    rcases hx with rfl|hx
    · exact (between hd hg).1
    rw [Set.mem_singleton_iff.mp hx]
    exact (between hd hg).2
  exact ⟨sub_neg.mpr hh.1,sub_pos.mpr hh.2⟩

end
end DFT.Lattice.Bridge.Polariton
