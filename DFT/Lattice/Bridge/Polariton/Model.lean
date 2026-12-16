/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Polariton.Gaps

/-!
# The first oscillator cutoff without a rotating-wave approximation

Order the states as bonding vacuum, antibonding with one quantum,
antibonding vacuum and bonding with one quantum. In this basis both
parity blocks retain their off-diagonal coupling.

## Main results

* `coupling` identifies the same linear interaction for both models.
* `counterterm` shows that the photon self-energy shifts all levels together.
* `diagonalize` gives the four eigenvectors in the original coordinates.
-/

namespace DFT.Lattice.Bridge.Polariton

noncomputable section
open Matrix Real
open Crossing

abbrev Four := Matrix (Fin 4) (Fin 4) ℝ
abbrev Vector4 := Fin 4 → ℝ

def charge : Four := !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0]
def position : Four := !![0,0,0,1; 0,0,1,0; 0,1,0,0; 1,0,0,0]
def uncoupled (d : ℝ) : Four := diagonal ![0,d+1,d,1]
def vibration (d g : ℝ) : Four := uncoupled d + g • (charge * position)
def photon (d g : ℝ) : Four := vibration d g + g^2 • (charge * charge)

theorem coupling (d g : ℝ) :
    vibration d g = !![0,g,0,0; g,d+1,0,0; 0,0,d,g; 0,0,g,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [vibration,uncoupled,diagonal_apply,charge,position,mul_apply,Fin.sum_univ_succ]

theorem counterterm (d g : ℝ) : photon d g = vibration d g + g^2 • (1 : Four) := by
  have he : charge * charge = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [charge,mul_apply,Fin.sum_univ_succ,one_apply]
  rw [photon,he]

def basis (d g : ℝ) : Four :=
  !![a g (center d),b g (center d),0,0;
    -b g (center d),a g (center d),0,0;
    0,0,a g (detune d),b g (detune d);
    0,0,-b g (detune d),a g (detune d)]

def gaps (d g : ℝ) : Vector4 := ![0,P d g,lo d g,hi d g]

def levels (d g : ℝ) (i : Fin 4) := bottom d g + gaps d g i

variable {g : ℝ}

theorem orthogonal (hg : 0 < g) (d : ℝ) :
    (basis d g)ᵀ * basis d g = 1 ∧ basis d g * (basis d g)ᵀ = 1 := by
  have he := (mixing hg (center d)).2.2.1
  have ho := (mixing hg (detune d)).2.2.1
  constructor <;> ext i j <;>
    simp only [Matrix.mul_apply,transpose_apply] <;> fin_cases i <;> fin_cases j <;>
    norm_num [basis,Fin.sum_univ_succ,one_apply] <;> linarith

theorem diagonalize (hg : 0 < g) (d : ℝ) :
    vibration d g * basis d g = basis d g * diagonal (levels d g) := by
  obtain ⟨hl,hr⟩ := rotate_eq hg (center d)
  obtain ⟨ha,hb⟩ := rotate_eq hg (detune d)
  rw [coupling]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mul_diagonal,mul_apply,Fin.sum_univ_succ,levels,bottom,gaps,lo,hi,P,M,basis,
      diagonal_apply] <;>
    unfold center detune at * <;> linarith

end
end DFT.Lattice.Bridge.Polariton
