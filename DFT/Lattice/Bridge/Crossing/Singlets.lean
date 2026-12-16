/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Crossing.Splitting

/-!
# The trimer with a detuning and pair scattering

Conjugation by a real orthogonal change of coordinates diagonalizes
the full six-dimensional singlet Hamiltonian. No other excitations
are discarded in forming the density response.

## Main results

* `diagonalizes` gives the six singlet energies in the rotated basis.
* `ground_min` shows that the original ground configuration stays lowest.
* `line_weights` identifies the two perturbed lines of the even probe.
-/

namespace DFT.Lattice.Bridge.Crossing

noncomputable section
open Real Matrix Ensemble.Dimer

def interaction (g x : ℝ) (v : Ket) : Ket :=
  ![0,0,g*v 3,g*v 2 + 2*x*v 3,0,0]

def ham (g x : ℝ) (v : Ket) := additive * v + interaction g x v

def reflect (v : Ket) : Ket := ![v 0,-v 1,v 2,v 3,-v 4,v 5]

theorem reflection_action (v : Ket) :
    diagonal ![1,-1,1] * coeff v * diagonal ![1,-1,1] = coeff (reflect v) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [coeff, reflect]

theorem symmetry (g x : ℝ) (v w : Ket) :
    reflect (ham g x v) = ham g x (reflect v) ∧ v ⬝ᵥ ham g x w = ham g x v ⬝ᵥ w := by
  constructor
  · ext i
    fin_cases i <;> simp [reflect, ham, interaction, additive]
  · simp [ham, interaction, additive, dotProduct, Fin.sum_univ_succ]
    ring

def energies (g x : ℝ) : Ket := ![0,1,lower g x,upper g x,3,4]

def turn (g x : ℝ) (v : Ket) : Ket :=
  ![v 0,v 1,a g x*v 2+b g x*v 3,-b g x*v 2+a g x*v 3,v 4,v 5]

def resolve (g x : ℝ) (v : Ket) : Ket :=
  ![v 0,v 1,a g x*v 2-b g x*v 3,b g x*v 2+a g x*v 3,v 4,v 5]

variable {g x : ℝ}

theorem complete_basis (hg : 0 < g) (x : ℝ) (v w : Ket) :
    turn g x (resolve g x v) = v ∧ turn g x v ⬝ᵥ turn g x w = v ⬝ᵥ w := by
  have he := (mixing hg x).2.2.1
  constructor
  · ext i
    fin_cases i <;> simp [turn, resolve]
    · linear_combination v 2 * he
    · linear_combination v 3 * he
  · simp [dotProduct, turn, Fin.sum_univ_succ]
    linear_combination (v 2 * w 2 + v 3 * w 3) * he

theorem diagonalizes (hg : 0 < g) (x : ℝ) (v : Ket) :
    ham g x (turn g x v) = turn g x (energies g x * v) := by
  obtain ⟨hl,hu⟩ := rotate_eq hg x
  ext i
  fin_cases i <;> simp [ham, interaction, additive, turn, energies, lower, upper]
  · linear_combination -v 2 * hl + v 3 * hu
  · linear_combination v 2 * hu + v 3 * hl

theorem ground_min (hg : 0 < g) (hx : radius g x < 2 + x) :
    ham g x ground = 0 ∧ ∀ v, 0 ≤ v ⬝ᵥ ham g x v := by
  constructor
  · ext i
    fin_cases i <;> simp [ham, ground, interaction, additive]
  intro v
  obtain ⟨w,rfl⟩ : ∃ w, turn g x w = v := ⟨_,(complete_basis hg x v v).1⟩
  rw [diagonalizes hg, (complete_basis hg x w _).2]
  apply Finset.sum_nonneg
  intro i _
  have he : 0 ≤ energies g x i := by
    fin_cases i <;> norm_num [energies, lower, upper] <;> linarith [radius_pos hg x]
  rw [Pi.mul_apply, mul_left_comm]
  exact mul_nonneg he (mul_self_nonneg _)

theorem line_weights (hg : 0 < g) (x : ℝ) :
    resolve g x oddSource = oddSource ∧
    resolve g x evenSource = ![0,0,2*halfRoot*a g x,2*halfRoot*b g x,0,0] ∧
    (2*halfRoot*a g x)^2 = loWeight g x ∧
    (2*halfRoot*b g x)^2 = hiWeight g x := by
  obtain ⟨ha,hb,_⟩ := mixing hg x
  refine ⟨?_,?_,?_,?_⟩
  · ext i
    fin_cases i <;> simp [resolve, oddSource]
  · ext i
    fin_cases i <;> simp [resolve, evenSource, mul_comm]
  · rw [mul_pow, mul_pow, halfRoot_sq, ha]
    ring
  · rw [mul_pow, mul_pow, halfRoot_sq, hb]
    ring

end

end DFT.Lattice.Bridge.Crossing
