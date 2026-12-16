/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Pulse
import DFT.Lattice.Bridge.Ensemble.Collision

/-!
# Time-resolved double occupancy

Use the ground-state energy as origin. The square of the imbalance
is the doublon projector on the two-electron singlet space. Its
expectation is the squared norm after applying the imbalance.

## Main results

* `Dimer.after_deriv` verifies free evolution after the kick.
* `Dimer.beat` gives the signal at the full double-excitation frequency.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Real Matrix HubbardDimer
open Complex (I)

variable {t U : ℝ}

private def phase (E τ : ℝ) := Complex.exp (-I * ↑(E * τ))

private lemma phase_deriv (E τ : ℝ) :
    HasDerivAt (phase E) (phase E τ * (-I * E)) τ := by
  apply ((((hasDerivAt_id' τ).const_mul E).ofReal_comp.const_mul (-I)).cexp).congr_deriv
  simp [phase]

private lemma phase_unit (E τ : ℝ) : Complex.normSq (phase E τ) = 1 := by
  simp [phase, Complex.normSq_eq_norm_sq, Complex.norm_exp]

private lemma interference (E τ : ℝ) :
    Complex.normSq (1 - phase E τ) = 2 - 2*cos (E*τ) := by
  rw [Complex.normSq_sub, phase_unit]
  simp [phase, Complex.exp_re]
  ring

def afterKick (t U τ : ℝ) : Ket :=
  let a := (ionicAmp t U : ℂ)
  let b := (covAmp t U : ℂ)
  ![b^2, -I*a*phase (single t U) τ, -(a*b)*phase (cH t U) τ]

theorem after_zero (ht : 0 < t) (U : ℝ) : afterKick t U 0 = pulse t U (π/2) := by
  have he : (ionicAmp t U : ℂ)^2 + (covAmp t U : ℂ)^2 = 1 := by
    exact_mod_cast amp_unit ht U
  ext i
  fin_cases i <;> simp [afterKick, phase, pulse]
  linear_combination he

theorem after_deriv (t U τ : ℝ) :
    HasDerivAt (afterKick t U)
      (-I • (diagonal ![(0 : ℂ), ↑(single t U), ↑(cH t U)] *ᵥ afterKick t U τ)) τ := by
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · apply (hasDerivAt_const τ ((covAmp t U : ℂ)^2)).congr_deriv
    simp [mulVec_diagonal]
  · apply ((phase_deriv (single t U) τ).const_mul (-I * ionicAmp t U)).congr_deriv
    simp [mulVec_diagonal, afterKick]
    ring
  · apply ((phase_deriv (cH t U) τ).const_mul (-(↑(ionicAmp t U) * (covAmp t U : ℂ)))).congr_deriv
    simp [mulVec_diagonal, afterKick]
    ring

private lemma detected (t U τ : ℝ) :
    probe t U *ᵥ afterKick t U τ =
      let a := (ionicAmp t U : ℂ)
      let b := (covAmp t U : ℂ)
      ![-I*a^2*phase (single t U) τ, a*b^2*(1-phase (cH t U) τ),
        -I*(a*b)*phase (single t U) τ] := by
  ext i
  fin_cases i <;> simp [probe_eq, afterKick] <;> ring

theorem beat (ht : 0 < t) (U τ : ℝ) :
    mass (probe t U *ᵥ afterKick t U τ) =
      ionicAmp t U ^ 2 + 2 * ionicAmp t U ^ 2 * covAmp t U ^ 4 *
        (1 - cos (cH t U * τ)) := by
  rw [detected, mass, Fin.sum_univ_three]
  simp [phase_unit, interference, Complex.normSq_ofReal]
  linear_combination ionicAmp t U ^ 2 * amp_unit ht U

theorem beat_pos (ht : 0 < t) (U : ℝ) :
    0 < 2 * ionicAmp t U ^ 2 * covAmp t U ^ 4 := by
  have ha : 0 < ionicAmp t U := div_pos (cH_sub_pos ht.ne') (length_pos ht U)
  have hb : 0 < covAmp t U := div_pos (by positivity) (length_pos ht U)
  positivity

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
