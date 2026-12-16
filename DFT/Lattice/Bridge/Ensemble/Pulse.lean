/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Intensity

/-!
# An ideal density kick at zero bias

The kick is parametrized by its area. Its generator is the odd
imbalance operator in the energy basis. The even two-step amplitude
is nonzero, although the linear transition vanishes.

## Main results

* `Dimer.two_step` factors the amplitude through the intermediate singlet.
* `Dimer.pulse_deriv` verifies the kick equation as a function of pulse area.
* `Dimer.upper_population` measures the population transferred to the dark state.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Real Matrix ComplexConjugate HubbardDimer
open Complex (I)

variable {t U : ℝ}

theorem two_step (ht : 0 < t) (U : ℝ) :
    (probe t U ^ 2) 2 0 = line t U 2 1 * line t U 1 0 ∧
    line t U 2 1 * line t U 1 0 = ((2*t / cH t U : ℝ) : ℂ) := by
  constructor
  · simp [sq, Matrix.mul_apply, Fin.sum_univ_three, probe_eq, probe_table]
  · rw [← amp_prod ht, probe_table, probe_table]
    simp [mul_comm]

def pulse (t U θ : ℝ) : Ket :=
  let a := ionicAmp t U
  let b := covAmp t U
  ![((1 + a^2 * (cos θ - 1) : ℝ) : ℂ), -I * ↑(a * sin θ),
    ((a*b*(cos θ - 1) : ℝ) : ℂ)]

theorem pulse_zero (t U : ℝ) : pulse t U 0 = Pi.single 0 1 := by
  ext i
  fin_cases i <;> simp [pulse]

theorem pulse_deriv (ht : 0 < t) (U θ : ℝ) :
    HasDerivAt (pulse t U) (-I • (probe t U *ᵥ pulse t U θ)) θ := by
  let a := ionicAmp t U
  let b := covAmp t U
  have hc := (hasDerivAt_cos θ).sub_const 1
  have he : (a : ℂ)^2 + (b : ℂ)^2 = 1 := by exact_mod_cast amp_unit ht U
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · apply (((hc.const_mul (a^2)).const_add 1).ofReal_comp).congr_deriv
    simp [pulse, probe_eq, a]
    linear_combination -(ionicAmp t U : ℂ)^2 * Complex.sin θ * Complex.I_sq
  · apply (((hasDerivAt_sin θ).const_mul a).ofReal_comp.const_mul (-I)).congr_deriv
    simp [pulse, probe_eq, a]
    unfold a b at he
    linear_combination -(ionicAmp t U : ℂ) * (Complex.cos θ - 1) * he
  · apply (hc.const_mul (a*b)).ofReal_comp.congr_deriv
    simp [pulse, probe_eq, a, b]
    linear_combination -(ionicAmp t U : ℂ) * covAmp t U * Complex.sin θ * Complex.I_sq

theorem upper_population (t U θ : ℝ) :
    Complex.normSq (pulse t U θ 2) =
      ionicAmp t U ^ 2 * covAmp t U ^ 2 * (1 - cos θ)^2 := by
  change Complex.normSq ((ionicAmp t U * covAmp t U * (cos θ - 1) : ℝ) : ℂ) = _
  rw [Complex.normSq_ofReal]
  ring

theorem mass_pulse (ht : 0 < t) (U θ : ℝ) : mass (pulse t U θ) = 1 := by
  let a := ionicAmp t U
  let b := covAmp t U
  rw [mass, Fin.sum_univ_three]
  change Complex.normSq ((1+a^2*(cos θ - 1) : ℝ) : ℂ) +
    Complex.normSq (-I * ↑(a*sin θ)) + Complex.normSq ((a*b*(cos θ - 1) : ℝ) : ℂ) = _
  rw [map_mul, Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.normSq_ofReal]
  have hi : Complex.normSq (-I) = 1 := by simp
  rw [hi]
  have h : a^2 + b^2 = 1 := amp_unit ht U
  linear_combination a^2 * (cos θ - 1)^2 * h + a^2 * sin_sq_add_cos_sq θ

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
