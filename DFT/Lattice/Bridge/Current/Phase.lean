/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Current.Bonds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Changing a Peierls angle at fixed orbital

## Main results

* `phase_change` computes the energy change for any angle on one bond.
* `bond_derivative` identifies the slope at zero with minus the measured current.
-/

namespace DFT.Lattice.Bridge.Current

noncomputable section

variable {V : Type*} (H : Matrix V V ℂ) (u : V → ℂ) (i j : V)

/-- Both directions of the bond, with an additional phase from i to j. -/
def bondEnergy (α : ℝ) : ℝ :=
  2 * (weighted H u j i * Complex.exp (↑α * Complex.I)).re

theorem phase_change (α : ℝ) :
    bondEnergy H u i j α - bondEnergy H u i j 0 =
      bondEnergy H u i j 0 * (Real.cos α - 1) - current H u j i * Real.sin α := by
  simp [bondEnergy, current, Complex.exp_mul_I, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, Complex.mul_re, Complex.mul_im]
  ring

theorem bond_derivative :
    HasDerivAt (bondEnergy H u i j) (-current H u j i) 0 := by
  have he : bondEnergy H u i j = fun α =>
      bondEnergy H u i j 0 * Real.cos α - current H u j i * Real.sin α := by
    funext α
    linarith [phase_change H u i j α]
  rw [he]
  simpa [Pi.sub_def] using! (((Real.hasDerivAt_cos 0).const_mul (bondEnergy H u i j 0)).sub
    ((Real.hasDerivAt_sin 0).const_mul (current H u j i)))

end

end DFT.Lattice.Bridge.Current
