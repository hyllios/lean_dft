/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The real Dirichlet form domain on the unit interval

## Main definitions

* `Sobolev.MemH10` characterizes the absolutely continuous representatives of `H¹₀(0,1)`
  by their zero boundary values and square-integrable derivative.
-/

namespace Sobolev

open MeasureTheory Set

/-- Membership of the chosen representative in `H¹₀(0,1)`. -/
def MemH10 (y : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval y 0 1 ∧ y 0 = 0 ∧ y 1 = 0 ∧
    IntegrableOn (fun t => deriv y t ^ 2) (Ioo (0 : ℝ) 1)

end Sobolev
