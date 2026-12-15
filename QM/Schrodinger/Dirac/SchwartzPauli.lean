/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.SpinOrbit
import QM.Schrodinger.Dirac.Electrostatic

/-! # Static Pauli Hamiltonian for smooth electrostatic fields of temperate growth -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real ComplexConjugate

namespace QM.Schrodinger.Dirac

namespace Electrostatic

open Foldy

/-- Kinetic momentum squared in the absence of a magnetic field. -/
def squared : Two Op := scalar (dot momentum momentum)

/-- Spin-independent Laplacian of the potential. -/
def darwin (V : X → ℝ) : Two Op :=
  scalar (mult (diff 0 (diff 0 V)) + mult (diff 1 (diff 1 V)) + mult (diff 2 (diff 2 V)))

/-- The order of multiplication matters. The momentum acts on the orbital first. -/
def spinOrbit (V : X → ℝ) : Two Op :=
  unit.spin (Foldy.cross (fun j ↦ mult (diff j V)) momentum)

/-- The positive energy block in physical units. The identity concerns the terms
through order 1/c² in the formal reduction, for smooth temperate electrostatic fields. -/
theorem pauli (c : ℝ) (hc : 0 < c) {V : X → ℝ} (hV : Function.HasTemperateGrowth V) :
    Foldy.Imag.positive c (unit.spin momentum) (scalar (mult V)) =
      c ^ 2 • (1 : Two Op) + (scalar (mult V) + (1 / 2 : ℝ) • squared) +
      (1 / (8 * c ^ 2)) • (-(squared ^ 2) + (darwin V + 2 * spinOrbit V)) := by
  refine unit.pauli c hc momentum (fun j ↦ mult (diff j V))
    (fun j ↦ mult (diff j (diff j V))) (mult V) commute (gradient hV)
    (fun j ↦ gradient (tempered hV j) j) ?_
  intro j k
  rw [gradient (tempered hV k), gradient (tempered hV j), mixed hV.1 j k]

end Electrostatic

end QM.Schrodinger.Dirac
end
