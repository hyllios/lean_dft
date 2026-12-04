/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Krho.Unique
import QM.ManyBody.Torus.Position.Current

/-!
# The full interaction expression for the bilinear force

## Main results

* `qFullInteraction` and `qFullStress` give the Fourier coefficients of the
  differentiated marginals on lines 721–726 of the paper.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

variable {D N : ℕ} [NeZero N]

/-- The Laplacian and divergence terms in the force, with the full two-body
interaction operator acting on the states. -/
noncomputable def qFullInteraction (V : Fn D) (a b : Wf N D) : Fn D := fun m =>
  -2 * (kSq m : ℂ) * rhoBil a (veeAct V b) m -
    2 * Complex.I * ∑ i, (kComp m i : ℂ) *
      (rhoBil (derivCoeff a i) (veeAct V b) m + rhoBil (veeAct V a) (derivCoeff b i) m)

/-- The full-interaction reformulation of the source, including the kinetic stress. -/
noncomputable def qFullStress (V : Fn D) (a b : Wf N D) : Fn D := fun m =>
  -4 * (∑ i, ∑ j, (kComp m i : ℂ) * kComp m j * rhoBil (derivCoeff a i) (derivCoeff b j) m) +
    qFullInteraction V a b m

end DFT.Continuum.Torus.TimeDependent.Density
