/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.Current
import QM.ManyBody.Torus.Ring.GaugeCurrent

/-!
# The physical current under a spatial gauge transformation

Differentiating the many-body phase gives a one-particle contribution to the
paramagnetic current. It is canceled by the change of the vector potential.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex ForMathlib UnitAddTorus MeasureTheory Filter Set
open scoped ComplexConjugate

variable {N : ℕ}

/-- Applying the same gradient to the vector potential leaves the prescribed
physical current unchanged. -/
theorem HasCurrent.gauge [NeZero N] {ψ : State N} {A B J : Field}
    (hj : HasCurrent ψ A J) (χ β : C(UnitAddTorus (Fin 1), ℝ))
    (h : ∀ s, HasDerivAt (fun z => χ (coordinate z)) (β (coordinate s)) s)
    (hB : ∀ᵐ x ∂torusMeasure (Fin 1), B x = A x + (β x : ℂ)) :
    HasCurrent (gaugeState χ ψ) B J := by
  obtain ⟨g,hg,cur⟩ := hj
  obtain ⟨v,hv,hvcur⟩ := gaugeState_paramagnetic χ β h hg
  refine ⟨v,hv,?_⟩
  filter_upwards [cur,hvcur,gaugeState_density χ ψ,hB] with x hx hy hn hb
  rw [hx,hy,hn,hb]
  push_cast
  ring

end DFT.Continuum.Torus.TimeDependent.Current.Ring
