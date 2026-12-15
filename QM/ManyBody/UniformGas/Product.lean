/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Independent

/-! # Independent union of two canonical classical gases -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

variable {A B : Set X}

/-- Independently sampled configurations in disjoint regions. -/
def Law.join (L : Law A) (K : Law B) (hd : Disjoint A B) : Law (A ∪ B) :=
  (L.gas.join K.gas).law (L.region.union K.region) (by
    rw [Gas.density_join, Measure.restrict_union hd K.region]
    exact congrArg₂ (· + ·) L.uniform K.uniform)

theorem Law.energy_join (L : Law A) (K : Law B) (hd : Disjoint A B) :
    (L.join K hd).energy = L.energy + K.energy :=
  L.gas.energy_join K.gas

end QM.ManyBody.UniformGas
end
