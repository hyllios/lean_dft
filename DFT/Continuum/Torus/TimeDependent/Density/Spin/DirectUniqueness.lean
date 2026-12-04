/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spin.Regularity
import DFT.Continuum.Torus.TimeDependent.Density.Spin.Uniqueness

/-!
# Uniqueness of the finite-spin reproducing field for direct competitors

Both direct evolutions start with the same mixed-regularity initial spinor.
The prescribed density controls the physical current divergence, so Lemma 3.12
puts both direct competitors in the class of Lemma 3.11.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set MeasureTheory
variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ]
variable {v : Fn D} {V W ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ} {fermi : Bool}
variable {f : (Fin N → σ) → Wf N D} {x y : ℝ → (Fin N → σ) → Wf N D}

/-- Two admissible scalar fields producing the same prescribed density from
the same entangled finite-spin initial state agree on the common interval.
The direct solutions require no a priori bound in the mixed space. -/
theorem SpinSolution.unique_reproducing (hD : D ≤ 3) (hv : VeeAssumption v)
    (hc : 0 < c) (hT : 0 < T) (hρ : InD ρ ρ' ρ'' T) (hr : ∀ t ∈ Icc 0 T, IsReal (ρ t))
    (hpos : ∀ t ∈ Icc 0 T, ∀ z, c ≤ (pointValue (ρ t) z).re) (hs : SpinExchange fermi f)
    (hf : ∀ i, MemH12 (f i)) (hx : SpinSolution v V f T x) (hy : SpinSolution v W f T y)
    (hV : AdmissiblePot V T) (hW : AdmissiblePot W T)
    (hrx : ∀ t ∈ Icc 0 T, spinSummedDensity (x t) = ρ t)
    (hry : ∀ t ∈ Icc 0 T, spinSummedDensity (y t) = ρ t) :
    EqOn x y (Icc 0 T) ∧ EqOn V W (Icc 0 T) := by
  apply hx.unique_reproducing_bounded hD hv hc hT hρ hr hpos hs hy hV hW _ _ hrx hry
  · intro i
    exact ((hx.regularity_of_reproducing hD hv hT hV.1.bdd (fun t ht => (hV.2 t ht).1) hs hf hρ hrx i).bdd).imp
      fun B hB => (boundedH12_iff_ae hT (hx i).1).1 hB
  · intro i
    exact ((hy.regularity_of_reproducing hD hv hT hW.1.bdd (fun t ht => (hW.2 t ht).1) hs hf hρ hry i).bdd).imp
      fun B hB => (boundedH12_iff_ae hT (hy i).1).1 hB

end DFT.Continuum.Torus.TimeDependent.Density
