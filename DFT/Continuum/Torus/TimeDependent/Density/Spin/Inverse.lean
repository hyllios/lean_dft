/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spin.GalerkinStrongLimit
import DFT.Continuum.Torus.TimeDependent.Density.Spin.InverseUpgrade

/-!
# Local density-to-potential inversion with a finite spin space

The jointly symmetric or antisymmetric initial state evolves in a single
real field on the torus. The solution allows entanglement of spin and space.

## Main results

* `spin_inverse_problem` constructs the reproducing potential and proves
  uniqueness among all admissible competitors on the local interval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set

/-- Theorem 2.6 with finite spin, as stated in Remark 2.9. The common potential
and the strong solution are unique on the same positive time interval. -/
theorem spin_inverse_problem {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ]
    (hD : D ≤ 3) {v : Fn D} (hv : VeeAssumption v)
    {f : (Fin N → σ) → Wf N D} {fermi : Bool} {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}
    (d : SpinInverseData f fermi ρ ρ' ρ'' T c) :
    ∃ τ ∈ Ioc 0 T, ∃ (V : ℝ → Fn D) (x : ℝ → (Fin N → σ) → Wf N D),
      AdmissiblePot V τ ∧ SpinSolution v V f τ x ∧ (∀ i, ContH12 (fun t => x t i) τ) ∧
      (∀ t ∈ Icc 0 τ, SpinExchange fermi (x t)) ∧
      (∀ t ∈ Icc 0 τ, spinSummedDensity (x t) = ρ t) ∧
      ∀ W y, AdmissiblePot W τ → SpinSolution v W f τ y →
        (∀ t ∈ Icc 0 τ, spinSummedDensity (y t) = ρ t) →
          EqOn y x (Icc 0 τ) ∧ EqOn W V (Icc 0 τ) := by
  obtain ⟨τ,hτ,B,hB,ψ,V,W,φ,x,g⟩ := spin_galerkin_family hD hv d.fieldData f
    d.exchange d.spatial d.mixed d.normalized
  obtain ⟨hs,_,hex,hZ,_,_,_,_⟩ := spin_galerkin_strong_limit hD hv d.fieldData hτ hB g
  obtain ⟨hpot,hsol,hreg,hρ,hu⟩ := spin_inverse_of_damped hD hv d hτ x
    (fun i => ⟨B,(g.compact i).mixed⟩) hZ hs
  exact ⟨τ,hτ,_,x,hpot,hsol,hreg,hex,hρ,hu⟩

end DFT.Continuum.Torus.TimeDependent.Density
