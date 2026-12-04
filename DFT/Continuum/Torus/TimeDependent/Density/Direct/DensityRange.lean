/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.OneParticle.InitialDensity
import DFT.Continuum.Torus.TimeDependent.Density.Direct.ExistenceUniqueness
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Basic.Defs

/-!
# The range of direct densities

## Main results

* `exists_free_density_outside_D` constructs the failure of the density condition from
  the initial marginal of an actual free evolution. Statement pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set
open Filter

/-- Remarks 2.8 and 2.10. Even the zero external field on the unit time interval admits
a normalized one-particle initial state in the stated domain whose direct density
admits no choice of derivatives placing it in the prescribed density space. -/
theorem exists_free_density_outside_D :
    ∃ (f : Wf 1 1) (Ψ : ℝ → Wf 1 1), normL2SqN f = 1 ∧ MemHsN 2 f ∧ MemH12 f ∧
      AdmissiblePot (fun _ => (0 : Fn 1)) 1 ∧ IsSolution 0 (fun _ => 0) f 1 Ψ ∧
      ∀ (ρ' ρ'' : ℝ → Fn 1), ¬InD (fun t => density (Ψ t)) ρ' ρ'' 1 := by
  obtain ⟨f, hn, h2, h12, hd⟩ := exists_initial_density_not_H4
  have hv : VeeAssumption (0 : Fn 1) := by
    refine ⟨fun _ => rfl, fun _ => by simp, 0, fun _ _ => ?_⟩
    simp
  have hV : ContHs 2 (fun _ => (0 : Fn 1)) 1 := by
    constructor
    · intro t ht
      simp [MemHs]
    · intro t ht
      simp [normHsSq]
      exact tendsto_const_nhds
  obtain ⟨Ψ, hΨ, _⟩ := paper_remark_2_4 (by decide) hv zero_le_one hV f h2
  refine ⟨f, Ψ, hn, h2, h12, ⟨hV, fun t ht => ⟨fun m => by simp, rfl⟩⟩, hΨ, ?_⟩
  intro ρ' ρ'' hD
  have h := hD.1.1 0 (left_mem_Icc.mpr zero_le_one)
  exact hd (hΨ.2.1 ▸ h)

end DFT.Continuum.Torus.TimeDependent.Density
