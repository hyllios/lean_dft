/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Recovery.Form

/-! # Exact two-electron strong-coupling and dilute limits

## Main results

* `recover` gives a finite-kinetic-energy fermionic trial for any admissible plan.
* `limits` identifies both limits with the classical optimal transport cost.
-/

open MeasureTheory QM.ManyBody.CoordinateScaling
open Set Filter Finset
open scoped Topology

namespace DFT.Continuum.General.Scaling.Recovery
noncomputable section

variable {d : ℕ} {ρ φ : Site d → ℝ}

/-- Interaction recovery with the density fixed exactly. -/
theorem recover (p : Plan ρ) (hl : LocallyLipschitz φ) (hk : HasCompactSupport φ)
    (hρ : ∀ x, ρ x = 2 * φ x ^ 2) {ε : ℝ} (he : 0 < ε) :
    ∃ u : Two ρ, u.val.interaction (PairKernel.coulomb d) < p.energy + ε := by
  obtain ⟨L, hL⟩ := approximate p hl.continuous hk hρ he
  let _ := prob p (marginal_apply hl.continuous hk hρ)
  obtain ⟨u, hu⟩ := L.trial hl hk hρ
  exact ⟨u, hu.trans_lt hL⟩

theorem limits [Nonempty (Plan ρ)] (hl : LocallyLipschitz φ) (hk : HasCompactSupport φ)
    (hρ : ∀ x, ρ x = 2 * φ x ^ 2) :
    interactionInf ρ = transport ρ ∧
    Tendsto (fun l ↦ functional 1 (PairKernel.coulomb d) ρ l / l)
      atTop (𝓝 (transport ρ)) ∧
    Tendsto (fun γ ↦ functional 1 (PairKernel.coulomb d) (scaleDensity γ ρ) 1 / γ)
      (𝓝[>] 0) (𝓝 (transport ρ)) := by
  have ht (ε : ℝ) (he : 0 < ε) :
      ∃ u : Two ρ, u.val.interaction (PairKernel.coulomb d) < transport ρ + ε := by
    obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt
      (show transport ρ < transport ρ + ε / 2 by linarith)
    obtain ⟨u, hu⟩ := recover p hl hk hρ (half_pos he)
    exact ⟨u, by linarith⟩
  obtain ⟨u, _⟩ := ht 1 one_pos
  let _ : Nonempty (Two ρ) := ⟨u⟩
  have he := recovery_iff.mpr ht
  exact ⟨he, he ▸ coupling_limit (ρ := ρ), he ▸ dilute_limit (ρ := ρ)⟩


end
end DFT.Continuum.General.Scaling.Recovery
