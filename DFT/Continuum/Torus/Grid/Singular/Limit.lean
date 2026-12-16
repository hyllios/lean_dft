/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Singular.Lower
import DFT.Continuum.Torus.Grid.Singular.Schedule
import DFT.Continuum.Torus.Grid.Inverse.Ring

/-!
# Removing the cutoff and refining the mesh together

For each density the supremum of the truncated constrained
searches is attained in the limit by the same mesh approximation.
This also proves that the supremum commutes with the search.

## Main results

* `interchange` identifies the continuum functional.
* `ring_limit` gives Γ-convergence with a common upper bound on the cutoff rate.
-/

namespace DFT.Continuum.Torus.Grid.Singular

noncomputable section
open Filter Topology MeasureTheory ForMathlib UnitAddTorus
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open scoped ENNReal

variable {n : ℕ} {W : ℕ → Potential (n + 1)} (hw : Increasing W) (spin : ℕ)

def mesh (W : ℕ → Potential (n + 1)) (spin : ℕ) (k : ℕ → ℕ) (b : ℕ) :=
  lattice (W (k b)) spin b

def truncated (W : ℕ → Potential (n + 1)) (spin : ℕ) (ρ : CircleL1) :=
  ⨆ j, continuum (W j) spin ρ

lemma common (W : ℕ → Potential (n + 1)) :
    ∃ J : ℕ → ℕ, Tendsto J atTop atTop ∧ Near (mesh W spin J) (truncated W spin) := by
  let : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  exact schedule (fun j => lattice (W j) spin) (fun j => continuum (W j) spin)
    (fun j => Inverse.approximation (W j) spin)

lemma truncated_le (ρ : CircleL1) : truncated W spin ρ ≤ search W spin ρ :=
  iSup_le (truncation_le W spin ρ)

include hw

theorem interchange : search W spin = truncated W spin := by
  obtain ⟨J, hJ, hu⟩ := common spin W
  funext ρ
  refine le_antisymm ?_ (truncated_le (W := W) spin ρ)
  obtain ⟨r, hr, hc⟩ := recovery_of_near (F := truncated W spin) (A := mesh W spin J)
    ρ (fun hr => (truncated_le (W := W) spin ρ).trans (lower_bound hw hJ hr)) (hu ρ)
  exact (lower_bound hw hJ hr).trans hc.liminf_eq.le

theorem ring_limit :
    ∃ J : ℕ → ℕ, Tendsto J atTop atTop ∧ ∀ k : ℕ → ℕ,
      Tendsto k atTop atTop → k ≤ᶠ[atTop] J →
      Inverse.Approximation (mesh W spin k) (search W spin) := by
  obtain ⟨J, hJ, hu⟩ := common spin W
  rw [← interchange hw spin] at hu
  refine ⟨J, hJ, fun k hk hs =>
    ⟨fun _ _ => lower_bound hw hk, fun ρ => recovery_of_near ρ (lower_bound hw hk) ?_⟩⟩
  intro hf ε he
  filter_upwards [hu ρ hf he, hs] with b hb hle
  obtain ⟨d,hd,hc⟩ := hb
  exact ⟨d, hd, (mesh_mono hw spin b d hle).trans_lt hc⟩

end

end DFT.Continuum.Torus.Grid.Singular
