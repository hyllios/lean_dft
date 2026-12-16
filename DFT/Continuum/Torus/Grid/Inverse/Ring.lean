/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Inverse.Convergence

/-!
# Inverse convergence for interacting fermions on a refining ring

Apply the variational limit at fixed particle number and
spin multiplicity. Potentials act on the cell densities as
uniformly bounded functionals on the full density space.

## Main results

* `interacting` gives the cost limit and the nonempty set of cluster supports.
* `unique` identifies the potential limit under gauge-fixed uniqueness.
-/

namespace DFT.Continuum.Torus.Grid.Inverse

noncomputable section
open Filter Topology
open scoped ENNReal

open QM.ManyBody.Torus.Ring

variable {n : ℕ} (W : Potential (n + 1)) (spin : ℕ)
    {r : ℕ → CircleL1} {ρ : CircleL1} {v : ℕ → WeakDual ℝ CircleL1}
    {ε : ℕ → ℝ} {C : ℝ}

theorem approximation : Approximation (lattice W spin) (continuum W spin) :=
  ⟨(ring_limit W spin).1,(ring_limit W spin).2⟩

variable (hr : Tendsto r atTop (𝓝 ρ)) (hf : continuum W spin ρ ≠ ∞)
    (hb : ∀ b, ‖(v b).toStrongDual‖ ≤ C) (he : Tendsto ε atTop (𝓝 0))
    (hv : ∀ b, Fit (lattice W spin b) (r b) (v b) (ε b))
include hr hf hb he hv

theorem interacting :
    Tendsto (fun b => lattice W spin b (r b)) atTop (𝓝 (continuum W spin ρ)) ∧
    (∃ w, MapClusterPt w atTop v) ∧
    ∀ w, MapClusterPt w atTop v → Fit (continuum W spin) ρ w 0 := by
  have ha := approximation W spin
  obtain ⟨w,hw,_⟩ := exists_support ha hr hf hb he hv
  exact ⟨cost_limit ha hr hf hb he hv,⟨w,hw⟩,fun _ => cluster_support ha hr hf hb he hv⟩

theorem unique {η : CircleL1} {p : WeakDual ℝ CircleL1} (hg : ∀ b, v b η = 0)
    (hu : ∀ w : WeakDual ℝ CircleL1, Fit (continuum W spin) ρ w 0 → w η = 0 → w = p) :
    Tendsto v atTop (𝓝 p) ∧
    (IsCompact (closure (Set.range fun b => (v b).toStrongDual)) →
      Tendsto (fun b => (v b).toStrongDual) atTop (𝓝 p.toStrongDual)) :=
  ⟨weak_limit (approximation W spin) hr hf hb he hv hg hu,
    strong_limit (approximation W spin) hr hf hb he hv hg hu⟩

end

end DFT.Continuum.Torus.Grid.Inverse
