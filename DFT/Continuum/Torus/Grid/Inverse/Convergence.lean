/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Inverse.Cluster

/-!
# Gauge fixing and convergence of the whole inverse sequence

A common linear normalization is weak-star closed. Uniqueness
among normalized continuum supports therefore identifies the
limit. Compactness in norm gives the stronger conclusion.

## Main results

* `weak_limit` gives weak-star convergence in a fixed gauge.
* `strong_limit` gives convergence in dual norm under relative compactness.
-/

namespace DFT.Continuum.Torus.Grid.Inverse

noncomputable section
open Filter Topology
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {A : ℕ → X → ℝ≥0∞} {F : X → ℝ≥0∞}
variable {r : ℕ → X} {ρ : X} {v : ℕ → WeakDual ℝ X} {ε : ℕ → ℝ} {C : ℝ}

lemma gauge_closed {w : WeakDual ℝ X} {η : X}
    (hg : ∀ b, v b η = 0) (hw : MapClusterPt w atTop v) : w η = 0 := by
  by_contra hn
  have hh : ∃ᶠ b in atTop, v b η ≠ 0 :=
    hw.frequently ((WeakDual.eval_continuous η).continuousAt.eventually (eventually_ne_nhds hn))
  obtain ⟨b,hb⟩ := hh.exists
  exact hb (hg b)

variable (h : Approximation A F) (hr : Tendsto r atTop (𝓝 ρ)) (hf : F ρ ≠ ∞)
    (hb : ∀ b, ‖(v b).toStrongDual‖ ≤ C) (he : Tendsto ε atTop (𝓝 0))
    (hv : ∀ b, Fit (A b) (r b) (v b) (ε b))
include h hr hf hb he hv
variable {η : X} {p : WeakDual ℝ X} (hg : ∀ b, v b η = 0)
    (hu : ∀ w : WeakDual ℝ X, Fit F ρ w 0 → w η = 0 → w = p)
include hg hu

theorem weak_limit : Tendsto v atTop (𝓝 p) := by
  have hc := WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) C
  refine hc.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun b => ?_) ?_
  · change (v b).toStrongDual ∈ Metric.closedBall (0 : StrongDual ℝ X) C
    simpa [Metric.mem_closedBall] using hb b
  · intro w _ hw
    exact hu w (cluster_support h hr hf hb he hv hw) (gauge_closed hg hw)

theorem strong_limit
    (hk : IsCompact (closure (Set.range fun b => (v b).toStrongDual))) :
    Tendsto (fun b => (v b).toStrongDual) atTop (𝓝 p.toStrongDual) := by
  refine hk.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun b => subset_closure (Set.mem_range_self b)) ?_
  intro w _ hw
  have hw' : MapClusterPt w.toWeakDual atTop v :=
    hw.tendsto_comp (f := fun x : StrongDual ℝ X => x.toWeakDual)
      (NormedSpace.Dual.toWeakDual_continuous.tendsto w)
  exact congrArg WeakDual.toStrongDual
    (hu _ (cluster_support h hr hf hb he hv hw') (gauge_closed hg hw'))

end

end DFT.Continuum.Torus.Grid.Inverse
