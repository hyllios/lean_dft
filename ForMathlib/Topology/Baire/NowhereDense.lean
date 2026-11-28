/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# A criterion for closed sets to be nowhere dense

A closed set in a pseudometric space is nowhere dense as soon as each of its points is a limit of
points outside it.

## Main results

* `IsClosed.isNowhereDense_of_forall_exists_notMem`.
-/

open Set

/-- A closed set every point of which is approximated by points outside it is nowhere dense. -/
theorem IsClosed.isNowhereDense_of_forall_exists_notMem {X : Type*} [PseudoMetricSpace X]
    {s : Set X} (hs : IsClosed s) (h : ∀ x ∈ s, ∀ ε > 0, ∃ y, dist y x < ε ∧ y ∉ s) :
    IsNowhereDense s := by
  rw [IsNowhereDense, hs.closure_eq]
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  obtain ⟨y, hyx, hy⟩ := h x (interior_subset hx) ε hε
  exact hy (interior_subset (hball (by rwa [Metric.mem_ball])))
