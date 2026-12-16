/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Peierls
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Fixing a gauge on a spanning tree

Integrate the link angles from a root. Adjacent tree paths
differ by just their final step. The surviving chord angles
are the original fundamental loop sums.

## Main results

* `tree_gauge` removes all tree angles.
* `chord` identifies the remaining directed angles.
-/

namespace QM.Finite.Flux

noncomputable section
open SimpleGraph

variable {V : Type*} {G T : SimpleGraph V} {A : Matrix V V ℝ} {χ : V → ℝ}
    {s t : V}

def Vanishes (T : SimpleGraph V) (A : Matrix V V ℝ) :=
  ∀ ⦃u v⦄, T.Adj u v → A v u = 0

lemma concat (A : Matrix V V ℝ) (p : T.Walk s t) {w : V} (h : T.Adj t w) :
    peierlsWalkAngle A (p.concat h) = peierlsWalkAngle A p + A w t := by
  simp [peierlsWalkAngle, List.concat_eq_append]

theorem tree_gauge (h : T.IsTree) (ha : ∀ ⦃u v⦄, T.Adj u v → A u v = -A v u) :
    ∃ χ : V → ℝ, Vanishes T (gaugeShift A χ) := by
  classical
  obtain ⟨r⟩ := h.connected.nonempty
  choose p hp hu using fun v => h.existsUnique_path r v
  refine ⟨fun v => -peierlsWalkAngle A (p v), ?_⟩
  intro u v huv
  rw [gaugeShift]
  by_cases hm : u ∈ (p v).support
  · rw [h.isAcyclic.path_concat (hp u) (hp v) huv hm, concat]
    ring
  have he := hu u _ ((hp v).concat hm huv.symm)
  rw [← he, concat, ha huv]
  ring

lemma zero_path (h : Vanishes T A) (ht : T ≤ G) (p : T.Walk s t) :
    peierlsWalkAngle A (p.map (Hom.ofLE ht)) = 0 := by
  induction p with
  | nil => rfl
  | @cons u v w e p ih =>
    change A v u + peierlsWalkAngle A (p.map (Hom.ofLE ht)) = 0
    rw [h e, ih, add_zero]

theorem chord (h : Vanishes T (gaugeShift A χ)) (ht : T ≤ G)
    (e : G.Adj s t) (p : T.Walk t s) :
    gaugeShift A χ t s = peierlsWalkAngle A (.cons e (p.map (Hom.ofLE ht))) := by
  have he := peierlsWalkAngle_gauge A χ (Walk.cons e (p.map (Hom.ofLE ht)))
  change gaugeShift A χ t s + peierlsWalkAngle (gaugeShift A χ) (p.map (Hom.ofLE ht)) =
    peierlsWalkAngle A _ + (χ s - χ s) at he
  rwa [zero_path h ht p, sub_self, add_zero, add_zero] at he

end

end QM.Finite.Flux
