/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Compact convex hulls in finite-dimensional subspaces

## Main results

* `isCompact_convexHull_of_finiteDimensional` uses Carathéodory's bound to parametrize
  the hull by finitely many compact sets of weighted configurations.
-/

open Set

namespace ForMathlib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isCompact_convexHull_of_finiteDimensional [FiniteDimensional ℝ E]
    {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  let mix (m : ℕ) (p : (Fin m → ℝ) × (Fin m → E)) := ∑ i, p.1 i • p.2 i
  let weights (m : ℕ) := {w : Fin m → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hwc (m : ℕ) : IsCompact (weights m) := by
    have hc := isCompact_range
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin m)).continuous
    rw [Convexity.StdSimplex.range_toFun_comp_weights] at hc
    rw [Set.iInter_ofPred] at hc
    exact hc
  let A (m : ℕ) := mix m '' (weights m ×ˢ Set.pi univ (fun _ : Fin m => s))
  have hc (m : ℕ) : IsCompact (A m) :=
    ((hwc m).prod (isCompact_univ_pi fun _ => hs)).image
      (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd))
  have he : convexHull ℝ s = ⋃ m ≤ Module.finrank ℝ E + 1, A m := by
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · intro hx
      obtain ⟨ι, _, z, w, hz, hi, hw, hsum, hmix⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι, hi.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1), ⟨w ∘ e, z ∘ e⟩, ?_, ?_⟩
      · exact ⟨⟨fun i => (hw _).le, (e.sum_comp w).trans hsum⟩,
          fun i _ => hz (mem_range_self _)⟩
      · exact (e.sum_comp fun i => w i • z i).trans hmix
    · rintro ⟨m, _, ⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 (fun i => hz i trivial) rfl
  rw [he]
  exact (finite_le_nat _).isCompact_biUnion fun m _ => hc m

end ForMathlib
