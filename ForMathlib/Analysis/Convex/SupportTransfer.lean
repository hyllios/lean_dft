/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Function

/-!
# Transferring supporting planes by a one-sided differential

## Main results

* `ConvexOn.support_of_differentiable_sub` transfers an affine minorant touching one
  function to a convex function when their difference has a differential on the domain.
-/

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {x : E} {f g : E → ℝ} {D L : E →L[ℝ] ℝ}

/-- The differential of a difference gives the change in a supporting plane.
Differentiability is relative to the convex set and includes points on its boundary. -/
theorem ConvexOn.support_of_differentiable_sub (hg : ConvexOn ℝ s g) (hx : x ∈ s)
    (hd : HasFDerivWithinAt (fun z => f z - g z) D s x)
    (h : ∀ z ∈ s, f x + L (z - x) ≤ f z) {y : E} (hy : y ∈ s) :
    g x + L (y - x) - D (y - x) ≤ g y := by
  let r (t : ℝ) := x + t • (y - x)
  have he (t : ℝ) : r t = (1 - t) • x + t • y := by simp [r, sub_smul, smul_sub]; abel
  have hr : MapsTo r (Icc 0 1) s := fun t ht => he t ▸
    hg.1 hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have dr : HasDerivAt r (y - x) 0 := by
    simpa [r] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hd' : HasDerivWithinAt (fun t => f (r t) - g (r t)) (D (y - x)) (Icc 0 1) 0 :=
    hd.comp_hasDerivWithinAt_of_eq 0 dr.hasDerivWithinAt hr (by simp [r])
  let b := g y - g x - L (y - x)
  have hmin : IsMinOn (fun t : ℝ => (f (r t) - g (r t)) + t * b) (Icc 0 1) 0 := by
    intro t ht
    have hu := hg.2 hx hy (sub_nonneg.mpr ht.2) ht.1 (show 1 - t + t = 1 by ring)
    rw [← he] at hu
    have hl := h _ (hr ht)
    simp only [r, add_sub_cancel_left, map_smul, smul_eq_mul] at hl
    change f (r 0) - g (r 0) + 0 * b ≤ _
    simp only [r, zero_smul, add_zero, zero_mul] at *
    dsimp [b]
    simp only [smul_eq_mul] at hu
    linarith
  have dt := hd'.add (((hasDerivAt_id (0 : ℝ)).mul_const b).hasDerivWithinAt)
  have ht : (1 : ℝ) ∈ posTangentConeAt (Icc 0 1) (0 : ℝ) := by
    simpa using sub_mem_posTangentConeAt_of_segment_subset
      (show segment ℝ (0 : ℝ) 1 ⊆ Icc 0 1 by rw [segment_eq_Icc zero_le_one])
  have hz := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg dt.hasFDerivWithinAt ht
  simp [b] at hz
  simp only [map_sub]
  linarith
