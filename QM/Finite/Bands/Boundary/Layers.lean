/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Boundary.Chain

/-!
# Distance from a cut in the dimerized ring

Measure depth in cells from the nearer endpoint. The seam
and the added local field both act at depth zero.

## Main results

* `local_change` verifies the short-walk hypotheses.
-/

namespace QM.Finite.Bands.Boundary

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace

namespace SSH

variable {N : ℕ} {r w h e : ℝ}

def depth (x : Site N) := min x.2.val (N-x.2.val)

lemma adjacent (x : Site N) :
    depth x ≤ depth (strong x)+1 ∧ depth (strong x) ≤ depth x+1 := by
  rcases x with ⟨_|_,i⟩
  · cases i using Fin.cases <;> simp [depth,strong,prev,b]
    omega
  · cases i using Fin.lastCases <;> simp [depth,strong,next,a]
    omega

theorem local_change (N : ℕ) (r h : ℝ) :
    Match depth 1 (chain N r 1 0) (chain N r 0 h) := by
  constructor
  · intro i j he
    have hu : j ≠ weak i := by
      rintro rfl
      have hh : depth (weak i) = depth i := rfl
      omega
    have hv : j ≠ strong i := by
      rintro rfl
      have := adjacent i
      omega
    have hi : j ≠ i := by rintro rfl; omega
    simp [chain,hu,hv,hi]
  · intro i j he
    have hf : (if j = i then (field 0 i : ℂ) else 0) =
        (if j = i then (field h i : ℂ) else 0) := by
      split
      · subst j
        have hi : i ≠ a 0 := by rintro rfl; simp [depth,a] at he
        simp [field,hi]
      · rfl
    have hs : (if j = strong i then (seam 1 i : ℂ) else 0) =
        (if j = strong i then (seam 0 i : ℂ) else 0) := by
      split
      · subst j
        have hi : ¬(i = a 0 ∨ i = b (Fin.last N)) := by
          rintro (rfl|rfl) <;> simp [depth,a,b,strong,next,prev] at he
        simp [seam,hi]
      · rfl
    rw [chain,chain,hf,hs]

end SSH

end

end QM.Finite.Bands.Boundary
