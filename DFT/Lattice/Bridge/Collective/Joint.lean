/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Suppression

/-!
# Removing the source during volume growth and cooling

The entropy per site of this sector tends to zero. A secant of
fixed length then controls the response down to zero field.

## Main results

* `joint_limit` allows arbitrary levels and arbitrarily fast cooling.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix QM.ManyBody Finset HardCore

variable {L : ℕ}

open Filter Real Topology

lemma sector_entropy :
    Tendsto (fun L : ℕ => log (L+1 : ℝ)/L) atTop (𝓝 0) := by
  have he : Tendsto (fun L : ℕ => (L : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using
    (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp he

theorem joint_limit (m : ∀ L, Level L) {β h : ℕ → ℝ} {b : ℝ}
    (hb : 0 < b) (hβ : ∀ᶠ L in atTop, b ≤ β L)
    (hp : ∀ᶠ L in atTop, 0 ≤ h L) (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun L => magnet (m L) (β L) (h L)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    filter_upwards [eventually_gt_atTop 0,hβ,hp] with L hl ht hf
    exact ha.trans_le (positive_field (m L) hl (hb.trans_le ht) hf)
  intro ε hε
  have hs := sector_entropy.div_const b
  rw [zero_div] at hs
  have he := ((hh.add_const ε).pow 2).add hs
  rw [zero_add,add_zero] at he
  filter_upwards [eventually_gt_atTop 0,hβ,
    he.eventually (gt_mem_nhds (show ε^2 < 2*ε*ε by nlinarith))] with L hl ht hu
  have hi := increment (m L) hl (hb.trans_le ht) (h L) ε
  have hd : log (L+1 : ℝ)/L/β L ≤ log (L+1 : ℝ)/L/b :=
    div_le_div_of_nonneg_left
      (div_nonneg (log_nonneg (by simp)) (by positivity)) hb ht
  exact lt_of_mul_lt_mul_left (hi.trans_lt ((add_le_add_right hd _).trans_lt hu))
    (by positivity)

end

end DFT.Lattice.Bridge.Collective
