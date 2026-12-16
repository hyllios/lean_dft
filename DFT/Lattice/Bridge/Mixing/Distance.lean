/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Cycle

/-!
# Distance to the selected amplitude

The signed reverse step need not be monotone. Adding the input
back gives a strictly increasing function, which controls
overshoot on either side of the selected radius.

## Main results

* `closer` gives a strict decrease except at zero and the target.
* `nonincrease` includes the exceptional points.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology

variable {q : ℝ → ℝ} {a r x y : ℝ}

lemma sum_strict (hq : Law q) (ha : 0 < a) :
    StrictMonoOn (fun y => reverse q a y + y) interval := by
  intro u hu v hv huv
  have he := mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le huv (hq.mono hu hv huv.le)) ha
  dsimp only at he ⊢
  rw [reverse_eq,reverse_eq]
  linarith

theorem closer (hq : Law q) (ha : 0 < a) (hr : Target q a r)
    (hy : y ∈ interval) (hp : y ≠ 0) (hn : y ≠ r) :
    |(|reverse q a y|) - r| < |y - r| := by
  have hs := sum_strict hq ha
  have ht := product_anti hq ha
  have hh := hy.1.lt_of_ne hp.symm
  have he := target_fixed hr
  rcases hn.lt_or_gt with h|h
  · have hb := hs hy hr.1 h
    change reverse q a y + y < reverse q a r + r at hb
    have hc : a * (1 + q r) = 2 := hr.2.2.resolve_left (ne_of_gt (hh.trans h))
    have hd : 2 < a * (1 + q y) := by rw [← hc]; exact ht hy hr.1 h
    have hf : y < reverse q a y := by unfold reverse; nlinarith
    rw [abs_of_pos (hh.trans hf),abs_of_neg (sub_neg.mpr h),abs_lt]
    constructor <;> linarith
  have hb := hs hr.1 hy h
  change reverse q a r + r < reverse q a y + y at hb
  have hd : a * (1 + q y) < 2 := (ht hr.1 hy h).trans_le hr.2.1
  have hf : reverse q a y < y := by unfold reverse; nlinarith
  have hg : |reverse q a y| < y := abs_lt.mpr ⟨by linarith [hr.1.1],hf⟩
  rw [abs_of_pos (sub_pos.mpr h),abs_lt]
  constructor <;> linarith [le_abs_self (reverse q a y)]

theorem nonincrease (hq : Law q) (ha : 0 < a) (hr : Target q a r) (hy : y ∈ interval) :
    |(|reverse q a y|) - r| ≤ |y - r| := by
  by_cases hp : y = 0
  · simp [hp,reverse]
  by_cases hn : y = r
  · rw [hn,target_fixed hr,abs_of_nonneg hr.1.1]
  exact (closer hq ha hr hy hp hn).le

end

end DFT.Lattice.Bridge.Mixing
