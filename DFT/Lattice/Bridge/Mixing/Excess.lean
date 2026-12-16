/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Cooling

/-!
# An energy test cannot detect this density cycle

Evaluate the same zero-temperature restricted energy at each
trial density throughout the cooling experiment.

## Main results

* `cool_energy` gives the exact limiting excess on both sides.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology Propagator

variable {t K x : ℝ} {b ε : ℕ → ℝ}

def excess (t K x : ℝ) := restricted t K x - restricted t K 0

lemma residual_excess (ht : 0 < t) (hk : 0 < K) (h : t < K) :
    excess t K (residual t K) = (K - t) * (K + 3 * t) / K := by
  simp only [excess,restricted,kinetic,residual,Real.sq_sqrt (sub_pos.mpr (subunit ht hk h)).le,
    sub_sub_cancel,Real.sqrt_sq (div_pos ht hk).le,zero_pow (by decide : 2 ≠ 0),
    sub_zero,Real.sqrt_one]
  field_simp
  ring

theorem cool_energy (ht : 0 < t) (hk : 0 < K) (hx : x ≠ 0) (hs : Schedule b ε) :
    Tendsto (fun n => excess t K (run t K x b ε n)) atTop
      (𝓝 (if t < K then (K - t) * (K + 3 * t) / K else 0)) := by
  have hc : Continuous (excess t K) := by
    unfold excess restricted kinetic
    fun_prop
  split_ifs with h
  · rw [← residual_excess ht hk h]
    refine ((hc.tendsto _).comp (cool_unstable ht hk hx hs h)).congr fun n => ?_
    simp [excess,restricted,kinetic]
  have he := (hc.tendsto _).comp (cool_stable ht hk hx hs (le_of_not_gt h)).1
  rw [show excess t K 0 = 0 by simp [excess]] at he
  exact he

end

end DFT.Lattice.Bridge.Mixing
