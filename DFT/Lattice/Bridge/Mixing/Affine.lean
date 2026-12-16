/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# An affine recurrence with asymptotically constant coefficients

After any sufficiently late starting time the error obeys a
fixed contraction up to a uniformly small additive term.

## Main results

* `affine_limit` requires no summability of the coefficient errors.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology

variable {A B u : ℕ → ℝ} {c : ℝ}

theorem affine_limit (hc : 0 ≤ c) (hl : c < 1)
    (ha : Tendsto A atTop (𝓝 1)) (hb : Tendsto B atTop (𝓝 c))
    (hu : ∀ n, u (n + 1) = A n + B n * u n) :
    Tendsto u atTop (𝓝 (1 / (1 - c))) := by
  let s := 1 / (1 - c)
  obtain ⟨q,hq,hq'⟩ := exists_between hl
  have hp := hc.trans hq.le
  have he : 1 + c * s - s = 0 := by
    unfold s
    have hh := sub_pos.mpr hl
    field_simp
    ring
  have hw := ((ha.add (hb.mul_const s)).sub_const s).abs
  rw [he,abs_zero] at hw
  have hv := hb.abs
  rw [abs_of_nonneg hc] at hv
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd : 0 < (1 - q) * (ε / 2) := mul_pos (sub_pos.mpr hq') (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((hw.eventually (gt_mem_nhds hd)).and (hv.eventually (gt_mem_nhds hq)))
  have ht (n : ℕ) : |u (N + n) - s| ≤ q ^ n * |u N - s| + ε / 2 := by
    induction n with
    | zero => simp; linarith
    | succ n ih =>
      obtain ⟨h₁,h₂⟩ := hN (N + n) (by omega)
      change |A (N + n) + B (N + n) * s - s| < _ at h₁
      change |B (N + n)| < q at h₂
      rw [← Nat.add_assoc,hu,pow_succ]
      have heq : A (N + n) + B (N + n) * u (N + n) - s =
          (A (N + n) + B (N + n) * s - s) + B (N + n) * (u (N + n) - s) := by ring
      rw [heq]
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      linarith [mul_le_mul h₂.le ih (abs_nonneg _) hp]
  have hl' := (tendsto_pow_atTop_nhds_zero_of_lt_one hp hq').mul_const |u N - s|
  rw [zero_mul] at hl'
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hl'.eventually (gt_mem_nhds (half_pos hε)))
  filter_upwards [eventually_ge_atTop (N + M)] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  rw [Real.dist_eq]
  have hk := hM k (by omega)
  change q ^ k * |u N - s| < ε / 2 at hk
  exact (ht k).trans_lt (by linarith)

end

end DFT.Lattice.Bridge.Mixing
