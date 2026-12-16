/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Schedule

/-!
# The entire stable side, including critical coupling

At every temperature the thermal population is at most one.
Smoothing the Hartree term can only reduce the feedback. Hence
the critical cold recurrence bounds all these trajectories.

## Main results

* `linear_growth` gives a uniform bound through inverse squares.
* `cool_stable` gives simultaneous density and potential convergence.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology Propagator

variable {t K x : ℝ} {b ε : ℕ → ℝ}

lemma weight_ge (ht : 0 < t) (K x : ℝ) (hs : Schedule b ε) (n : ℕ) :
    1 ≤ weight t K x b ε n := by
  obtain ⟨hl,hr⟩ := (thermal (hs.positive n)).range _ (energy_pos ht (field t K x b ε n))
  rw [weight,invSq,le_div_iff₀ (sq_pos_of_pos hl)]
  nlinarith

theorem linear_growth (ht : 0 < t) (hk : 0 < K) (hx : x ≠ 0) (hs : Schedule b ε)
    (h : K ≤ t) (n : ℕ) : invSq x + n ≤ invSq (run t K x b ε n) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have hp := coupling_pos hk (hs.smooth n)
    have hh := (one_le_div hp).mpr ((coupling_le hk (hs.smooth n)).trans h)
    have he : 1 ≤ (t / coupling K (ε n)) ^ 2 := by nlinarith
    have hu : 0 ≤ invSq (run t K x b ε n) := by unfold invSq; positivity
    rw [schedule_step ht hk hx hs,Nat.cast_succ]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (weight_ge ht K x hs n))
    linarith [le_mul_of_one_le_left hu he]

lemma recover_abs (y : ℝ) : √((invSq y)⁻¹) = |y| := by
  simp [invSq,Real.sqrt_sq_eq_abs]

theorem cool_stable (ht : 0 < t) (hk : 0 < K) (hx : x ≠ 0) (hs : Schedule b ε) (h : K ≤ t) :
    Tendsto (run t K x b ε) atTop (𝓝 0) ∧ Tendsto (field t K x b ε) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => invSq (run t K x b ε n)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) (fun n => ?_) tendsto_natCast_atTop_atTop
    exact (le_add_of_nonneg_left (by unfold invSq; positivity)).trans
      (linear_growth ht hk hx hs h n)
  have he := hh.inv_tendsto_atTop.sqrt
  rw [Real.sqrt_zero] at he
  have hu : Tendsto (run t K x b ε) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact he.congr fun n => by rw [Real.norm_eq_abs,sub_zero,← recover_abs]; rfl
  have hv := (removed K hs).mul hu
  rw [mul_zero] at hv
  exact ⟨hu,hv⟩

end

end DFT.Lattice.Bridge.Mixing
