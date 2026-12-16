/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Amplitude

/-!
# Density trajectories and their even and odd subsequences

At a positive limiting amplitude the multiplier tends to minus
one. Its sign eventually alternates the sign of the imbalance.

## Main results

* `stable` includes the borderline multiplier minus one.
* `alternating` gives the two limits when the orbit avoids zero.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology

variable {q : ℝ → ℝ} {a r x y : ℝ}

def orbit (q : ℝ → ℝ) (a x : ℝ) (n : ℕ) := (step q a)^[n] x

lemma next (q : ℝ → ℝ) (a x : ℝ) (n : ℕ) :
    orbit q a x (n + 1) = step q a (orbit q a x n) := Function.iterate_succ_apply' _ _ _

variable (hq : Law q) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hx : |x| ≤ 1)
include hq ha hx

lemma bounded (n : ℕ) : |orbit q a x n| ∈ interval := by
  refine ⟨abs_nonneg _,?_⟩
  induction n with
  | zero => exact hx
  | succ n ih => rw [next]; exact invariant hq ha ih

theorem limit_abs (hr : Target q a r) (hn : r = 0 ∨ ∀ n, orbit q a x n ≠ 0) :
    Tendsto (fun n => |orbit q a x n|) atTop (𝓝 r) := by
  exact amplitude hq ha.1 hr (bounded hq ha hx)
    (fun n => by rw [next,abs_step]) (hn.imp_right fun h n => abs_ne_zero.mpr (h n))

theorem stable (hh : a * (1 + q 0) ≤ 2) : Tendsto (orbit q a x) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs, sub_zero] using limit_abs hq ha hx (origin hh) (.inl rfl)

theorem alternating (hr : r ∈ Set.Ioo (0 : ℝ) 1) (he : a * (1 + q r) = 2)
    (hn : ∀ n, orbit q a x n ≠ 0) :
    ∃ z, |z| = r ∧ Tendsto (fun n => orbit q a x (2 * n)) atTop (𝓝 z) ∧
      Tendsto (fun n => orbit q a x (2 * n + 1)) atTop (𝓝 (-z)) := by
  have hi : r ∈ interval := ⟨hr.1.le,hr.2.le⟩
  have hl := limit_abs hq ha hx ⟨hi,he.le,.inr he⟩ (.inr hn)
  have hw := tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall (bounded hq ha hx)⟩
  let c (n : ℕ) := 1 - a * (1 + q |orbit q a x n|)
  have hc : Tendsto c atTop (𝓝 (-1)) := by
    have hh := ((((hq.cont r hi).tendsto.comp hw).const_add 1).const_mul a).const_sub 1
    rw [he,show (1 : ℝ) - 2 = -1 by norm_num] at hh
    exact hh
  have hd : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hc.eventually (gt_mem_nhds neg_one_lt_zero))
  have hs (n : ℕ) (h : N ≤ n) :
      0 < orbit q a x (2 * (n + 1)) ↔ 0 < orbit q a x (2 * n) := by
    have hp := mul_pos_of_neg_of_neg (hN (2 * n + 1) (by omega)) (hN (2 * n) (by omega))
    have hn' (k : ℕ) : orbit q a x (k + 1) = c k * orbit q a x k := next q a x k
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,hn',hn' (2 * n)]
    change 0 < c (2 * n + 1) * (c (2 * n) * orbit q a x (2 * n)) ↔ _
    rw [← mul_assoc,mul_pos_iff_of_pos_left hp]
  have hg (n : ℕ) (h : N ≤ n) : 0 < orbit q a x (2 * n) ↔ 0 < orbit q a x (2 * N) := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih => exact (hs n h).trans ih
  have hv : ∃ z, |z| = r ∧ Tendsto (fun n => orbit q a x (2 * n)) atTop (𝓝 z) := by
    by_cases hp : 0 < orbit q a x (2 * N)
    · refine ⟨r,abs_of_pos hr.1,(hl.comp hd).congr' ?_⟩
      filter_upwards [eventually_ge_atTop N] with n h
      exact abs_of_pos ((hg n h).mpr hp)
    refine ⟨-r,by rw [abs_neg,abs_of_pos hr.1],(hl.comp hd).neg.congr' ?_⟩
    filter_upwards [eventually_ge_atTop N] with n h
    exact neg_eq_iff_eq_neg.mpr (abs_of_nonpos (le_of_not_gt (hp ∘ (hg n h).mp)))
  obtain ⟨z,hz,hv⟩ := hv
  refine ⟨z,hz,hv,?_⟩
  have hh := (hc.comp hd).mul hv
  rw [neg_one_mul] at hh
  exact hh.congr fun n => (next q a x (2 * n)).symm

end

end DFT.Lattice.Bridge.Mixing
