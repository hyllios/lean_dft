/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Controls
import DFT.Lattice.Bridge.Mixing.Reciprocal

/-!
# Cooling and removing regularization during iteration

Allow arbitrary positive temperature and nonnegative smoothing
sequences with the required limits. The physical gap controls
the level population uniformly in the trial bias.

## Main results

* `thermal_limit` holds along any sequence of site fields.
* `schedule_step` is the affine recurrence for the inverse square.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology Propagator

variable {t K x : ℝ} {b ε : ℕ → ℝ}

structure Schedule (b ε : ℕ → ℝ) : Prop where
  positive : ∀ n, 0 < b n
  smooth : ∀ n, 0 ≤ ε n
  cold : Tendsto b atTop atTop
  remove : Tendsto ε atTop (𝓝 0)

def run (t K x : ℝ) (b ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => output t (fun r => tanh (b n * r)) (coupling K (ε n) * run t K x b ε n)

def field (t K x : ℝ) (b ε : ℕ → ℝ) (n : ℕ) :=
  coupling K (ε n) * run t K x b ε n

def weight (t K x : ℝ) (b ε : ℕ → ℝ) (n : ℕ) :=
  invSq (tanh (b n * energy t (field t K x b ε n)))

lemma nonzero (ht : 0 < t) (hk : 0 < K) (hx : x ≠ 0) (hs : Schedule b ε) (n : ℕ) :
    run t K x b ε n ≠ 0 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    exact (mul_ne_zero_iff.mp
      (sign_change ht (coupling_pos hk (hs.smooth n)) (thermal (hs.positive n)) ih).ne).2

lemma changes (ht : 0 < t) (hk : 0 < K) (hx : x ≠ 0) (hs : Schedule b ε) (n : ℕ) :
    run t K x b ε n * run t K x b ε (n + 1) < 0 :=
  sign_change ht (coupling_pos hk (hs.smooth n)) (thermal (hs.positive n))
    (nonzero ht hk hx hs n)

theorem schedule_step (ht : 0 < t) (hk : 0 < K) (hx : x ≠ 0) (hs : Schedule b ε) (n : ℕ) :
    invSq (run t K x b ε (n + 1)) = weight t K x b ε n *
      (1 + (t / coupling K (ε n)) ^ 2 * invSq (run t K x b ε n)) :=
  reciprocal ht (coupling_pos hk (hs.smooth n)) (thermal (hs.positive n))
    (nonzero ht hk hx hs n)

lemma removed (K : ℝ) (hs : Schedule b ε) :
    Tendsto (fun n => coupling K (ε n)) atTop (𝓝 K) := by
  have he := (tendsto_const_nhds (x := K)).div ((hs.remove.mul_const K).const_add 1) (by simp)
  rw [zero_mul,add_zero,div_one] at he
  exact he

theorem thermal_limit (ht : 0 < t) (hs : Schedule b ε) (v : ℕ → ℝ) :
    Tendsto (fun n => tanh (b n * energy t (v n))) atTop (𝓝 1) := by
  have hh : Tendsto (fun n => 2 * (b n * energy t (v n))) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n => b n * t) (fun n => ?_)
      (hs.cold.atTop_mul_const ht)
    have he : t ≤ energy t (v n) := Real.le_sqrt_of_sq_le (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left he (hs.positive n).le,hs.positive n]
  have hw : Tendsto (fun n => exp (2 * (b n * energy t (v n))) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) (tendsto_exp_atTop.comp hh)
  have hv := (tendsto_const_nhds (x := (1 : ℝ))).sub (hw.inv_tendsto_atTop.const_mul 2)
  rw [mul_zero,sub_zero] at hv
  refine hv.congr fun n => ?_
  rw [tanh_form,Pi.inv_apply]
  field_simp
  ring

theorem weight_limit (ht : 0 < t) (K x : ℝ) (hs : Schedule b ε) :
    Tendsto (weight t K x b ε) atTop (𝓝 1) := by
  have hh := thermal_limit ht hs (field t K x b ε)
  have he := (hh.pow 2).inv₀ (by norm_num)
  rw [one_pow,inv_one] at he
  exact he.congr fun n => (one_div _).symm

end

end DFT.Lattice.Bridge.Mixing
