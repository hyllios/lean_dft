/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Population
import DFT.Lattice.Bridge.Mixing.Orbit
import DFT.Lattice.Bridge.Propagator.Static

/-!
# The Hartree density map for two opposite spins

The repulsion is twice K. Subtract the constant K from the
diagonal Hartree field and update one spin at fixed unit charge.

## Main results

* `dimer_law` verifies every assumption of the global iteration theorem.
* `update` identifies the damped density step.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology Propagator

variable {t K b a v x y : ℝ} {p : ℝ → ℝ}

def ratio (t K : ℝ) (p : ℝ → ℝ) (y : ℝ) :=
  K * (p (energy t (K * y)) / energy t (K * y))

def output (t : ℝ) (p : ℝ → ℝ) (v : ℝ) := -v / energy t v * p (energy t v)

lemma hartree (K x : ℝ) :
    2 * K * ((1 + x) / 2) - K = K * x ∧ 2 * K * ((1 - x) / 2) - K = -(K * x) := by
  constructor <;> ring

theorem update (t K : ℝ) (p : ℝ → ℝ) (a x : ℝ) :
    step (ratio t K p) a x = (1 - a) * x + a * output t p (K * x) := by
  have he : energy t (K * |x|) = energy t (K * x) := by
    simp [energy,mul_pow]
  rw [step,ratio,he,output]
  ring

lemma growth (hk : 0 < K) (t : ℝ) (hx : 0 ≤ x) (h : x < y) :
    energy t (K * x) < energy t (K * y) := by
  exact Real.sqrt_lt_sqrt (by positivity)
    (add_lt_add_right (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left h hk)
      (mul_nonneg hk.le hx) (by decide : 2 ≠ 0)) _)

lemma quotient (ht : 0 < t) (hk : 0 < K) (hx : 0 ≤ x) (h : x ≤ y) :
    K * x / energy t (K * x) ≤ K * y / energy t (K * y) := by
  have hp := energy_pos ht (K * x)
  have hq := energy_pos ht (K * y)
  have hy := hx.trans h
  rw [div_le_div_iff₀ hp hq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow (K * y) (energy _ _),energy,energy,
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have he := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg hk.le hx) (mul_le_mul_of_nonneg_left h hk.le) 2)
    (sq_nonneg t)
  linarith

theorem dimer_law (ht : 0 < t) (hk : 0 < K) (hp : Population p) :
    Law (ratio t K p) := by
  have hc : Continuous (fun x => energy t (K * x)) := by unfold energy; fun_prop
  have hh (x : ℝ) := energy_pos ht (K * x)
  have hw (x : ℝ) := hp.range _ (hh x)
  refine ⟨(continuous_const.mul ((hp.cont.comp hc).div hc (fun x => (hh x).ne'))).continuousOn,
    fun x _ => mul_pos hk (div_pos (hw x).1 (hh x)),?_,?_,?_⟩
  · intro x hx y hy h
    exact mul_lt_mul_of_pos_left (hp.ratio (hh x) (hh y) (growth hk t hx.1 h)) hk
  · rw [ratio,mul_one,← mul_div_assoc,div_lt_one (energy_pos ht _)]
    have he := mul_le_of_le_one_right hk.le (hp.range _ (energy_pos ht K)).2
    exact he.trans_lt (Real.lt_sqrt_of_sq_lt (by nlinarith))
  intro x hx y hy h
  have hr : energy t (K * x) ≤ energy t (K * y) :=
    h.eq_or_lt.elim (fun e => by rw [e]) (fun h => (growth hk t hx.1 h).le)
  have he := mul_le_mul (quotient ht hk hx.1 h) (hp.mono (hh x) (hh y) hr)
    (hw x).1.le (div_nonneg (mul_nonneg hk.le hy.1) (hh y).le)
  change x * ratio t K p x ≤ y * ratio t K p y
  unfold ratio
  convert he using 1 <;> unfold energy <;> ring

lemma origin_ratio (ht : 0 < t) (K : ℝ) (p : ℝ → ℝ) :
    ratio t K p 0 = K * p t / t := by
  have he : energy t (K * 0) = t := by simp [energy,Real.sqrt_sq ht.le]
  rw [ratio,he,mul_div_assoc]

end

end DFT.Lattice.Bridge.Mixing
