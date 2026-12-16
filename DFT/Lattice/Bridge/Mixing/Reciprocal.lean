/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Threshold

/-!
# An exact recurrence at full mixing

The inverse square of the amplitude evolves by an affine map.
The formula also holds with varying fields and populations.

## Main results

* `reciprocal` computes a single step.
* `critical_decay` gives the algebraic rate at the cold threshold.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology Propagator

variable {t K b a v x y : ℝ} {p : ℝ → ℝ}

def invSq (x : ℝ) := 1 / x ^ 2

lemma sign_change (ht : 0 < t) (hk : 0 < K) (hp : Population p) (hx : x ≠ 0) :
    x * output t p (K * x) < 0 := by
  have hh := energy_pos ht (K * x)
  have he := (hp.range _ hh).1
  rw [output,← mul_assoc,← mul_div_assoc]
  apply mul_neg_of_neg_of_pos _ he
  exact div_neg_of_neg_of_pos (by nlinarith [mul_pos hk (sq_pos_of_ne_zero hx)]) hh

theorem reciprocal (ht : 0 < t) (hk : 0 < K) (hp : Population p) (hx : x ≠ 0) :
    invSq (output t p (K * x)) = invSq (p (energy t (K * x))) *
      (1 + (t / K) ^ 2 * invSq x) := by
  have hh := energy_pos ht (K * x)
  have he := (hp.range _ hh).1
  rw [output,invSq,invSq,invSq,mul_pow,div_pow,gap_sq]
  field_simp
  ring

lemma full_step (t K x : ℝ) (p : ℝ → ℝ) :
    step (ratio t K p) 1 x = output t p (K * x) := by
  simp [update]

theorem critical_decay (ht : 0 < t) (hx : x ≠ 0) (n : ℕ) :
    let y := orbit (ratio t t (fun _ => 1)) 1 x n
    y ≠ 0 ∧ invSq y = invSq x + n := by
  induction n with
  | zero => exact ⟨hx,by simp [orbit]⟩
  | succ n ih =>
    rw [next,full_step]
    intro y
    have hh := sign_change ht ht cold ih.1
    refine ⟨(mul_ne_zero_iff.mp hh.ne).2,?_⟩
    unfold y
    rw [reciprocal ht ht cold ih.1,div_self ht.ne',ih.2]
    simp only [invSq,Nat.cast_succ]
    ring

end

end DFT.Lattice.Bridge.Mixing
