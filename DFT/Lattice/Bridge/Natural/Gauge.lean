/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Interval

/-!
# Changing the phase convention on the singlet dimer

Opposite phases on the localized doublons rotate the two
components of coherence and preserve the interaction. The
rotation commutes with ensemble averaging.

## Main results

* `State.rotate_data` and `Mix.rotate_data` transfer the data.
* `phase_direction` chooses a gauge even at zero coherence.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate

variable {x y z p d : ℝ}

variable {a b : ℝ}

def State.rotate (s : State) (a b : ℝ) : State :=
  ⟨a * s.u + Complex.I * b * s.w, s.v, a * s.w + Complex.I * b * s.u⟩

lemma State.rotate_data (s : State) (h : a ^ 2 + b ^ 2 = 1) :
    let t := s.rotate a b
    t.cost = s.cost ∧ t.X = a * s.X - b * s.Y ∧ t.Y = a * s.Y + b * s.X ∧ t.Z = s.Z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [rotate, cost, P, W, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im]
    linear_combination (s.u.re^2 + s.u.im^2 + s.w.re^2 + s.w.im^2) * h
  · simp [rotate, X, Y, innerR, Complex.mul_re, Complex.mul_im]
    ring
  · simp [rotate, X, Y, innerR, Complex.mul_re, Complex.mul_im]
    ring
  simp [rotate, Z, innerR, Complex.mul_re, Complex.mul_im]
  linear_combination (s.u.re * s.w.re + s.u.im * s.w.im) * h

lemma State.rotate_unit {s : State} (hs : s.unit) (h : a ^ 2 + b ^ 2 = 1) :
    (s.rotate a b).unit := by
  have he := (s.rotate_data h).1
  unfold cost at he
  unfold unit mass at hs ⊢
  have hv : (s.rotate a b).V = s.V := rfl
  linarith

def Mix.rotate (m : Mix) (h : a ^ 2 + b ^ 2 = 1) : Mix :=
  { m with
    state := fun i => (m.state i).rotate a b
    norm := fun i => State.rotate_unit (m.norm i) h }

lemma Mix.rotate_data (m : Mix) (h : a ^ 2 + b ^ 2 = 1) :
    let r := m.rotate h
    r.avg State.cost = m.avg State.cost ∧
    r.avg State.X = a * m.avg State.X - b * m.avg State.Y ∧
    r.avg State.Y = a * m.avg State.Y + b * m.avg State.X ∧
    r.avg State.Z = m.avg State.Z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Finset.sum_congr rfl fun i _ =>
      congrArg (m.w i * ·) ((m.state i).rotate_data h).1
  · simp only [avg, rotate, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [((m.state i).rotate_data h).2.1]
    ring
  · simp only [avg, rotate, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [((m.state i).rotate_data h).2.2.1]
    ring
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (m.w i * ·) ((m.state i).rotate_data h).2.2.2

def coherence (x y : ℝ) := √(x ^ 2 + y ^ 2)

lemma phase_direction (x y : ℝ) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ a * coherence x y = x ∧ b * coherence x y = y := by
  by_cases h : coherence x y = 0
  · have hh := sq_sqrt (by positivity : 0 ≤ x ^ 2 + y ^ 2)
    change coherence x y ^ 2 = _ at hh
    rw [h] at hh
    exact ⟨1, 0, by norm_num, by rw [h]; nlinarith [sq_nonneg y],
      by rw [h]; nlinarith [sq_nonneg x]⟩
  refine ⟨x / coherence x y, y / coherence x y, ?_, div_mul_cancel₀ _ h, div_mul_cancel₀ _ h⟩
  rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 h), one_mul, coherence,
    sq_sqrt (by positivity)]

end

end DFT.Lattice.Bridge.Natural
