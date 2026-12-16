/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Pure
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Ensemble bounds without restrictions on component phases

The discriminant of the averaged square of a ladder of two
amplitudes controls the two relevant coherences. Individual
states may carry currents that cancel in the average.

## Main results

* `Mix.cap` bounds the radius in terms of the mean even doublon weight.
* `Mix.face` gives the lower bound by the absolute site imbalance.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate

structure Mix where
  n : ℕ
  w : Fin n → ℝ
  pos : ∀ i, 0 ≤ w i
  sum : ∑ i, w i = 1
  state : Fin n → State
  norm : ∀ i, (state i).unit

namespace Mix

variable (m : Mix)

def avg (f : State → ℝ) := ∑ i, m.w i * f (m.state i)

def fits (x z : ℝ) : Prop :=
  m.avg State.X = x ∧ m.avg State.Y = 0 ∧ m.avg State.Z = z

lemma mono {f g : State → ℝ} (h : ∀ s, s.unit → f s ≤ g s) :
    m.avg f ≤ m.avg g := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (h _ (m.norm i)) (m.pos i)

lemma nonneg {f : State → ℝ} (h : ∀ s, 0 ≤ f s) : 0 ≤ m.avg f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (m.pos i) (h _)

lemma avg_const (a : ℝ) : m.avg (fun _ => a) = a := by
  rw [avg,← Finset.sum_mul,m.sum,one_mul]

lemma add (f g : State → ℝ) :
    m.avg (fun s => f s + g s) = m.avg f + m.avg g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

lemma mass : m.avg State.P + m.avg State.V + m.avg State.W = 1 := by
  rw [← m.add,← m.add,← m.avg_const 1]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (m.w i * ·) (m.norm i)

lemma cost : m.avg State.cost = m.avg State.P + m.avg State.W := m.add _ _

lemma gram (b : State → ℂ) :
    (m.avg fun s => 2*innerR s.u (b s))^2 ≤
      4*m.avg State.P*(m.avg fun s => ‖b s‖^2) := by
  have he (r : ℝ) : 0 ≤ m.avg State.P*(r*r) +
      (m.avg fun s => 2*innerR s.u (b s))*r + m.avg (fun s => ‖b s‖^2) := by
    have hh := m.nonneg (f := fun s => ‖(r : ℂ)*s.u + b s‖^2) (fun _ => sq_nonneg _)
    apply le_of_le_of_eq hh
    simp only [avg,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [State.P,innerR,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,
      Complex.mul_im,Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  exact sub_nonpos.mp (discrim_le_zero he)

lemma x_bound : m.avg State.X ^ 2 ≤ 4*m.avg State.P*m.avg State.V := m.gram State.v
lemma z_bound : m.avg State.Z ^ 2 ≤ 4*m.avg State.P*m.avg State.W := m.gram State.w

lemma cap : R (m.avg State.X) (m.avg State.Z) ≤ 4*m.avg State.P*(1-m.avg State.P) := by
  unfold R
  linear_combination m.x_bound + m.z_bound + 4*m.avg State.P*m.mass

theorem disk : R (m.avg State.X) (m.avg State.Z) ≤ 1 := by
  nlinarith [m.cap,sq_nonneg (1-2*m.avg State.P)]

lemma nonneg_P : 0 ≤ m.avg State.P := m.nonneg (fun _ => sq_nonneg _)

theorem face : |m.avg State.Z| ≤ m.avg State.cost := by
  rw [m.cost]
  have hw : 0 ≤ m.avg State.W := m.nonneg (fun _ => sq_nonneg _)
  nlinarith [m.nonneg_P,m.z_bound,sq_abs (m.avg State.Z),
    sq_nonneg (m.avg State.P-m.avg State.W),abs_nonneg (m.avg State.Z)]

end Mix

end

end DFT.Lattice.Bridge.Natural
