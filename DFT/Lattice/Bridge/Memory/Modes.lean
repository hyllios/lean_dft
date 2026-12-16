/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Memory.Uniqueness

/-!
# Resolving the two coupled oscillators into normal modes

The constants are in the full site-imbalance convention of the asymmetric
Hubbard dimer. Squared transition frequencies are four and forty-nine
quarters.

## Main results

* `construct` produces the coupled solution from the two driven modes.
* `recover` reconstructs each mode from an arbitrary coupled solution.
-/

namespace DFT.Lattice.Bridge.Memory

noncomputable section
open Real MeasureTheory
open scoped Interval

def A : ℝ := 36/7
def C : ℝ := 419/36
def B : ℝ := 4 + 49/4 - C
def K : ℝ := (C-4)*(49/4-C)

def combine (a b : ℝ) (x y : Signal) : Signal := fun t => a*x t + b*y t

lemma sum_derivative (a b : ℝ) {x y : ℝ → ℝ} {u v t : ℝ}
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (combine a b x y) (a*u + b*v) t :=
  (hx.const_mul a).add (hy.const_mul b)

def Coupled (f x v y u : Signal) :=
  Rest B (combine (-A) K f y) x v ∧ Rest C x y u

def charge := combine (-(100/21)) (-(8/21))
def memory := combine (-(48/77)) (48/77)

variable {f x v y u : ℝ → ℝ}

theorem construct (hx : Rest 4 f x v) (hy : Rest (49 / 4) f y u) :
    Coupled f (charge x y) (charge v u) (memory x y) (memory v u) := by
  constructor
  · refine ⟨by simp [charge,combine,hx.start,hy.start],by simp [charge,combine,hx.still,hy.still],
      fun t => sum_derivative _ _ (hx.speed t) (hy.speed t),fun t => ?_⟩
    convert sum_derivative (-(100/21)) (-(8/21)) (hx.force t) (hy.force t) using 1
    · rfl
    unfold charge memory combine A B K C
    ring
  refine ⟨by simp [memory,combine,hx.start,hy.start],by simp [memory,combine,hx.still,hy.still],
    fun t => sum_derivative _ _ (hx.speed t) (hy.speed t),fun t => ?_⟩
  convert sum_derivative (-(48/77)) (48/77) (hx.force t) (hy.force t) using 1
  · rfl
  unfold charge memory combine C
  ring

def low := combine (-(7/36)) (-(7/36)*(49/4-C))
def high := combine (-(7/36)) (7/36*(C-4))

theorem recover (h : Coupled f x v y u) :
    Rest 4 f (low x y) (low v u) ∧ Rest (49 / 4) f (high x y) (high v u) := by
  obtain ⟨hx,hy⟩ := h
  constructor
  · refine ⟨by simp [low,combine,hx.start,hy.start],by simp [low,combine,hx.still,hy.still],
      fun t => sum_derivative _ _ (hx.speed t) (hy.speed t),fun t => ?_⟩
    convert sum_derivative (-(7/36)) (-(7/36)*(49/4-C)) (hx.force t) (hy.force t) using 1
    · rfl
    unfold low combine A B K C
    ring
  refine ⟨by simp [high,combine,hx.start,hy.start],by simp [high,combine,hx.still,hy.still],
    fun t => sum_derivative _ _ (hx.speed t) (hy.speed t),fun t => ?_⟩
  convert sum_derivative (-(7/36)) (7/36*(C-4)) (hx.force t) (hy.force t) using 1
  · rfl
  unfold high combine A B K C
  ring

lemma undo (x y : Signal) :
    charge (low x y) (high x y) = x ∧ memory (low x y) (high x y) = y := by
  constructor <;> funext t <;> simp only [charge,low,high,memory,combine,C] <;> ring

end
end DFT.Lattice.Bridge.Memory
