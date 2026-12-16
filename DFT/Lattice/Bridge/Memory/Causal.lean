/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Memory.Modes

/-!
# One extra oscillator reproduces the complete dimer response

## Main results

* `solution` is the exact time-domain charge response for arbitrary continuous drives.
* `causal` expresses the extra variable in terms of earlier density alone.
-/

namespace DFT.Lattice.Bridge.Memory

noncomputable section
open Real MeasureTheory
open scoped Interval

def density (f : Signal) := charge (wave 2 f) (wave (7/2) f)
def current (f : Signal) := charge (rate 2 f) (rate (7/2) f)
def hidden (f : Signal) := memory (wave 2 f) (wave (7/2) f)
def hiddenRate (f : Signal) := memory (rate 2 f) (rate (7/2) f)

variable {f x v y u : ℝ → ℝ}

lemma modes (hf : Continuous f) :
    Rest 4 f (wave 2 f) (rate 2 f) ∧ Rest (49 / 4) f (wave (7/2) f) (rate (7/2) f) := by
  constructor
  · simpa only [show (2:ℝ)^2 = 4 by norm_num] using solve (by norm_num : (0:ℝ) < 2) hf
  simpa only [show (7/2:ℝ)^2 = 49/4 by norm_num] using solve (by norm_num : (0:ℝ) < 7/2) hf

theorem solution (hf : Continuous f) :
    Coupled f (density f) (current f) (hidden f) (hiddenRate f) :=
  construct (modes hf).1 (modes hf).2

theorem unique (hf : Continuous f) (h : Coupled f x v y u) :
    x = density f ∧ v = current f ∧ y = hidden f ∧ u = hiddenRate f := by
  obtain ⟨hl,hh⟩ := recover h
  obtain ⟨hx,hv⟩ := hl.unique (by norm_num) (modes hf).1
  obtain ⟨hy,hu⟩ := hh.unique (by norm_num) (modes hf).2
  rw [density,current,hidden,hiddenRate,← hx,← hy,← hv,← hu]
  exact ⟨(undo x y).1.symm,(undo v u).1.symm,(undo x y).2.symm,(undo v u).2.symm⟩

theorem causal (h : Coupled f x v y u) : y = wave (√C) x ∧ u = rate (√C) x := by
  have hc : 0 < C := by norm_num [C]
  have hx : Continuous x := continuous_iff_continuousAt.mpr fun t => (h.1.speed t).continuousAt
  have hr := solve (sqrt_pos.mpr hc) hx
  rw [sq_sqrt hc.le] at hr
  exact h.2.unique hc hr

end
end DFT.Lattice.Bridge.Memory
