/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Memory.Causal
import DFT.Lattice.Bridge.HubbardDimerKernel

/-!
# The Kohn–Sham drive in the time domain

The unequal high-frequency strengths require an acceleration
term in addition to the retarded part of the kernel.

## Main results

* `feedback` recovers the driven Kohn–Sham equation along any coupled solution.
* `symbol` identifies the same kernel as in the frequency-domain Dyson equation.
-/

namespace DFT.Lattice.Bridge.Memory

noncomputable section
open Real MeasureTheory
open scoped Interval
open HubbardDimer.Response

def strength := 2 * gap * (187 / 98)
def acceleration (f x y : Signal) (t : ℝ) := -A*f t + K*y t - B*x t

def correction (x a : Signal) (t : ℝ) :=
  (1/A-1/strength)*a t + (B/A-gap^2/strength)*x t - (K/A)*wave (√C) x t

lemma strength_pos : 0 < strength := by unfold strength gap; positivity

theorem feedback {f x v y u : ℝ → ℝ} (h : Coupled f x v y u) (t : ℝ) :
    HasDerivAt v (acceleration f x y t) t ∧
    acceleration f x y t + gap^2*x t =
      -strength*(f t + correction x (acceleration f x y) t) := by
  refine ⟨h.1.force t,?_⟩
  have ha : 0 < A := by norm_num [A]
  have hb := strength_pos
  rw [correction,← (causal h).1,acceleration]
  field_simp
  ring

theorem symbol (z : ℝ) :
    kernel z = (1/A-1/strength)*(-z) + (B/A-gap^2/strength) + (K/A)/(z-C) := by
  change (z-gap^2)/strength - 7/36 * (z+antiresonance-4-49/4 +
    (antiresonance-4)*(antiresonance-49/4)/(z-antiresonance)) = _
  unfold A B K C antiresonance
  ring

theorem drive_response (z : ℝ) :
    interactingResponse z = charge (fun s => 1/(s-4)) (fun s => 1/(s-49/4)) z * (-1) := by
  rw [(response_formulas z).1]
  unfold charge combine
  ring

end
end DFT.Lattice.Bridge.Memory
