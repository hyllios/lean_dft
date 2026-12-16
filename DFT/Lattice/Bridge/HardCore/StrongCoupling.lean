/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Branches

/-!
# Pair hopping in the attractive Hubbard dimer

The low singlets split even though compression to the original bare
doublons has zero hopping. Rationalizing the exact splitting yields
a uniform fourth-order bound on the error of second-order hopping.

## Main results

* `Attractive.hopping_error` controls the effective hopping.
* `Attractive.broken_bound` bounds the broken-pair component.
-/

namespace DFT.Lattice.Bridge.HardCore
namespace Attractive

noncomputable section
open Real Matrix Ensemble.Dimer HubbardDimer

def splitting (t V : ℝ) := cH t (-V)
def hopping (t V : ℝ) := (splitting t V - V)/4
def broken (t V : ℝ) := (splitting t V - V)/(2*splitting t V)

variable {t V : ℝ}

lemma separation (ht : 0 < t) (hV : 0 < V) : V < splitting t V := by
  simpa [splitting, abs_of_pos hV] using abs_lt_cH (U := -V) ht.ne'

lemma identity (t V : ℝ) : (splitting t V - V)*(splitting t V + V) = 16*t^2 := by
  unfold splitting
  nlinarith [cH_sq (t := t) (U := -V)]

lemma levels (ht : 0 < t) (hV : 0 < V) :
    StrictMono (symE t (-V)) ∧ symE t (-V) 0 = -V-2*hopping t V ∧
    symE t (-V) 1 = -V ∧ symE t (-V) 2 - symE t (-V) 1 = (splitting t V + V)/2 ∧
    V < (splitting t V + V)/2 := by
  refine ⟨sym_strict ht _,?_,rfl,?_,by linarith [separation ht hV]⟩ <;>
    simp [symE,E0,hopping,splitting] <;> ring

theorem hopping_error (ht : 0 < t) (hV : 0 < V) :
    0 < 2*t^2/V - hopping t V ∧ 2*t^2/V - hopping t V ≤ 8*t^4/V^3 := by
  have hc := separation ht hV
  have hp := hV.trans hc
  have he : hopping t V = 4*t^2/(splitting t V + V) := by
    rw [hopping, eq_div_iff (by positivity)]
    linarith only [identity t V]
  have hr : 2*t^2/V - hopping t V =
      32*t^4/(V*(splitting t V + V)^2) := by
    rw [he]
    field_simp
    linear_combination 2 * identity t V
  rw [hr]
  refine ⟨by positivity,?_⟩
  have hd : 4*V^3 ≤ V*(splitting t V + V)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ 2*V)
      (by linarith : 2*V ≤ splitting t V + V) 2) hV.le]
  calc
    _ ≤ 32*t^4/(4*V^3) := div_le_div_of_nonneg_left (by positivity) (by positivity) hd
    _ = _ := by field_simp; norm_num

lemma broken_eq (ht : 0 < t) (hV : 0 < V) :
    broken t V = 8*t^2/(splitting t V * (splitting t V + V)) := by
  have hp := hV.trans (separation ht hV)
  unfold broken
  field_simp
  linarith only [identity t V]

theorem broken_bound (ht : 0 < t) (hV : 0 < V) :
    covAmp t (-V) ^ 2 = broken t V ∧ broken t V ≤ 4*t^2/V^2 := by
  have hc := separation ht hV
  have hp := hV.trans hc
  rw [broken_eq ht hV]
  constructor
  · have he : length t (-V) ^ 2 = 2*splitting t V*(splitting t V+V) := by
      rw [length, sq_sqrt (by positivity)]
      change (splitting t V - -V)^2 + (4*t)^2 = _
      nlinarith [identity t V]
    rw [covAmp, div_pow, he]
    field_simp
    norm_num
  · have hd : 2*V^2 ≤ splitting t V * (splitting t V + V) := by nlinarith
    calc
      _ ≤ 8*t^2/(2*V^2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hd
      _ = _ := by field_simp; norm_num

end
end Attractive

end DFT.Lattice.Bridge.HardCore
