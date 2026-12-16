/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.AtomicSearch

/-!
# Mixing the densities versus mixing the energies

Compare a quadratic single-orbital interaction on the ensemble density
with its memberwise average. Separately test the exact ground search on
each member's own density. The latter can miss the entire interaction
even when the variance vanishes.

## Main results

* `Dimer.ghost` expresses the quadratic mixing error by a variance.
* `Dimer.localized`, `Dimer.delocalized` evaluate the two errors.
* `Dimer.same_mixture` shows that tied weights can hide this change of frame.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Real Matrix QM.Finite QM.Finite.Ensemble DFT.Lattice.Bridge.HubbardDimer.Response Piece

def pairCost (U x : ℝ) := U * (1+x^2) / 2

def variance (w : Weights 3) (Y : Fin 3 → ℝ) :=
  ∑ i, w.w i * (Y i - ∑ j, w.w j * Y j)^2

theorem ghost (w : Weights 3) (Y : Fin 3 → ℝ) (U : ℝ) :
    pairCost U (∑ i, w.w i * Y i) - ∑ i, w.w i * pairCost U (Y i) =
      -(U/2) * variance w Y := by
  let x := ∑ i, w.w i * Y i
  have he (i : Fin 3) :
      w.w i * pairCost U (Y i) =
        w.w i * (U/2 * (1-x^2)) + w.w i * Y i * (U*x) +
          U/2 * (w.w i * (Y i - x)^2) := by unfold pairCost; ring
  simp only [he, Finset.sum_add_distrib, ← Finset.sum_mul, w.total, ← Finset.mul_sum]
  change pairCost U x - (1 * (U/2*(1-x^2)) + x * (U*x) + U/2 * variance w Y) = _
  unfold pairCost
  ring

def memberGround (U : ℝ) (w : Weights 3) (φ : Frame) :=
  ∑ i, w.w i * searchReal (atomic U) (memberX φ i) 0 0

def localFrame := mixFrame core (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
def evenOdd := mixFrame core (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)

variable {p q U t : ℝ}

theorem plateau (U : ℝ) (h : Allowed p q) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    energy (atomic U) (weights h) (mixFrame core ht) = U*(p+q) := by
  rw [(observe _ _ _).2]
  have he := congrArg (fun z : ℝ × ℝ => z.1 + z.2) (populations h core ht)
  simp only [ionic] at he
  rw [he]
  ring

theorem localized (hU : 0 ≤ U) (h : Allowed p q) :
    variance (weights h) (memberX localFrame) = p+q-(p-q)^2 ∧
    energy (atomic U) (weights h) localFrame - memberGround U (weights h) localFrame = 0 := by
  have hg := (ground_errors hU h).1
  unfold localFrame
  rw [plateau, memberGround, core_members]
  constructor
  · norm_num [variance, weights, Fin.sum_univ_three]
    ring
  · norm_num [weights, Fin.sum_univ_three, hg 0 (by norm_num), hg 1 (by norm_num),
      hg (-1) (by norm_num)]
    ring

theorem delocalized (hU : 0 ≤ U) (h : Allowed p q) :
    variance (weights h) (memberX evenOdd) = 0 ∧
    energy (atomic U) (weights h) evenOdd - memberGround U (weights h) evenOdd = U*(p+q) := by
  have hg := (ground_errors hU h).1
  unfold evenOdd
  rw [plateau, memberGround, core_members]
  norm_num [variance, Fin.sum_univ_three, hg 0 (by norm_num)]

private lemma equal_pair (h : Allowed p p) (φ : Frame) :
    state (weights h) φ = (p : ℂ) • (1 : Mat) +
      ((↑(1-p-p) : ℂ) - p) • proj (φ 0) := by
  have hs := sum_proj_eq_one φ
  rw [← hs, state, Fin.sum_univ_three, Fin.sum_univ_three, smul_add, smul_add, sub_smul]
  simp only [weights, cons_val_zero, cons_val_one, cons_val_two, vecHead, vecTail]
  abel

theorem same_mixture (h : Allowed p p) :
    state (weights h) localFrame = state (weights h) evenOdd := by
  have he : localFrame 0 = evenOdd 0 := by
    ext i
    fin_cases i <;> simp [localFrame, evenOdd, mixFrame_eq, columns]
  rw [equal_pair, equal_pair, he]

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
