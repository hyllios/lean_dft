/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.AtomicFrame

/-!
# Exact piecewise-linear functional of the separated singlets

There is a flat central interval followed by two linear wings.
When two adjacent weights coincide the corresponding piece can
collapse to a point. The endpoint construction includes these ties.

## Main results

* `Dimer.atomic_range` characterizes all attainable imbalances.
* `Dimer.atomic_minimum` proves the exact constrained minimum.
* `Dimer.ground_errors` evaluates the error of using ground weights.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Real QM.Finite.Ensemble DFT.Lattice.Bridge.HubbardDimer.Response Piece

variable {p q U x : ℝ}

private lemma fraction {y d : ℝ} (hy : 0 ≤ y) (hd : y ≤ d) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, d * t = y := by
  rcases (hy.trans hd).eq_or_lt with he|he
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
  exact ⟨y/d, ⟨div_nonneg hy he.le,(div_le_one he).mpr hd⟩,mul_div_cancel₀ _ he.ne'⟩

private lemma piece (h : Allowed p q) (hx : |x| ≤ capacity p q) :
    ∃ s t, t ∈ Set.Icc (0 : ℝ) 1 ∧
      (ionic p q s t).1 - (ionic p q s t).2 = x ∧
      (ionic p q s t).1 + (ionic p q s t).2 = max (p+q) (|x|+2*q) := by
  have hp := h.2.1
  unfold capacity at hx
  rcases le_or_gt |x| (p-q) with hi|hi
  · obtain ⟨hl,hu⟩ := abs_le.mp hi
    obtain ⟨t,ht,he⟩ := fraction (y := (x+p-q)/2) (d := p-q) (by linarith) (by linarith)
    refine ⟨core,t,ht,?_⟩
    rw [max_eq_left (by linarith)]
    simp only [ionic]
    constructor <;> linarith
  obtain ⟨t,ht,he⟩ := fraction (y := |x|+q-p) (d := spread p q)
    (by linarith) (by unfold spread; linarith)
  rw [max_eq_right (by linarith : p+q ≤ |x|+2*q)]
  rcases le_total 0 x with hs|hs
  · refine ⟨left,t,ht,?_⟩
    rw [abs_of_nonneg hs] at he ⊢
    simp only [ionic]
    constructor <;> linarith
  · refine ⟨right,t,ht,?_⟩
    rw [abs_of_nonpos hs] at he ⊢
    simp only [ionic]
    constructor <;> linarith

theorem atomic_minimum (hU : 0 ≤ U) (h : Allowed p q) (hx : |x| ≤ capacity p q) :
    IsLeast (fibre (atomic U) (weights h) x) (atomicValue U p q x) := by
  constructor
  · obtain ⟨s,t,ht,hd,he⟩ := piece h hx
    rw [← populations h s ht] at hd he
    obtain ⟨hx',hu'⟩ := observe U (weights h) (mixFrame s ht)
    exact ⟨_,hx'.trans hd,hu'.trans (congrArg (U * ·) he)⟩
  · rintro _ ⟨φ,hφ,rfl⟩
    exact (atomic_lower hU h φ hφ).2

theorem atomic_range (h : Allowed p q) :
    (∃ φ : Frame, energy bias (weights h) φ = x) ↔ |x| ≤ capacity p q := by
  constructor
  · rintro ⟨φ,hφ⟩
    exact (atomic_lower (le_refl 0) h φ hφ).1
  · intro hx
    obtain ⟨φ,hφ,_⟩ := (atomic_minimum (le_refl 0) h hx).1
    exact ⟨φ,hφ⟩

theorem atomic_search (hU : 0 ≤ U) (h : Allowed p q) (hx : |x| ≤ capacity p q) :
    searchReal (atomic U) x p q = atomicValue U p q x := by
  rw [searchReal, dite_eq_left h]
  exact (atomic_minimum hU h hx).csInf_eq

theorem ground_errors (hU : 0 ≤ U) (h : Allowed p q) :
    let F := searchReal (atomic U)
    (∀ y : ℝ, |y| ≤ 1 → F y 0 0 = U * |y|) ∧
    F (p-q) p q - F (p-q) 0 0 = 2*U*q ∧
    F 0 p q - F 0 0 0 = U*(p+q) := by
  have hp := h.1
  have hq := h.2.1
  have hr := h.2.2
  have ha : |p-q| ≤ capacity p q := by
    rw [abs_of_nonneg (by linarith), capacity]; linarith
  have hb : |(0 : ℝ)| ≤ capacity p q := by rw [abs_zero, capacity]; linarith
  have hg (y : ℝ) (hy : |y| ≤ 1) : searchReal (atomic U) y 0 0 = U * |y| := by
    rw [atomic_search hU (by norm_num [Allowed]) (by simpa [capacity] using hy)]
    simp [atomicValue, abs_nonneg]
  refine ⟨hg,?_,?_⟩
  · rw [atomic_search hU h ha, hg _ (by unfold capacity at ha; linarith), atomicValue,
      abs_of_nonneg (by linarith), max_eq_left (by linarith)]
    ring
  · rw [atomic_search hU h hb, hg 0 (by norm_num), atomicValue, abs_zero,
      max_eq_left (by linarith)]
    ring

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
