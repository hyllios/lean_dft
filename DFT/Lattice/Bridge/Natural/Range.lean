/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Ceiling

/-!
# The full pure-state interval

The even doublon amplitude can have a nonzero imaginary
part while the two other amplitudes stay real. This
fills every intermediate cost at the prescribed matrix.

## Main results

* `centre_range` realizes arbitrary double occupation at half occupations.
* `pure_range` characterizes the complete interval.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate

variable {x y z p d : ℝ}

theorem centre_range (hd : 0 ≤ d) (hu : d ≤ 1) :
    ∃ s : State, s.fits 0 0 ∧ s.cost = d := by
  refine ⟨⟨0, ↑(√(1 - d)), ↑(√d)⟩, ?_⟩
  simp [State.fits, State.unit, State.mass, State.cost, State.P, State.V, State.W, State.X,
    State.Y, State.Z, innerR, sq_sqrt hd, sq_sqrt (sub_nonneg.mpr hu)]

lemma fill_weight (h : 0 < R x z) (hp : p ∈ Set.Icc (low x z) (high x z))
    (hr : R x z ≤ 1) : ∃ s : State, s.fits x z ∧ s.P = p := by
  have hh : 0 < 1 - p := by
    have hu := hp.2
    unfold high at hu
    linarith [positive_root h hr]
  have hc : R x z ≤ 4 * p * (1 - p) := by
    have he := mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)
    unfold high at he
    linarith [root_identity hr]
  let a := √(R x z / (4 * (1 - p)))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ^ 2 = R x z / (4 * (1 - p)) := sq_sqrt (by positivity)
  have he : a ^ 2 ≤ p := by
    rw [ha', div_le_iff₀ (by positivity)]
    linarith
  let s : State := ⟨⟨a, √(p - a ^ 2)⟩, ↑(x / (2 * a)), ↑(z / (2 * a))⟩
  have hu : s.P = p := by
    simp only [s, State.P, Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [sq_sqrt (sub_nonneg.mpr he)]
  refine ⟨s, ⟨?_, ?_, ?_, ?_⟩, hu⟩
  · rw [State.unit, State.mass, hu]
    simp only [s, State.V, State.W, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
    have ht := (eq_div_iff (by positivity)).mp ha'
    unfold R at ht
    field_simp
    linarith
  · simp only [s, State.X, innerR, Complex.mul_re, Complex.conj_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    field_simp
  · simp only [s, State.Y, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im,
      mul_zero]
  simp only [s, State.Z, innerR, Complex.mul_re, Complex.conj_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  field_simp

theorem pure_range (hr : R x z ≤ 1) :
    (∃ s : State, s.fits x z ∧ s.cost = d) ↔ d ∈ Set.Icc (pureCost x z) (highCost x z) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨State.pure_bound hs, State.ceiling hs⟩
  intro hd
  rcases (R_pos x z).eq_or_lt with he|he
  · have hx : x = 0 := by unfold R at he; nlinarith [sq_nonneg z]
    have hz : z = 0 := by unfold R at he; nlinarith [sq_nonneg x]
    subst x z
    norm_num [pureCost, highCost, R] at hd
    exact centre_range hd.1 hd.2
  have hh : low x z ≤ high x z := by unfold high; linarith [root_half x z]
  have hc : ContinuousOn (fun p : ℝ => z ^ 2 + x ^ 2 * p) (Set.Icc (low x z) (high x z)) :=
    by fun_prop
  have hl := (div_le_iff₀ he).mp hd.1
  have hu := mul_le_mul_of_nonneg_left hd.2 he.le
  rw [high_identity hr] at hu
  obtain ⟨p,hp,hpd⟩ := intermediate_value_Icc hh hc
    (show R x z * d ∈ Set.Icc _ _ from ⟨by linarith, hu⟩)
  obtain ⟨s,hs,hsp⟩ := fill_weight he hp hr
  refine ⟨s, hs, mul_left_cancel₀ he.ne' ?_⟩
  have hi := State.pure_identity hs.1 hs.2.2.1
  rw [hs.2.1, hs.2.2.2, hsp] at hi
  exact hi.trans hpd

end

end DFT.Lattice.Bridge.Natural
