/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Interval

/-!
# Compressing singlet mixtures into two conjugate states

With the even doublon amplitude real, the real parts of
the remaining amplitudes fix the two time-even data. Their
imaginary parts restore the required probabilities.

## Main results

* `Mix.compress` keeps the occupation, coherence and all three basis probabilities.
* `conjugate_range` characterizes the two-state construction.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate

variable {x y z p d : ℝ}

def State.reverse (s : State) : State := ⟨conj s.u, conj s.v, conj s.w⟩

lemma State.reverse_data (s : State) (hs : s.unit) :
    s.reverse.unit ∧ s.reverse.X = s.X ∧ s.reverse.Y = -s.Y ∧
    s.reverse.Z = s.Z ∧ s.reverse.cost = s.cost := by
  refine ⟨by simpa [unit, mass, P, V, W, reverse] using hs, ?_, ?_, ?_,
    by simp [cost, P, W, reverse]⟩ <;>
    simp [reverse, X, Y, Z, innerR, Complex.mul_re, Complex.mul_im]; ring

private lemma restore {r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hh : x ^ 2 ≤ 4 * p * r) :
    ∃ c : ℂ, ‖c‖ ^ 2 = r ∧ 2 * innerR (√p) c = x := by
  rcases hp.eq_or_lt with he|he
  · subst p
    have hx : x = 0 := by nlinarith
    exact ⟨√r, by simp [sq_sqrt hr], by simp [innerR, hx]⟩
  let a := x / (2 * √p)
  have ha : a ^ 2 ≤ r := by
    unfold a
    rw [div_pow, mul_pow, sq_sqrt hp, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨⟨a,√(r - a ^ 2)⟩, ?_, ?_⟩
  · simp only [Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [sq_sqrt (sub_nonneg.mpr ha)]
  simp only [innerR, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, a]
  have := sqrt_pos.mpr he
  field_simp

theorem Mix.compress (m : Mix) :
    ∃ s : State, s.unit ∧ s.P = m.avg State.P ∧ s.V = m.avg State.V ∧ s.W = m.avg State.W ∧
      s.X = m.avg State.X ∧ s.Z = m.avg State.Z ∧ s.cost = m.avg State.cost := by
  obtain ⟨v,hv,hx⟩ := restore m.nonneg_P (m.nonneg (fun _ => sq_nonneg _)) m.x_bound
  obtain ⟨w,hw,hz⟩ := restore m.nonneg_P (m.nonneg (fun _ => sq_nonneg _)) m.z_bound
  let s : State := ⟨√(m.avg State.P), v, w⟩
  have hp : s.P = m.avg State.P := by simp [s, State.P, sq_sqrt m.nonneg_P]
  change s.V = m.avg State.V at hv
  change s.W = m.avg State.W at hw
  refine ⟨s, ?_, hp, hv, hw, hx, hz, ?_⟩
  · rw [State.unit, State.mass, hp, hv, hw, m.mass]
  rw [State.cost, hp, hw, m.cost]

theorem conjugate_range (hr : R x z ≤ 1) :
    (∃ s : State, s.unit ∧ s.X = x ∧ s.Z = z ∧ s.cost = d) ↔
      d ∈ Set.Icc (ensembleCost x z) (highCost x z) := by
  rw [← ensemble_range hr]
  constructor
  · rintro ⟨s, hs, rfl, rfl, rfl⟩
    obtain ⟨hu,hx,hy,hz,hc⟩ := s.reverse_data hs
    refine ⟨blend s s.reverse hs hu (1/2) (by norm_num) (by norm_num), ⟨?_, ?_, ?_⟩, ?_⟩ <;>
      rw [blend_avg] <;> first | rw [hx]; ring | rw [hy]; ring | rw [hz]; ring | rw [hc]; ring
  rintro ⟨m, hm, rfl⟩
  obtain ⟨s, hs, _, _, _, hx, hz, hc⟩ := m.compress
  exact ⟨s, hs, hx.trans hm.1, hz.trans hm.2.2, hc⟩

end

end DFT.Lattice.Bridge.Natural
