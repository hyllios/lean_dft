/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Gauge
import DFT.Lattice.Bridge.Natural.Conjugates

/-!
# Double occupations at a complex one-body matrix

In a basis where the measured coherence is real, compression
uses two conjugate singlets with identical double occupation.
Rotating both back restores the original current.

## Main results

* `full_pure` gives every pure cost.
* `full_ensemble` gives every mixed cost.
* `equal_pair` realizes any mixed cost with two equally weighted states.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate

variable {x y z p d : ℝ}

lemma unrotate {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1)
    (hx : a * coherence x y = x) (hy : b * coherence x y = y) :
    a * x - -b * y = coherence x y ∧ a * y + -b * x = 0 := by
  constructor
  · linear_combination -a * hx - b * hy + coherence x y * h
  linear_combination b * hx - a * hy

theorem full_pure (hr : R (coherence x y) z ≤ 1) :
    (∃ s : State, s.unit ∧ s.X = x ∧ s.Y = y ∧ s.Z = z ∧ s.cost = d) ↔
      d ∈ Set.Icc (pureCost (coherence x y) z) (highCost (coherence x y) z) := by
  obtain ⟨a,b,h,hx,hy⟩ := phase_direction x y
  rw [← pure_range hr]
  constructor
  · rintro ⟨s,hs,h₁,h₂,h₃,rfl⟩
    have hh : a ^ 2 + (-b) ^ 2 = 1 := by simpa using h
    obtain ⟨hc,hu,hv,hw⟩ := s.rotate_data hh
    obtain ⟨hf,hg⟩ := unrotate h hx hy
    exact ⟨_, ⟨State.rotate_unit hs hh, by rw [hu,h₁,h₂,hf],
      by rw [hv,h₁,h₂,hg], hw.trans h₃⟩, hc⟩
  rintro ⟨s,⟨hs,h₁,h₂,h₃⟩,rfl⟩
  obtain ⟨hc,hu,hv,hw⟩ := s.rotate_data h
  exact ⟨_, State.rotate_unit hs h, by rw [hu,h₁,h₂,mul_zero,sub_zero,hx],
    by rw [hv,h₁,h₂,mul_zero,zero_add,hy], hw.trans h₃, hc⟩

theorem full_ensemble (hr : R (coherence x y) z ≤ 1) :
    (∃ m : Mix, m.avg State.X = x ∧ m.avg State.Y = y ∧ m.avg State.Z = z ∧
      m.avg State.cost = d) ↔
      d ∈ Set.Icc (ensembleCost (coherence x y) z) (highCost (coherence x y) z) := by
  obtain ⟨a,b,h,hx,hy⟩ := phase_direction x y
  rw [← ensemble_range hr]
  constructor
  · rintro ⟨m,h₁,h₂,h₃,rfl⟩
    have hh : a ^ 2 + (-b) ^ 2 = 1 := by simpa using h
    obtain ⟨hc,hu,hv,hw⟩ := m.rotate_data hh
    obtain ⟨hf,hg⟩ := unrotate h hx hy
    exact ⟨m.rotate hh, ⟨by rw [hu,h₁,h₂,hf], by rw [hv,h₁,h₂,hg], hw.trans h₃⟩, hc⟩
  rintro ⟨m,⟨h₁,h₂,h₃⟩,rfl⟩
  obtain ⟨hc,hu,hv,hw⟩ := m.rotate_data h
  exact ⟨m.rotate h, by rw [hu,h₁,h₂,mul_zero,sub_zero,hx],
    by rw [hv,h₁,h₂,mul_zero,zero_add,hy], hw.trans h₃, hc⟩

theorem equal_pair (hr : R (coherence x y) z ≤ 1)
    (hd : d ∈ Set.Icc (ensembleCost (coherence x y) z) (highCost (coherence x y) z)) :
    ∃ s t : State, s.unit ∧ t.unit ∧ (s.X + t.X) / 2 = x ∧ (s.Y + t.Y) / 2 = y ∧
      s.Z = z ∧ t.Z = z ∧ s.cost = d ∧ t.cost = d := by
  obtain ⟨a,b,h,hx,hy⟩ := phase_direction x y
  obtain ⟨s,hs,h₁,h₂,h₃⟩ := (conjugate_range hr).mpr hd
  obtain ⟨ht,hu,hv,hw,hc⟩ := s.reverse_data hs
  obtain ⟨hc₁,hx₁,hy₁,hz₁⟩ := s.rotate_data h
  obtain ⟨hc₂,hx₂,hy₂,hz₂⟩ := s.reverse.rotate_data h
  refine ⟨_, _, State.rotate_unit hs h, State.rotate_unit ht h, ?_, ?_,
    hz₁.trans h₂, hz₂.trans (hw.trans h₂), hc₁.trans h₃, hc₂.trans (hc.trans h₃)⟩
  · rw [hx₁, hx₂, hu, hv, h₁, hx]
    ring
  rw [hy₁, hy₂, hu, hv, h₁, hy]
  ring

end

end DFT.Lattice.Bridge.Natural
