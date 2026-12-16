/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Rotation
import DFT.Lattice.Bridge.Ensemble.Search

/-!
# Keeping the interacting ensemble density fixed

The rational rotation solves the density constraint by a quadratic
equation. The root that vanishes at zero residual gives an explicit
trial frame. This supplies a differentiable upper bound touching the
spectral lower bound.

## Main results

* `Dimer.compensate` solves the exact density constraint.
* `Dimer.squeeze` bounds the fixed-density search by the spectral
  value plus a quadratic cost.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Real QM.Finite.Ensemble DFT.Lattice.Bridge.HubbardDimer.Response Filter Topology

def disc (d : ℝ) := 1225 + 196*d*(6-21*d)

def adjust (d : ℝ) := 98*d / (35 + √(disc d))

def residual (x p q : ℝ) := (x - central p q) / spread p q

def cost (p q t : ℝ) := spread p q * (6*t^2 / (7+3*t^2))

variable {x p q d : ℝ}

theorem adjust_eq (hd : 0 < disc d) :
    (35 * adjust d + 6 * (adjust d)^2) / (49 + 21*(adjust d)^2) = d := by
  have he := sq_sqrt hd.le
  have hp : 0 < 35 + √(disc d) := by positivity
  apply (div_eq_iff (by positivity : 49 + 21*(adjust d)^2 ≠ 0)).mpr
  unfold adjust
  field_simp
  unfold disc at *
  linear_combination -49 * d * he

theorem compensate (h : Allowed p q) (hs : 0 < spread p q)
    (hd : 0 < disc (residual x p q)) :
    energy bias (weights h) (rotated (adjust (residual x p q))) = x := by
  rw [rotated_density, adjust_eq hd, residual, mul_div_cancel₀ _ hs.ne', add_sub_cancel]

theorem squeeze (hs : 0 < spread p q) (hd : 0 < disc (residual x p q)) :
    0 ≤ searchReal singletH x p q - slope p q ∧
    searchReal singletH x p q - slope p q ≤ cost p q (adjust (residual x p q)) := by
  by_cases h : Allowed p q
  · have hf := compensate h hs hd
    have hm : IsLeast (fibre singletH (weights h) x) (searchReal singletH x p q) :=
      attainment (S := interacting) rfl h ⟨_,hf⟩
    constructor
    · obtain ⟨φ,_,he⟩ := hm.1
      exact sub_nonneg.mpr ((ensemble_minimum h).2 ⟨φ,he⟩)
    · apply sub_le_iff_le_add.mpr
      exact hm.2 ⟨_,hf,by rw [rotated_energy, add_comm, cost]⟩
  · have he : searchReal singletH x p q = slope p q := by rw [searchReal, dite_eq_right h, slope]
    rw [he, sub_self]
    exact ⟨le_rfl, by unfold cost; positivity⟩

theorem strict_range (h : Allowed p q) (hs : 0 < capacity p q) :
    |central p q| < capacity p q := by
  have h₁ := h.1
  have h₂ := h.2.1
  unfold capacity at *
  unfold central
  rw [abs_lt]
  constructor <;> linarith

theorem central_state (h : Allowed p q) :
    energy bias (weights h) (rotated 0) = central p q ∧
    ∀ ψ, energy singletH (weights h) (rotated 0) ≤ energy singletH (weights h) ψ := by
  constructor
  · simp [rotated_density]
  intro ψ
  simpa [rotated_energy, slope] using
    (show slope p q ≤ energy singletH (weights h) ψ from (ensemble_minimum h).2 ⟨ψ,rfl⟩)

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
