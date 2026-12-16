/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Comparison

/-!
# False fractional charge at zero hopping

The exact plateau persists up to an imbalance field of one,
whereas the square-root functional has a linear response right
from the origin. Both statements allow all hopping coherences.

## Main results

* `exact_plateau` and `fractional` give the unique minimizing data.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate

variable {x z k : ℝ}

lemma basic_floor (hr : R x z ≤ 1) : |z| ≤ ensembleCost x z := by
  obtain ⟨m,_,hm,hc⟩ := two_states hr
  rw [← hc,← hm.2.2]
  exact m.face

lemma exact_min {k : ℝ} (hk : |k| < 1) (hr : R x z ≤ 1) :
    0 ≤ ensembleCost x z-k*z := by
  have he : k*z ≤ |z| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hk.le)
  exact sub_nonneg.mpr (he.trans (basic_floor hr))

theorem exact_plateau (hk : |k| < 1) (hr : R x z ≤ 1) :
    0 ≤ ensembleCost x z-k*z ∧ (ensembleCost x z-k*z = 0 ↔ x = 0 ∧ z = 0) := by
  refine ⟨exact_min hk hr,?_,?_⟩
  · intro he
    have hz : z = 0 := by
      by_contra hn
      have hh := mul_lt_mul_of_pos_right hk (abs_pos.mpr hn)
      rw [← abs_mul,one_mul] at hh
      linarith [le_abs_self (k*z),basic_floor hr]
    subst z
    have hx := (comparison hr).1
    rw [muller] at hx
    refine ⟨?_,rfl⟩
    by_contra hn
    have hp := gap_nonneg x 0
    have hh := div_pos (sq_pos_of_ne_zero hn) (show 0 < 2*(1+gap x 0) by positivity)
    linarith
  rintro ⟨rfl,rfl⟩
  simp [ensembleCost,R,edge]

theorem fractional (hk : |k| < 1) :
    R 0 (k/2) ≤ 1 ∧
    ∀ x z, R x z ≤ 1 → -k^2/4 ≤ muller x z-k*z ∧
      (muller x z-k*z = -k^2/4 ↔ x = 0 ∧ z = k/2) := by
  refine ⟨?_,?_⟩
  · unfold R
    nlinarith [sq_abs k,abs_nonneg k]
  intro x z _
  have hp := gap_nonneg x z
  have hh : 0 < 2*(1+gap x z) := by positivity
  have hn := div_nonneg (sq_nonneg x) hh.le
  unfold muller
  refine ⟨by nlinarith [sq_nonneg (z-k/2)],?_,?_⟩
  · intro he
    constructor
    · by_contra hx
      nlinarith [div_pos (sq_pos_of_ne_zero hx) hh,sq_nonneg (z-k/2)]
    nlinarith [sq_nonneg (z-k/2)]
  rintro ⟨rfl,rfl⟩
  ring

end

end DFT.Lattice.Bridge.Natural
