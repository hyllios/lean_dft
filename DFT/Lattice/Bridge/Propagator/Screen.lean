/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Propagator.Window

/-!
# A dimer model with variable self-energy residue

All frequencies are measured from U/2. Varying the residue models a
reduction in pole strength while keeping the pole locations fixed.

## Main results

* `sum_rules` evaluates three moments of the two spectral lines.
* `movement` compares the gap and coherence at different strengths.
* `occupation` gives the site and bond entries of the occupied projector sum.
-/

namespace DFT.Lattice.Bridge.Propagator

noncomputable section
open Real Matrix QM.Green QM.Green.Dimer
open scoped InnerProductSpace

def radius (t r : ℝ) := √(4*t^2+r)
def strength (e R : ℝ) := 1/2+e/R
def innerGap (t r : ℝ) := 2*(radius t r-t)
def coherence (t r : ℝ) := t/radius t r

variable {t r s e : ℝ}

lemma radius_sq (hr : 0 ≤ r) : radius t r ^ 2 = 4*t^2+r :=
  Real.sq_sqrt (by positivity)

lemma radius_le (ht : 0 < t) (hr : 0 ≤ r) : 2*t ≤ radius t r := by
  nlinarith [radius_sq (t := t) hr,Real.sqrt_nonneg (4*t^2+r),
    show 0 ≤ radius t r from Real.sqrt_nonneg _]

lemma radius_pos (ht : 0 < t) (hr : 0 ≤ r) : 0 < radius t r := by
  linarith [radius_le ht hr]

lemma nonnegative (ht : 0 < t) (hr : 0 ≤ r) (he : |e| = t) :
    0 ≤ strength e (radius t r) := by
  have hp := radius_pos ht hr
  rw [strength,← neg_le_iff_add_nonneg,← neg_div,div_le_iff₀ hp]
  linarith [radius_le ht hr,neg_le_abs e]

theorem sum_rules (ht : 0 < t) (hr : 0 ≤ r) (he : |e| = t) :
    let R := radius t r
    let x := strength e R
    let y := strength (-e) R
    0 ≤ x ∧ 0 ≤ y ∧ x+y = 1 ∧ x*(e-R)+y*(e+R) = -e ∧
      x*(e-R)^2+y*(e+R)^2 = t^2+r := by
  refine ⟨nonnegative ht hr he,nonnegative ht hr (by rw [abs_neg,he]),?_,?_,?_⟩
  · unfold strength
    ring
  · unfold strength
    have hp := radius_pos ht hr
    field_simp
    ring
  · have hq : e^2 = t^2 := by rw [← he,sq_abs]
    have hp := radius_pos ht hr
    unfold strength
    field_simp
    linear_combination 2 * radius t r * radius_sq (t := t) hr - 6 * radius t r * hq

theorem movement (ht : 0 < t) (hr : 0 ≤ r) (hs : r < s) :
    innerGap t r < innerGap t s ∧ coherence t s < coherence t r := by
  have hp := radius_pos ht hr
  have he : radius t r < radius t s :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  exact ⟨by unfold innerGap; linarith,div_lt_div_of_pos_left ht hp he⟩

theorem occupation (t r : ℝ) :
    (strength t (radius t r)+strength (-t) (radius t r))/2 = 1/2 ∧
    (strength t (radius t r)-strength (-t) (radius t r))/2 = coherence t r := by
  unfold strength coherence
  constructor <;> ring

theorem endpoints (ht : 0 < t) (U : ℝ) :
    radius t 0 = 2*t ∧ radius t (U^2/4) = cD t U/2 := by
  have ha := radius_pos ht (le_refl 0)
  have hb := radius_pos ht (show 0 ≤ U^2/4 by positivity)
  have hc : 0 ≤ cD t U := Real.sqrt_nonneg _
  constructor
  · nlinarith [radius_sq (t := t) (le_refl 0)]
  · nlinarith [cD_sq (t := t) (U := U),
      radius_sq (t := t) (show 0 ≤ U^2/4 by positivity)]

end

end DFT.Lattice.Bridge.Propagator
