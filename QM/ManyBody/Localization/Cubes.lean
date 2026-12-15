/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Localization.Neutral

/-! # Area bound at an interface and vanishing cost per volume -/

noncomputable section

open MeasureTheory Set Filter
open scoped Real ENNReal

namespace QM.ManyBody.Localization.Interface

variable {n m : ℕ}

/-- A square column to the left of the interface. Its length can be arbitrary. -/
def column (L : ℝ) : Set X :=
  {x | x 0 ≤ 0 ∧ x 1 ∈ Icc 0 L ∧ x 2 ∈ Icc 0 L}

/-- The other cell may extend over the entire opposite half-space. -/
def right : Set X := {x | 0 < x 0}

private def strip (L : ℝ) : Set X :=
  WithLp.ofLp ⁻¹' Icc ![-1, 0, 0] ![0, L, L]

private lemma strip_volume {L : ℝ} (hL : 0 ≤ L) :
    volume (strip L) = ENNReal.ofReal (L ^ 2) := by
  rw [strip, (PiLp.volume_preserving_ofLp _).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi, Fin.prod_univ_three]
  simp [pow_two, ENNReal.ofReal_mul hL]

private lemma layer {L : ℝ} (x : X) (hx : x ∈ column L) (y : X) (hy : y ∈ right)
    (h : ‖x - y‖ ≤ 1) : x ∈ strip L := by
  have he : |x 0 - y 0| ≤ 1 := (PiLp.norm_apply_le (x - y) 0).trans h
  have hl : -1 ≤ x 0 := by
    change 0 < y 0 at hy
    linarith [(abs_le.mp he).1]
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j
    · exact hl
    · exact hx.2.1.1
    · exact hx.2.2.1
  intro j
  fin_cases j
  · exact hx.1
  · exact hx.2.1.2
  · exact hx.2.2.2

/-- Two adjacent cubes of side L are a special case. Neither the depths nor
the number of particles enter the estimate. -/
theorem area {P : Measure (Config n)} {Q : Measure (Config m)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {M L : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hp : Cell P (column L) M) (hq : Cell Q right M) :
    0 ≤ excess P Q ∧ excess P Q ≤ 32 * π ^ 3 * M ^ 2 * L ^ 2 := by
  have hn := strip_volume hL
  have hd : Disjoint (column L) right :=
    Set.disjoint_left.mpr fun _ h h' ↦ (not_lt.mpr h.1) h'
  have hb : MeasurableSet (strip L) :=
    measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp _).measurable
  simpa only [Measure.real_def, hn, ENNReal.toReal_ofReal (sq_nonneg _)] using
    (neutral hM hp hq hd hb (hn ▸ ENNReal.ofReal_ne_top) layer).2.2

/-- Along arbitrary growing interfaces with a common density cap, the price
per cubic volume vanishes, also when the particle numbers vary with scale. -/
theorem sublinear {N K : ℕ → ℕ} (P : ∀ i, Measure (Config (N i)))
    (Q : ∀ i, Measure (Config (K i))) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] {M : ℝ} {L : ℕ → ℝ} (hM : 0 ≤ M)
    (ht : Tendsto L atTop atTop)
    (hp : ∀ i, Cell (P i) (column (L i)) M) (hq : ∀ i, Cell (Q i) right M) :
    Tendsto (fun i ↦ excess (P i) (Q i) / L i ^ 3) atTop (nhds 0) := by
  have he := tendsto_const_nhds (x := 32 * π ^ 3 * M ^ 2) (f := atTop (α := ℕ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (he.div_atTop ht) ?_ ?_
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    exact div_nonneg (area hM hi.le (hp i) (hq i)).1 (by positivity)
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  refine (div_le_div_of_nonneg_right (area hM hi.le (hp i) (hq i)).2
    (by positivity : 0 ≤ L i ^ 3)).trans_eq ?_
  field_simp

end QM.ManyBody.Localization.Interface
end
