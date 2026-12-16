/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Inverse.Search
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# A target-independent schedule of cutoffs

Use a countable dense set in the strict epigraph of the supremum
of the truncated searches. The construction also works for empty
effective domains and for discontinuous searches.

## Main results

* `schedule` makes the local recovery estimates hold on the whole space.
-/

namespace DFT.Continuum.Torus.Grid.Singular

noncomputable section
open Filter Topology MeasureTheory ForMathlib UnitAddTorus
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [SecondCountableTopology X]

def Near (A : ℕ → X → ℝ≥0∞) (F : X → ℝ≥0∞) : Prop :=
  ∀ x, F x ≠ ∞ → ∀ {ε : ℝ}, 0 < ε → ∀ᶠ b in atTop,
    ∃ d : X, dist d x < ε ∧ A b d < ENNReal.ofReal ((F x).toReal + ε)

theorem schedule (A : ℕ → ℕ → X → ℝ≥0∞) (G : ℕ → X → ℝ≥0∞)
    (ha : ∀ j, Inverse.Approximation (A j) (G j)) :
    ∃ J : ℕ → ℕ, Tendsto J atTop atTop ∧
      Near (fun b => A (J b) b) (fun x => ⨆ j, G j x) := by
  classical
  let F := fun x => ⨆ j, G j x
  let S := {z : X × ℝ // F z.1 < ENNReal.ofReal z.2}
  have above (x : X) (hx : F x ≠ ∞) {δ : ℝ} (hd : 0 < δ) :
      F x < ENNReal.ofReal ((F x).toReal + δ) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hx]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  by_cases hs : Nonempty S
  swap
  · refine ⟨id, tendsto_id, fun x hx => ?_⟩
    exact (hs ⟨⟨(x, (F x).toReal + 1), above x hx zero_lt_one⟩⟩).elim
  obtain ⟨z, hz⟩ := TopologicalSpace.exists_dense_seq S
  let δ := fun j : ℕ => 1 / ((j : ℝ) + 1)
  let P (j b : ℕ) := ∀ i ∈ Finset.range (j + 1), ∃ d : X,
    dist d (z i).val.1 < δ j ∧ A j b d < ENNReal.ofReal (z i).val.2
  have good (j : ℕ) : ∀ᶠ b in atTop, P j b := by
    refine (eventually_all_finset (Finset.range (j + 1))).mpr fun i _ => ?_
    obtain ⟨r, hr, hc⟩ := (ha j).recover (z i).val.1
    have hu := (le_iSup (fun k => G k (z i).val.1) j).trans_lt (z i).prop
    filter_upwards [Metric.tendsto_nhds.mp hr (δ j) (by unfold δ; positivity),
      hc.eventually (gt_mem_nhds hu)] with b hb hb'
    exact ⟨r b, hb, hb'⟩
  let J := fun b => Nat.findGreatest (fun j => P j b) b
  have ht : Tendsto J atTop atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    filter_upwards [eventually_ge_atTop j, good j] with b hb hp
    exact Nat.le_findGreatest hb hp
  have hg : ∀ᶠ b in atTop, P (J b) b := by
    filter_upwards [good 0] with b hb
    exact Nat.findGreatest_spec (P := fun j => P j b) (Nat.zero_le b) hb
  refine ⟨J, ht, ?_⟩
  intro x hx ε he
  let y : S := ⟨(x, (F x).toReal + ε / 2), above x hx (half_pos he)⟩
  obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hz y _ (half_pos he)
  change max (dist x (z i).val.1) (dist ((F x).toReal + ε / 2) (z i).val.2) < ε / 2 at hi
  rw [max_lt_iff, Real.dist_eq, abs_lt] at hi
  have hd : Tendsto (fun b => δ (J b)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp ht
  filter_upwards [hg, ht.eventually (eventually_ge_atTop i),
    hd.eventually (gt_mem_nhds (half_pos he))] with b hb hbi hδ
  obtain ⟨d, hdx, hc⟩ := hb i (Finset.mem_range.mpr (Nat.lt_succ_of_le hbi))
  refine ⟨d, ?_, hc.trans_le (ENNReal.ofReal_le_ofReal ?_)⟩
  · have h := dist_triangle d (z i).val.1 x
    rw [dist_comm (z i).val.1 x] at h
    linarith [hi.1]
  change (z i).val.2 ≤ (F x).toReal + ε
  linarith [hi.2.1]

end

end DFT.Continuum.Torus.Grid.Singular
