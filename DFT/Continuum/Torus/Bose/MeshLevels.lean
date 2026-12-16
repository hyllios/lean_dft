/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.MeshCount

/-!
# Convergence at fixed spectral rank

## Main results

* `level_limit` gives convergence of each ordered grid energy, with multiplicity.
* `ordered_sum` reindexes a grid trace by increasing energy.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Filter Topology

/-- The order on the M grid modes. -/
def gridOrder (a : Fin M → ℝ) := Tuple.sort (gridLevel a)

/-- Increasing list, repeated cyclically only to allow evaluation on coarse grids.
All sums use the first M entries. -/
def orderedLevel (a : Fin M → ℝ) (k : ℕ) := gridLevel a (gridOrder a (Fin.ofNat M k))

lemma orderedLevel_fin (a : Fin M → ℝ) (i : Fin M) :
    orderedLevel a i.val = gridLevel a (gridOrder a i) := by
  rw [orderedLevel, Fin.ofNat_val_eq_self]

lemma ordered_sum (a : Fin M → ℝ) (F : ℝ → ℝ) :
    ∑ i ∈ Finset.range M, F (orderedLevel a i) =
      ∑ i, F ((Matrix.Spectral.hermitian kinetic_hermitian a).eigenvalues i) := by
  rw [← Fin.sum_univ_eq_sum_range, grid_trace]
  simp only [orderedLevel_fin]
  exact Equiv.sum_comp (gridOrder a) (fun i ↦ F (gridLevel a i))

lemma ordered_lt_iff (a : Fin M → ℝ) (L : ℝ) {k : ℕ} (hk : k < M) :
    orderedLevel a k < L ↔ k < gridCount a L := by
  let i : Fin M := ⟨k, hk⟩
  let e := gridLevel a ∘ gridOrder a
  have mono : Monotone e := Tuple.monotone_sort _
  have h : gridCount a L = (Finset.univ.filter fun j ↦ e j < L).card := by
    rw [grid_count_real, Finset.card_filter, Finset.card_filter]
    exact (Equiv.sum_comp (gridOrder a) (fun j ↦ if gridLevel a j < L then 1 else 0)).symm
  rw [h, show orderedLevel a k = e i from orderedLevel_fin a i]
  constructor
  · intro hi
    rw [show k < _ ↔ k + 1 ≤ _ from Iff.rfl, show k + 1 = (Finset.Iic i).card from
      (Fin.card_Iic i).symm]
    exact Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (mono (Finset.mem_Iic.mp hj)).trans_lt hi⟩
  · intro hcard
    by_contra! hle
    apply hcard.not_ge
    rw [show k = (Finset.Iio i).card from (Fin.card_Iio i).symm]
    exact Finset.card_le_card fun j hj ↦ Finset.mem_Iio.mpr
      (lt_of_not_ge fun hi ↦ ((Finset.mem_filter.mp hj).2).not_ge (hle.trans (mono hi)))

variable {v : RingDual} (s : OrbitalData v) {m : ℕ → ℕ} [∀ j, NeZero (m j)]
  {a : ∀ j, Fin (m j) → ℝ}

lemma OrbitalData.between {x y : ℝ} (h : x < y) :
    ∃ L, x < L ∧ L < y ∧ ∀ i, s.E i ≠ L := by
  by_contra! H
  have sub : Ioo x y ⊆ range s.E := fun t ht ↦ H t ht.1 ht.2
  have hz := ((countable_range s.E).mono sub).measure_zero volume
  rw [Real.volume_Ioo] at hz
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne' hz

theorem level_limit (hm : Tendsto m atTop atTop)
    (hv : Tendsto (fun j ↦ atomic (a j)) atTop (𝓝 v)) (k : ℕ) :
    Tendsto (fun j ↦ orderedLevel (a j) k) atTop (𝓝 (s.E k)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨L, h₁, h₂, hL⟩ := s.between hx
    filter_upwards [mesh_count s hm hv hL, hm.eventually (eventually_gt_atTop k)] with j hj hk
    exact h₁.trans_le (le_of_not_gt fun h ↦ h₂.not_ge (s.lt_count.mp
      (hj ▸ (ordered_lt_iff (a j) L hk).mp h)).le)
  · intro x hx
    obtain ⟨L, h₁, h₂, hL⟩ := s.between hx
    filter_upwards [mesh_count s hm hv hL, hm.eventually (eventually_gt_atTop k)] with j hj hk
    exact lt_trans ((ordered_lt_iff (a j) L hk).mpr (hj.symm ▸ s.lt_count.mpr h₁)) h₂

end DFT.Continuum.Torus.Bose
