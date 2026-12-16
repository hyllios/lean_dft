/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.MeshTrace

/-!
# Summability of the scalar orbital series in periodic H¹

## Main results

* `mesh_moment` transfers the first moment bound to the continuum.
* `orbital_series` sums the orbital densities in the form domain.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Filter Topology QM.ManyBody.BoseMode
variable {d : periodicSpace} {φ : Amplitude}
variable {v : RingDual} (s : OrbitalData v) {m : ℕ → ℕ} [∀ j, NeZero (m j)]
  {P : ∀ j, (Fin (m j) → ℝ) × (Fin (m j) → ℂ)}

theorem mesh_moment (hb : 0 < β) (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t)
    (fit : ∀ j, MeshFit β d φ (P j)) (hm : Tendsto m atTop atTop)
    (hv : Tendsto (fun j ↦ atomic (P j).1) atTop (𝓝 v)) :
    Summable fun k ↦ s.E k * depletion β (s.E k) := by
  obtain ⟨x, hx, low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (continuousOn_fnE d.val)
  obtain ⟨y, hy, high⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (continuousOn_fnE d.val)
  have he := mesh_level_pos s hb hd fit hm hv
  have hn (k) : 0 ≤ s.E k * depletion β (s.E k) :=
    mul_nonneg (he k).le (inv_nonneg.mpr (depletion_den_pos hb (he k)).le)
  refine summable_of_sum_range_le (c := fnE d.val y + 8 / β ^ 2 + ‖d‖ ^ 2 / fnE d.val x)
    hn fun n ↦ ?_
  have h := tendsto_finsetSum (Finset.range n) fun k _ ↦
    (level_limit s hm hv k).mul (occupation_limit s hb hd fit hm hv k)
  apply le_of_tendsto h
  filter_upwards [hm.eventually (eventually_ge_atTop n)] with j hj
  have ha := (regular_fit hb (fit j)).1
  have H := grid_energy_bound hb (fit j) (hd x hx) (fun i ↦ low (site_mem i))
    (fun i ↦ high (site_mem i)) (sample_variation (m j) d) ha
  rw [← ordered_sum (P j).1 (fun t ↦ t * depletion β t)] at H
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) ?_) H
  intro i hi _
  rcases le_total 0 (orderedLevel (P j).1 i) with h | h
  · exact mul_nonneg h (ordered_nonneg hb (fit j) (Finset.mem_range.mp hi))
  · exact mul_nonneg_of_nonpos_of_nonpos h (inv_nonpos.mpr (sub_nonpos.mpr
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hb.le h))))

theorem orbital_series {f : ℕ → periodicSpace} (hb : 0 < β) (he : ∀ i, 0 < s.E i)
    (mass : Summable fun k ↦ depletion β (s.E k))
    (moment : Summable fun k ↦ s.E k * depletion β (s.E k))
    (hn : ∀ k, ‖JE (f k).val‖ ^ 2 = 1)
    (hq : ∀ k, orbitalForm v (f k) (f k) = s.E k) :
    Summable fun k ↦ depletion β (s.E k) • periodicProduct (f k) (f k) := by
  let : CompleteSpace periodicSpace :=
    ((deltaH ⟨1, by simp⟩ - deltaH ⟨0, by simp⟩).isClosed_ker).isComplete.completeSpace_coe
  obtain ⟨b, H⟩ := ring_coercive v
  refine ((moment.add (mass.mul_left b)).mul_left ((1 + 2 * ‖evE‖) * (5 / 2))).of_norm_bounded
    fun i ↦ ?_
  have hp : 0 ≤ depletion β (s.E i) := inv_nonneg.mpr (depletion_den_pos hb (he i)).le
  have h := H (f i)
  rw [hq, hn, mul_one] at h
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left (norm_dE2_le (f i).val (f i).val) hp).trans ?_
  change depletion β (s.E i) * ((1 + 2 * ‖evE‖) * ‖f i‖ * ‖f i‖) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ depletion β (s.E i) * (1 + 2 * ‖evE‖)
    by positivity)]

end DFT.Continuum.Torus.Bose
