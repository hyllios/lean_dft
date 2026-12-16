/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.MeshLevels

/-!
# The total depletion of the limiting scalar spectrum

## Main results

* `ordered_tail` bounds all modes past a fixed rank once its energy exceeds a cutoff.
* `mesh_trace` identifies the sum of continuum occupations with the target mass.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Filter Topology Matrix Matrix.Spectral QM.ManyBody.BoseMode
open DFT.Lattice.Bridge
open scoped ComplexOrder
variable {d : periodicSpace} {φ : Amplitude}
  {p : (Fin M → ℝ) × (Fin M → ℂ)}

lemma ordered_mass (hb : 0 < β) (fit : MeshFit β d φ p) :
    ∑ i ∈ Finset.range M, depletion β (orderedLevel p.1 i) = gridMeasure M d := by
  obtain ⟨ha, he⟩ := regular_fit hb fit
  have H := ha.isHermitian.trace_cfc _ (basis_eigen ha.isHermitian) (depletion β)
  have hh := congrArg Complex.re H
  rw [Matrix.trace, Complex.re_sum, Complex.re_sum] at hh
  rw [ordered_sum p.1 (depletion β), ← show ∑ i, Matrix.Spectral.site
      (cfc (depletion β) (field (kinetic M) p.1)) i =
        ∑ i, depletion β (ha.isHermitian.eigenvalues i) from hh, he]
  simp only [gridMeasure, atomic_apply, pairing, one_mul, Finset.sum_div]

lemma ordered_nonneg (hb : 0 < β) (fit : MeshFit β d φ p) {k : ℕ} (hk : k < M) :
    0 ≤ depletion β (orderedLevel p.1 k) := by
  have ha := (regular_fit hb fit).1
  have h : 0 ≤ orderedLevel p.1 k := by
    have H : gridCount p.1 0 = 0 := by
      unfold gridCount
      exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦
        (ha.eigenvalues_pos i).not_gt)
    exact le_of_not_gt fun h ↦ (Nat.not_lt_zero k) (H ▸ (ordered_lt_iff _ _ hk).mp h)
  exact inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hb.le h)))

lemma ordered_tail (hb : 0 < β) (fit : MeshFit β d φ p) {r R : ℝ}
    (hr : 0 < r) (hd : ∀ t ∈ Icc (0 : ℝ) 1, r ≤ fnE d.val t)
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, fnE d.val t ≤ R)
    {n : ℕ} (hn : n < M) {L : ℝ} (hL : 0 < L) (hl : L < orderedLevel p.1 n) :
    ∑ i ∈ Finset.range M \ Finset.range n, depletion β (orderedLevel p.1 i) ≤
      (R + 8 / β ^ 2 + ‖d‖ ^ 2 / r) / L := by
  let F (x : ℝ) := if L < x then depletion β x else 0
  have ha := (regular_fit hb fit).1
  have up := grid_tail_bound hb fit hr (fun i ↦ hd _ (site_mem i))
    (fun i ↦ hR _ (site_mem i)) (sample_variation M d) ha hL
  rw [Finset.sum_filter, ← ordered_sum p.1 F] at up
  refine le_trans ?_ up
  have nn (i) (hi : i ∈ Finset.range M) (_ : i ∉ Finset.range M \ Finset.range n) :
      0 ≤ F (orderedLevel p.1 i) := by
    unfold F
    exact ite_nonneg (ordered_nonneg hb fit (Finset.mem_range.mp hi)) le_rfl
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset nn)
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
  have le : n ≤ i := le_of_not_gt fun h ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_range.mpr h)
  have H : orderedLevel p.1 n ≤ orderedLevel p.1 i := by
    rw [show orderedLevel p.1 n = _ from orderedLevel_fin p.1 ⟨n, hn⟩,
      show orderedLevel p.1 i = _ from orderedLevel_fin p.1 ⟨i, hi'⟩]
    exact Tuple.monotone_sort (gridLevel p.1) (show (⟨n, hn⟩ : Fin M) ≤ ⟨i, hi'⟩ from le)
  simp [F, hl.trans_le H]

variable {v : RingDual} (s : OrbitalData v) {m : ℕ → ℕ} [∀ j, NeZero (m j)]
  {P : ∀ j, (Fin (m j) → ℝ) × (Fin (m j) → ℂ)}

lemma mesh_level_pos (hb : 0 < β) (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t)
    (fit : ∀ j, MeshFit β d φ (P j)) (hm : Tendsto m atTop atTop)
    (hv : Tendsto (fun j ↦ atomic (P j).1) atTop (𝓝 v)) (i : ℕ) : 0 < s.E i := by
  obtain ⟨y, hy, high⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (continuousOn_fnE d.val)
  have h := limit_form_bound hb hd (fun t ht ↦ high ht) fit hm (v := v)
    (fun g ↦ ((ContinuousLinearMap.apply ℝ ℝ g).continuous.tendsto v).comp hv) (s.f i)
  rw [s.eq, s.emb, real_inner_self_eq_norm_sq, s.b.orthonormal.1 i, one_pow, mul_one, mul_one] at h
  exact (BoseMode.gap_pos hb (hd y hy)).trans_le h

lemma occupation_limit (hb : 0 < β) (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t)
    (fit : ∀ j, MeshFit β d φ (P j)) (hm : Tendsto m atTop atTop)
    (hv : Tendsto (fun j ↦ atomic (P j).1) atTop (𝓝 v)) (i : ℕ) :
    Tendsto (fun j ↦ depletion β (orderedLevel (P j).1 i)) atTop (𝓝 (depletion β (s.E i))) := by
  have H := level_limit s (a := fun j ↦ (P j).1) hm hv i
  exact (((H.const_mul β).rexp).sub_const 1).inv₀
    (depletion_den_pos hb (mesh_level_pos s hb hd fit hm hv i)).ne'

theorem mesh_trace (hb : 0 < β) (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t)
    (fit : ∀ j, MeshFit β d φ (P j)) (hm : Tendsto m atTop atTop)
    (hv : Tendsto (fun j ↦ atomic (P j).1) atTop (𝓝 v)) :
    HasSum (fun i ↦ depletion β (s.E i)) (ringIntegral d) := by
  obtain ⟨x, hx, low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (continuousOn_fnE d.val)
  obtain ⟨y, hy, high⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (continuousOn_fnE d.val)
  let r := fnE d.val x
  let R := fnE d.val y
  have hr : 0 < r := hd x hx
  have hR : 0 < R := hd y hy
  let C := R + 8 / β ^ 2 + ‖d‖ ^ 2 / r
  have hc : 0 < C := by unfold C; positivity
  have hp (i) : 0 ≤ depletion β (s.E i) :=
    (inv_pos.mpr (depletion_den_pos hb (mesh_level_pos s hb hd fit hm hv i))).le
  refine (hasSum_iff_tendsto_nat_of_nonneg hp _).mpr (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
  let L := C / ε + 1
  have hL : 0 < L := by unfold L; positivity
  have hε' : C / L < ε := by
    rw [div_lt_iff₀ hL, mul_comm, ← div_lt_iff₀ hε]
    exact lt_add_one _
  filter_upwards [s.grows.eventually (eventually_gt_atTop L)] with n hn
  have hs := tendsto_finsetSum (Finset.range n) fun i _ ↦ occupation_limit s hb hd fit hm hv i
  have ht : Tendsto (fun j ↦ atomic (fun _ : Fin (m j) ↦ 1) d) atTop (𝓝 (ringIntegral d)) :=
    ((ContinuousLinearMap.apply ℝ ℝ d).continuous.tendsto ringIntegral).comp (quadrature_limit hm)
  refine lt_of_le_of_lt (le_of_tendsto (hs.dist ht) ?_) hε'
  filter_upwards [hm.eventually (eventually_gt_atTop n),
    (level_limit s (a := fun j ↦ (P j).1) hm hv n).eventually (lt_mem_nhds hn)] with j hj h
  rw [dist_comm, Real.dist_eq, show atomic (fun _ : Fin (m j) ↦ 1) d = _ from
    (ordered_mass hb (fit j)).symm, ← Finset.sum_sdiff_eq_sub (Finset.range_mono hj.le)]
  rw [abs_of_nonneg (Finset.sum_nonneg fun i hi ↦ ordered_nonneg hb (fit j)
    (Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1))]
  exact ordered_tail hb (fit j) hr (fun _ ht ↦ low ht) (fun _ ht ↦ high ht) hj hL h

end DFT.Continuum.Torus.Bose
