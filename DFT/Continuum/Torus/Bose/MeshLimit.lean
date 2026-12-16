/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.MeshSource
import QM.ManyBody.Torus.Ring.GridConsistency

/-!
# Compactness and stability under refinement

## Main results

* `mesh_compact` gives a common weak-star convergent subsequence of the three fields.
* `limit_form_bound` transfers the gap estimate to every scalar limit.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Filter Topology Matrix Matrix.Spectral
open DFT.Lattice.Bridge
open scoped ComplexOrder

private lemma form_lower {A : Matrix (Fin M) (Fin M) ℂ} (ha : A.IsHermitian) (z : Fin M → ℂ) :
    lowest ha * (∑ i, ‖z i‖ ^ 2) ≤ (star z ⬝ᵥ (A *ᵥ z)).re := by
  let u := WithLp.toLp 2 z
  have h := ha.dotProduct_mulVec_eq_sum ha.eigenvectorBasis (E := ha.eigenvalues) (basis_eigen ha) u
  change _ ≤ (star u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)).re
  rw [h]
  change _ ≤ ∑ k, ‖inner ℂ (ha.eigenvectorBasis k) u‖ ^ 2 * ha.eigenvalues k
  rw [show ∑ i, ‖z i‖ ^ 2 = ‖u‖ ^ 2 from
    (EuclideanSpace.norm_sq_eq u).symm, ← ha.eigenvectorBasis.sum_sq_norm_inner_right,
    mul_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)

private lemma sample_mass (g : periodicSpace) :
    Tendsto (fun m : ℕ ↦ (∑ i, sample m g i ^ 2) / m) atTop (𝓝 (‖JE g.val‖ ^ 2)) := by
  let f (t : ℝ) := circleField g (t : UnitAddCircle) ^ 2
  have hc : Continuous f :=
    ((circleField g).continuous.comp (AddCircle.continuous_mk' 1)).pow 2
  have h := grid_mean_tendsto hc
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
  rw [norm_JE_sq, show (∫ t, fnE g.val t ^ 2 ∂vol01) = ∫ t in Ioo (0 : ℝ) 1, f t by
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      congrArg (· ^ 2) (circleField_eval g (Ioo_subset_Icc_self ht)).symm]
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  let : NeZero m := ⟨hm.ne'⟩
  exact congrArg (· / (m : ℝ)) (Finset.sum_congr rfl fun i _ ↦
    congrArg (· ^ 2) (circleField_eval g (site_mem i)))

variable {d : periodicSpace} {φ : Amplitude} {R : ℝ}

private lemma mesh_form_bound (hb : 0 < β)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, fnE d.val t ≤ R)
    {p : (Fin M → ℝ) × (Fin M → ℂ)} (fit : MeshFit β d φ p) (g : periodicSpace) :
    BoseMode.gap β R * ((∑ i, sample M g i ^ 2) / M) ≤ orbitalForm (atomic p.1) g g := by
  obtain ⟨ha, he⟩ := (regular_grid_inverse (D := sample M d) hb
    (fun i ↦ hd _ (site_mem i)) (fun i ↦ hr _ (site_mem i)) (meshAmplitude M φ)).2 p fit
  let z (i : Fin M) := (sample M g i : ℂ)
  have h := (mul_le_mul_of_nonneg_right he
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖z i‖)).trans (form_lower ha.isHermitian z)
  rw [grid_form, gridK] at h
  simp only [z, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  have hs (i : Fin M) : sample M (periodicProduct g g) i = sample M g i ^ 2 :=
    (fnE_dE2 _ _ (site_mem i)).trans (sq _).symm
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  rw [orbitalForm_apply, real_inner_self_eq_norm_sq, atomic_apply, pairing]
  simp only [hs]
  refine le_trans ?_ (add_le_add_left (sample_variation_gradient M g) _)
  rw [variation]
  field_simp
  linarith

private lemma subseq (a : ℕ → RingDual) {B : ℝ} (h : ∀ i, ‖a i‖ ≤ B) :
    ∃ (v : RingDual) (k : ℕ → ℕ), StrictMono k ∧
      ∀ g, Tendsto (fun j ↦ a (k j) g) atTop (𝓝 (v g)) := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let w (i) := (a i).toWeakDual
  have mem i : w i ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : RingDual) B := by
    change dist (a i) 0 ≤ B
    exact (dist_zero_right (a i)).le.trans (h i)
  obtain ⟨v, _, k, hk, lim⟩ := WeakDual.isSeqCompact_closedBall ℝ periodicSpace 0 B mem
  exact ⟨v.toStrongDual, k, hk, fun g ↦ ((WeakDual.eval_continuous g).tendsto v).comp lim⟩

variable {m : ℕ → ℕ} [∀ j, NeZero (m j)]
  {p : ∀ j, (Fin (m j) → ℝ) × (Fin (m j) → ℂ)}

/-- Any sequence of exact fits has a subsequence converging on all H¹ tests. -/
theorem mesh_compact (hb : 0 < β) (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t)
    (fit : ∀ j, MeshFit β d φ (p j)) :
    ∃ (v a b : RingDual) (k : ℕ → ℕ), StrictMono k ∧ ∀ g,
      Tendsto (fun j ↦ atomic (p (k j)).1 g) atTop (𝓝 (v g)) ∧
      Tendsto (fun j ↦ sourceRe (p (k j)).2 g) atTop (𝓝 (a g)) ∧
      Tendsto (fun j ↦ sourceIm (p (k j)).2 g) atTop (𝓝 (b g)) := by
  obtain ⟨B, _, bound⟩ := mesh_field_bounds hb d hd φ
  have H (j) := bound (m j) (p j) (fit j)
  obtain ⟨v, l, hl, hv⟩ := subseq (fun j ↦ atomic (p j).1) (fun j ↦ (H j).1)
  obtain ⟨a, k, hk, ha⟩ := subseq (fun j ↦ sourceRe (p (l j)).2) (fun j ↦ (H (l j)).2.1)
  obtain ⟨b, r, hr, hB⟩ := subseq (fun j ↦ sourceIm (p (l (k j))).2)
    (fun j ↦ (H (l (k j))).2.2)
  exact ⟨v, a, b, l ∘ k ∘ r, hl.comp (hk.comp hr), fun g ↦
    ⟨(hv g).comp (hk.comp hr).tendsto_atTop, (ha g).comp hr.tendsto_atTop, hB g⟩⟩

theorem limit_form_bound (hb : 0 < β)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, fnE d.val t ≤ R)
    (fit : ∀ j, MeshFit β d φ (p j)) (hm : Tendsto m atTop atTop)
    {v : RingDual} (lim : ∀ g, Tendsto (fun j ↦ atomic (p j).1 g) atTop (𝓝 (v g)))
    (g : periodicSpace) : BoseMode.gap β R * ‖JE g.val‖ ^ 2 ≤ orbitalForm v g g := by
  rw [orbitalForm_apply]
  refine le_of_tendsto_of_tendsto (((sample_mass g).comp hm).const_mul _)
    ((lim (periodicProduct g g)).const_add _) (Eventually.of_forall fun j ↦ ?_)
  exact (mesh_form_bound hb hd hr (fit j) g).trans_eq (orbitalForm_apply _ _ _)

end DFT.Continuum.Torus.Bose
