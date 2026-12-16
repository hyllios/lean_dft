/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.MeshFamily

/-!
# Completeness of the limiting orbital family

## Main results

* `wave_orthonormal` transfers orthonormality from the grid measure.
* `orbital_complete` uses equality of dimensions below each cutoff
  to identify the closed span.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Filter Topology

private lemma wave_pair (a : Fin M → ℝ) {k l : ℕ} (hk : k < M) (hl : l < M) :
    gridMeasure M (periodicProduct (meshLift (gridWave a k)) (meshLift (gridWave a l))) =
      if k = l then 1 else 0 := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have h (f g : periodicSpace) (i : Fin M) : sample M (periodicProduct f g) i =
      sample M f i * sample M g i := fnE_dE2 _ _ (site_mem i)
  have he : Fin.ofNat M k = Fin.ofNat M l ↔ k = l := by
    rw [← Fin.val_inj]
    simp [Fin.ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl]
  simp only [gridMeasure, atomic_apply, pairing, h, sample_meshLift, one_mul, gridWave,
    mul_mul_mul_comm (Real.sqrt M) _ (Real.sqrt M), Real.mul_self_sqrt hm.le, ← Finset.mul_sum,
    grid_orthogonal, Equiv.apply_eq_iff_eq, he]
  split <;> simp [hm.ne']

variable {m : ℕ → ℕ} [∀ j, NeZero (m j)] {a : ∀ j, Fin (m j) → ℝ}
  {f : ℕ → periodicSpace}

theorem wave_orthonormal (hm : Tendsto m atTop atTop)
    (hf : ∀ k, Tendsto (fun j ↦ meshLift (gridWave (a j) k)) atTop (𝓝 (f k))) :
    Orthonormal ℝ (fun k ↦ JE (f k).val) := by
  apply orthonormal_iff_ite.mpr
  intro k l
  let u (k j) := meshLift (gridWave (a j) k)
  have h (k) : Tendsto (fun j ↦ JE (u k j).val) atTop (𝓝 (JE (f k).val)) :=
    (JE.continuous.tendsto _).comp ((continuous_subtype_val.tendsto _).comp (hf k))
  have D := (tendsto_iff_norm_sub_tendsto_zero (E := RingDual)).mp (quadrature_limit hm)
  have H := (((D.mul_const (1 + 2 * ‖evE‖)).mul (hf k).norm).mul (hf l).norm)
  rw [zero_mul, zero_mul, zero_mul] at H
  have err : Tendsto (fun j ↦ (gridMeasure (m j) - ringIntegral)
      (periodicProduct (u k j) (u l j))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j ↦ ?_) H
    rw [Real.norm_eq_abs]
    exact product_bound _ _ _
  have ht := err.add ((h k).inner (𝕜 := ℝ) (h l))
  rw [zero_add] at ht
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [hm.eventually (eventually_gt_atTop k),
    hm.eventually (eventually_gt_atTop l)] with j hk hl
  simp only [sub_apply, integral_periodicProduct, u, wave_pair (a j) hk hl, sub_add_cancel]

theorem orbital_complete {v : RingDual} (s : OrbitalData v)
    (ho : Orthonormal ℝ (fun k ↦ JE (f k).val))
    (eq : ∀ i g, orbitalForm v (f i) g = s.E i * inner ℝ (JE (f i).val) (JE g.val)) :
    (Submodule.span ℝ (range fun k ↦ JE (f k).val)).topologicalClosure = ⊤ := by
  let u (i) := JE (f i).val
  have off (i j) (h : s.E i < s.E j) : s.b.repr (u i) j = 0 := by
    have e := orbitalForm_symm v (s.f j) (f i)
    rw [s.eq, eq, s.emb, real_inner_comm (s.b j)] at e
    rw [HilbertBasis.repr_apply_apply]
    exact (mul_eq_mul_right_iff.mp e).resolve_left h.ne'
  apply top_unique
  rw [← s.b.dense_span]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  let L := s.E i + 1
  let N := s.count L
  let ix := fun k : Fin N ↦ k.val
  let A := Submodule.span ℝ (range (u ∘ ix))
  let B := Submodule.span ℝ (range (s.b ∘ ix))
  have sub : A ≤ B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change u k.val ∈ B
    have h (j : ℕ) (hj : j ∉ Finset.range N) : (s.b.repr (u k.val)) j • s.b j = 0 := by
      have lo : s.E k.val < L := s.lt_count.mp k.isLt
      have hi : L ≤ s.E j := le_of_not_gt fun h ↦ hj (Finset.mem_range.mpr (s.lt_count.mpr h))
      rw [off _ _ (lo.trans_le hi), zero_smul]
    have e := (s.b.hasSum_repr (u k.val)).tsum_eq.symm.trans (tsum_eq_sum h)
    rw [e]
    exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range.mpr ⟨⟨j, Finset.mem_range.mp hj⟩, rfl⟩))
  have idim : Function.Injective ix := Fin.val_injective
  let : FiniteDimensional ℝ B := FiniteDimensional.span_of_finite ℝ (finite_range _)
  have same : A = B := by
    apply Submodule.eq_of_le_of_finrank_le sub
    rw [show Module.finrank ℝ B = _ from
      finrank_span_eq_card (s.b.orthonormal.comp ix idim).linearIndependent,
      show Module.finrank ℝ A = _ from finrank_span_eq_card (ho.comp ix idim).linearIndependent]
  have hi : i < N := s.lt_count.mpr (lt_add_one _)
  have mem : s.b i ∈ B := Submodule.subset_span (mem_range.mpr ⟨⟨i, hi⟩, rfl⟩)
  rw [← same] at mem
  exact (Submodule.span_mono (range_comp_subset_range ix u)) mem

end DFT.Continuum.Torus.Bose
