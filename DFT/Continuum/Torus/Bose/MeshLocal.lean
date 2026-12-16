/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.MeshFamily

/-!
# Local control of the limiting occupation sum

## Main results

* `grid_diagonal_sum` gives the exact fit in ordered real modes.
* `local_partial_le` bounds every partial sum of the limiting diagonal.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Filter Topology Matrix Matrix.Spectral QM.ManyBody.BoseMode
open DFT.Lattice.Bridge
variable {d : periodicSpace} {φ : Amplitude}
  {p : (Fin M → ℝ) × (Fin M → ℂ)}
open scoped ComplexOrder

private lemma real_site (a : Fin M → ℝ) (F : ℝ → ℝ) (i : Fin M) :
    Matrix.Spectral.site (cfc F (field (kinetic M) a)) i =
      ∑ k, F (gridLevel a k) * gridBasis a k i ^ 2 := by
  have H (k) : field (kinetic M) a *ᵥ (complexGridBasis a k).ofLp =
      (gridLevel a k : ℂ) • (complexGridBasis a k).ofLp := by
    rw [complexGridBasis_apply]
    exact grid_basis_eigen _ _
  rw [Matrix.Spectral.site, (hermitian kinetic_hermitian a).cfc_eq_sum _ H,
    Matrix.sum_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, complexGridBasis_apply]
  change ((F (gridLevel a k) : ℂ) * ((gridBasis a k i : ℂ) * star (gridBasis a k i : ℂ))).re = _
  simp [sq]

theorem grid_diagonal_sum (hb : 0 < β) (fit : MeshFit β d φ p) (i : Fin M) :
    ∑ k ∈ Finset.range M, depletion β (orderedLevel p.1 k) * gridWave p.1 k i ^ 2 =
      sample M d i := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have he := congrFun (regular_fit hb fit).2 i
  rw [real_site] at he
  rw [← Fin.sum_univ_eq_sum_range, ← div_mul_cancel₀ (sample M d i) hm.ne', ← he,
    ← Equiv.sum_comp (gridOrder p.1)
      (fun k ↦ depletion β (gridLevel p.1 k) * gridBasis p.1 k i ^ 2), Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [orderedLevel_fin, gridWave, Fin.ofNat_val_eq_self, mul_pow, Real.sq_sqrt hm.le]
  ring

variable {m : ℕ → ℕ} [∀ j, NeZero (m j)]

private lemma near_sites (hm : Tendsto m atTop atTop) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ i : ∀ j, Fin (m j), Tendsto (fun j ↦ QM.ManyBody.Torus.Ring.site (i j)) atTop (𝓝 x) := by
  have hn (j) : 0 < (m j : ℝ) := by exact_mod_cast NeZero.pos (m j)
  let i (j) : Fin (m j) := ⟨⌊x * m j⌋₊, (Nat.floor_lt (mul_pos hx.1 (hn j)).le).mpr
    (by simpa using mul_lt_mul_of_pos_right hx.2 (hn j))⟩
  refine ⟨i, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun j ↦ norm_nonneg _) (fun j ↦ ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hm)
  change ‖(⌊x * m j⌋₊ : ℝ) / m j - x‖ ≤ 1 / m j
  have le := (div_le_iff₀ (hn j)).mpr (Nat.floor_le (mul_pos hx.1 (hn j)).le)
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr le), neg_sub, sub_le_iff_le_add,
    ← add_div, le_div_iff₀ (hn j)]
  linarith [Nat.lt_floor_add_one (x * m j)]

private lemma moving_sample {g : ℕ → periodicSpace} {f : periodicSpace}
    (hg : Tendsto g atTop (𝓝 f)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    {i : ∀ j, Fin (m j)} (hi : Tendsto (fun j ↦ QM.ManyBody.Torus.Ring.site (i j)) atTop (𝓝 x)) :
    Tendsto (fun j ↦ sample (m j) (g j) (i j)) atTop (𝓝 (fnE f.val x)) := by
  let t (j) : Icc (0 : ℝ) 1 := ⟨_, site_mem (i j)⟩
  let y : Icc (0 : ℝ) 1 := ⟨x, Ioo_subset_Icc_self hx⟩
  have ht : Tendsto t atTop (𝓝 y) := tendsto_subtype_rng.mpr hi
  have h : Tendsto (fun j ↦ evE (g j).val) atTop (𝓝 (evE f.val)) :=
    (evE.continuous.tendsto _).comp ((continuous_subtype_val.tendsto _).comp hg)
  simpa only [evE_apply, t, y, sample] using h.eval ht

variable {v : RingDual} (s : OrbitalData v)
  {P : ∀ j, (Fin (m j) → ℝ) × (Fin (m j) → ℂ)} {f : ℕ → periodicSpace}

theorem local_partial_le (hb : 0 < β) (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t)
    (fit : ∀ j, MeshFit β d φ (P j)) (hm : Tendsto m atTop atTop)
    (hv : Tendsto (fun j ↦ atomic (P j).1) atTop (𝓝 v))
    (hf : ∀ k, Tendsto (fun j ↦ meshLift (gridWave (P j).1 k)) atTop (𝓝 (f k)))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, depletion β (s.E k) * fnE (f k).val x ^ 2 ≤ fnE d.val x := by
  obtain ⟨i, hi⟩ := near_sites hm hx
  have h (k) : Tendsto (fun j ↦ gridWave (P j).1 k (i j)) atTop (𝓝 (fnE (f k).val x)) := by
    simpa only [sample_meshLift] using moving_sample (hf k) hx hi
  have H := tendsto_finsetSum (Finset.range N) fun k _ ↦
    (occupation_limit s hb hd fit hm hv k).mul ((h k).pow 2)
  refine le_of_tendsto_of_tendsto H (moving_sample (tendsto_const_nhds (x := d)) hx hi) ?_
  filter_upwards [hm.eventually (eventually_ge_atTop N)] with j hj
  rw [← grid_diagonal_sum hb (fit j)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
    (fun k hk _ ↦ mul_nonneg (ordered_nonneg hb (fit j) (Finset.mem_range.mp hk)) (sq_nonneg _))

end DFT.Continuum.Torus.Bose
