/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.SpinlessSlater
import DFT.Continuum.Torus.GroundState.OrbitalPositivity

/-!
# Kohn–Sham uniqueness from the spinless fermionic energy bound

## Main results

* `spinless_unique_of_filling_bound` reduces ensemble potential uniqueness to the
  lower bound by the sum of the lowest one-body energies at the midpoint potential.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open Set MeasureTheory SturmLiouville Filter Topology DFT.Continuum.Line.GroundState
open scoped InnerProductSpace

/-- It suffices that the sum of the first N one-body eigenvalues is a lower bound in
the full antisymmetric form domain at the midpoint of the two potentials. -/
theorem spinless_unique_of_filling_bound {n m k : ℕ} (v w : RingDual)
    (u : Fin m → SpinlessState n) (z : Fin k → SpinlessState n)
    (p : Fin m → ℝ) (q : Fin k → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1)
    (hu : ∀ i, (u i).energy v = spinlessGroundEnergy n v)
    (hz : ∀ j, (z j).energy w = spinlessGroundEnergy n w)
    (hρ : (∑ i, p i • densityEmbedding (u i).density) =
      ∑ j, q j • densityEmbedding (z j).density)
    (hfill : let V := (2 : ℝ)⁻¹ • (v + w)
      ∃ (φ : ℕ → periodicSpace) (lam : ℕ → ℝ) (b : HilbertBasis ℕ ℝ HL),
        (∀ j, JE (φ j).val = b j) ∧
        (∀ j g, orbitalForm V (φ j) g = lam j * ⟪b j, JE g.val⟫_ℝ) ∧
        (∀ g : periodicSpace, lam 0 * ‖JE g.val‖ ^ 2 ≤ orbitalForm V g g) ∧
        ∑ i : Fin (n + 1), lam i ≤ spinlessGroundEnergy n V) :
    ∃ c : ℝ, v - w = c • ringIntegral := by
  let V := (2 : ℝ)⁻¹ • (v + w)
  obtain ⟨φ, lam, b, hJ, hE, h0, hbound⟩ := hfill
  let e (i : Fin (n + 1)) := φ i
  have ortho : Orthonormal ℝ (fun i => JE (e i).val) := by
    simpa only [e, hJ, Function.comp_def] using b.orthonormal.comp (fun i : Fin (n + 1) => i.val) Fin.val_injective
  obtain ⟨d, _, hd⟩ := exists_spinless_slater e ortho
  have hmid : d.energy V = spinlessGroundEnergy n V := by
    apply le_antisymm _ (spinlessGroundEnergy_le V d)
    rw [hd]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hbound
    change orbitalForm ((2 : ℝ)⁻¹ • (v + w)) (φ i.val) (φ i.val) = lam i.val
    rw [hE, hJ, real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, mul_one]
  have hne : 0 < m := by by_contra! h; have := Nat.eq_zero_of_le_zero h; subst m; simp at hp1
  let i : Fin m := ⟨0, hne⟩
  have common := (spinless_common_ground_ensembles v w u z p q hp hq hp1 hq1 hu hz hρ).1 i
  obtain ⟨hdv, hdw⟩ := spinless_midpoint_ground v w (u i) d (hu i) common hmid
  have trace (W : RingDual) (h : d.energy W = spinlessGroundEnergy n W)
      (a : Fin (n + 1) → periodicSpace) (ha : Orthonormal ℝ (fun j => JE (a j).val)) :
      ∑ j, orbitalForm W (e j) (e j) ≤ ∑ j, orbitalForm W (a j) (a j) := by
    obtain ⟨y, _, hy⟩ := exists_spinless_slater a ha
    rw [← hd, h, ← hy]
    exact spinlessGroundEnergy_le W y
  have norm0 := (congrArg norm (hJ 0)).trans (b.orthonormal.1 0)
  obtain ⟨c, _, hc⟩ := positive_smul_of_ground_orbital V (lam 0) (φ 0) norm0
    (fun g => by simpa only [orbitalForm_apply, real_inner_self_eq_norm_sq] using h0 g)
    (fun g => by rw [← orbitalForm_apply, hE, hJ])
  apply occupied_space_potential_unique v w e ortho (trace v hdv) (trace w hdw) _ _ hc
  exact (Submodule.span ℝ (range e)).smul_mem c
    (Submodule.subset_span (mem_range_self (0 : Fin (n + 1))))

end DFT.Continuum.Torus.GroundState
