/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.KohnShamUniqueness

/-!
# Strict positivity of spinless ground-state densities

## Main results

* `spinless_ground_density_positive` rules out nodes by adding a point potential.
* `spinless_ensemble_density_positive` gives a positive uniform lower bound for a finite ensemble.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open Set MeasureTheory SturmLiouville DFT.Continuum.Line.GroundState
open scoped InnerProductSpace

/-- Evaluation at a point of the period cell, as a distributional potential. -/
def pointPotential (t : Icc (0 : ℝ) 1) : RingDual :=
  (deltaH t).comp periodicSpace.subtypeL

theorem point_apply (t : Icc (0 : ℝ) 1) (q : periodicSpace) :
    pointPotential t q = fnE q.val t := by
  change deltaH t q.val = _
  simpa using deltaH_toE t (h1N_fnE q.val)

theorem point_ne_constant (t : Icc (0 : ℝ) 1) (c : ℝ) :
    pointPotential t ≠ c • ringIntegral := by
  intro h
  have hc := congrArg (fun v : RingDual => v ringOne) h
  change pointPotential t ringOne = c * ringIntegral ringOne at hc
  rw [point_apply, ringIntegral_one, mul_one] at hc
  have hc1 : c = 1 := hc.symm.trans (periodicRep_eval _ _ t.prop)
  rw [hc1, one_smul] at h
  obtain ⟨φ, _, b, _, _, hJ, _, _⟩ := exists_periodic_orbitals 0
  have prod (i j : ℕ) : fnE (φ i).val t * fnE (φ j).val t = inner ℝ (b i) (b j) := by
    have H := congrArg (fun v : RingDual => v (periodicProduct (φ i) (φ j))) h
    change pointPotential t _ = ringIntegral _ at H
    rw [point_apply, integral_periodicProduct, hJ, hJ] at H
    exact (fnE_dE2 (φ i).val (φ j).val t.prop).symm.trans H
  have diag (i : ℕ) : fnE (φ i).val t ≠ 0 := by
    have H := prod i i
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow] at H
    intro hz
    simp [hz] at H
  exact mul_ne_zero (diag 0) (diag 1) ((prod 0 1).trans (b.orthonormal.2 (by decide)))

theorem spinless_ground_density_positive {n : ℕ} (v : RingDual) (u : SpinlessState n)
    (hu : u.energy v = spinlessGroundEnergy n v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < fnE u.density.val t := by
  let L := pointPotential ⟨t, ht⟩
  have nonneg (z : SpinlessState n) : 0 ≤ L z.density := by
    rw [show L z.density = _ from point_apply _ _, SpinlessState.density, totalDensityRep,
      orbitalDensity_eval _ ht]
    exact sq_nonneg _
  rw [← point_apply ⟨t, ht⟩]
  apply lt_of_le_of_ne (nonneg u)
  intro hz
  let : Nonempty (SpinlessState n) := ⟨u⟩
  have shift (z : SpinlessState n) : z.energy (L + v) = z.energy v + L z.density := by
    simp only [SpinlessState.energy, add_apply]; ring
  have ground : u.energy (L + v) = spinlessGroundEnergy n (L + v) := by
    apply le_antisymm _ (spinlessGroundEnergy_le _ _)
    apply le_ciInf
    intro z
    rw [shift, ← hz, add_zero, hu, shift]
    exact (spinlessGroundEnergy_le v z).trans (le_add_of_nonneg_right (nonneg z))
  obtain ⟨c, hc⟩ := spinless_ks_potential_unique (L + v) v
    (fun _ : Fin 1 => u) (fun _ : Fin 1 => u) (fun _ => 1) (fun _ => 1)
    (fun _ => one_pos) (fun _ => one_pos) (by simp) (by simp) (fun _ => ground) (fun _ => hu) rfl
  exact point_ne_constant ⟨t, ht⟩ c (by simpa only [add_sub_cancel_right] using hc)

/-- The finite ensemble density is uniformly bounded away from zero on the closed period cell. -/
theorem spinless_ensemble_density_positive {n m : ℕ} (v : RingDual)
    (u : Fin m → SpinlessState n) (p : Fin m → ℝ) (hp : ∀ i, 0 < p i)
    (h1 : ∑ i, p i = 1) (hg : ∀ i, (u i).energy v = spinlessGroundEnergy n v) :
    ∃ c > 0, ∀ t ∈ Icc (0 : ℝ) 1, c ≤ fnE (∑ i, p i • (u i).density : periodicSpace).val t := by
  let q := ∑ i, p i • (u i).density
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (continuousOn_fnE q.val)
  refine ⟨_, ?_, fun _ hs => hmin hs⟩
  change 0 < fnE q.val t
  rw [← point_apply ⟨t, ht⟩]
  simp only [q, map_sum, map_smul, smul_eq_mul, point_apply]
  have hm : 0 < m := by by_contra! h; have := Nat.eq_zero_of_le_zero h; subst m; simp at h1
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact Finset.sum_pos (fun i _ => mul_pos (hp i) (spinless_ground_density_positive v _ (hg i) ht))
    Finset.univ_nonempty

end DFT.Continuum.Torus.GroundState
