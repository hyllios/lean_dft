/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Lattice.LiebReflection
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Spatial reflection of a bipartite many-body state

A wavefunction across the spatial cut has a coefficient matrix `W`. Its two
reflected trial states have coefficients given by the positive square roots of
the left and right reduced density matrices. The trace inequality compares
the cross terms in their energies.

## Main results

* `spatialReflection_trace_le` compares the coupling across a cut to the two
  reflected couplings for an arbitrary complex many-body coefficient matrix.
-/

namespace QM.ManyBody

open Matrix Complex
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι]
private abbrev Sq (ι : Type*) := Matrix ι ι ℂ

omit [Fintype ι] in
private lemma blockDiag_pos [Finite ι] {A B : Sq ι} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (fromBlocks A (0 : Sq ι) 0 B).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  let S := fromBlocks (CFC.sqrt A) (0 : Sq ι) 0 (CFC.sqrt B)
  have he : Sᴴ * S = fromBlocks A 0 0 B := by
    simp [S, fromBlocks_conjTranspose, fromBlocks_multiply,
      (CFC.sqrt_nonneg A).posSemidef.1.eq, (CFC.sqrt_nonneg B).posSemidef.1.eq,
      CFC.sqrt_mul_sqrt_self A ha.nonneg, CFC.sqrt_mul_sqrt_self B hb.nonneg]
  exact he ▸ posSemidef_conjTranspose_mul_self S

open Classical in
private lemma dilation_abs (W : Sq ι) :
    absMat (fromBlocks 0 W Wᴴ 0) = fromBlocks (CFC.sqrt (W * Wᴴ)) (0 : Sq ι) 0
      (CFC.sqrt (Wᴴ * W)) := by
  let H := fromBlocks 0 W Wᴴ 0
  have hh : H.IsHermitian := isHermitian_zero.fromBlocks rfl isHermitian_zero
  have ha := absMat_posSemidef hh
  have hb := blockDiag_pos (CFC.sqrt_nonneg (W * Wᴴ)).posSemidef
    (CFC.sqrt_nonneg (Wᴴ * W)).posSemidef
  have hs : CFC.sqrt (H * H) = absMat H :=
    (CFC.sqrt_eq_iff _ _ (by simpa [hh.eq] using (posSemidef_conjTranspose_mul_self H).nonneg)
      ha.nonneg).mpr (absMat_mul_absMat hh)
  rw [← hs]
  apply (CFC.sqrt_eq_iff _ _ (by simpa [hh.eq] using (posSemidef_conjTranspose_mul_self H).nonneg)
    hb.nonneg).mpr
  simp [H, fromBlocks_multiply,
    CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose W).nonneg,
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self W).nonneg]

private lemma trace_blocks (A B C D : Sq ι) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [trace, Fintype.sum_sum_type]

open Classical in
/-- The spatial-reflection trace bound for a Hermitian observable on either half.
The wavefunction `W` may be singular, non-Hermitian, and unnormalized. -/
theorem spatialReflection_trace_le (W : Sq ι) {A B : Sq ι} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    2 * (W * B * Wᴴ * A).trace.re ≤
      (CFC.sqrt (W * Wᴴ) * A * CFC.sqrt (W * Wᴴ) * A).trace.re +
      (CFC.sqrt (Wᴴ * W) * B * CFC.sqrt (Wᴴ * W) * B).trace.re := by
  classical
  have hh : (fromBlocks 0 W Wᴴ 0).IsHermitian := isHermitian_zero.fromBlocks rfl isHermitian_zero
  have hl : (fromBlocks A (0 : Sq ι) 0 B).IsHermitian := hA.fromBlocks (by simp) hB
  have h := trace_mul_herm_mul_le_abs hh hl
  rw [dilation_abs] at h
  simp only [fromBlocks_multiply, mul_zero, zero_mul, zero_add, add_zero, trace_blocks,
    Complex.add_re] at h
  have he : (Wᴴ * A * W * B).trace = (W * B * Wᴴ * A).trace := by
    rw [Matrix.mul_assoc (Wᴴ * A), trace_mul_comm, ← Matrix.mul_assoc]
  rw [he] at h
  linarith

/-- For a wavefunction coefficient matrix, this is the expectation numerator of left
and right Hamiltonians and a sum of reflection-positive boundary couplings. -/
noncomputable def spatialEnergyForm {κ : Type*} [Fintype κ] (A B W : Sq ι)
    (J : κ → Sq ι) (t : κ → ℝ) : ℝ :=
  (W * Wᴴ * A).trace.re + (Wᴴ * W * B).trace.re -
    ∑ i, t i * (W * J i * Wᴴ * J i).trace.re

open Classical in
/-- Two reflected trial wavefunctions have the original norm and their mean energy is
at most the original energy. This is the ground-state spatial reflection estimate in
coefficient-matrix coordinates. -/
theorem spatialReflection_trial_energy {κ : Type*} [Fintype κ] (A B W : Sq ι)
    (J : κ → Sq ι) (t : κ → ℝ) (hj : ∀ i, (J i).IsHermitian) (ht : ∀ i, 0 ≤ t i) :
    let L := CFC.sqrt (W * Wᴴ)
    let R := CFC.sqrt (Wᴴ * W)
    (L * Lᴴ).trace = (W * Wᴴ).trace ∧ (R * Rᴴ).trace = (W * Wᴴ).trace ∧
      spatialEnergyForm A A L J t + spatialEnergyForm B B R J t ≤
        2 * spatialEnergyForm A B W J t := by
  let L := CFC.sqrt (W * Wᴴ)
  let R := CFC.sqrt (Wᴴ * W)
  have hl : Lᴴ = L := (CFC.sqrt_nonneg _).posSemidef.1.eq
  have hr : Rᴴ = R := (CFC.sqrt_nonneg _).posSemidef.1.eq
  have ls : L * L = W * Wᴴ := CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose W).nonneg
  have rs : R * R = Wᴴ * W := CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self W).nonneg
  change (L * Lᴴ).trace = _ ∧ (R * Rᴴ).trace = _ ∧ _
  refine ⟨by rw [hl, ls], by rw [hr, rs, trace_mul_comm], ?_⟩
  have hsum : ∑ i, t i * (2 * (W * J i * Wᴴ * J i).trace.re) ≤
      ∑ i, t i * ((L * J i * L * J i).trace.re + (R * J i * R * J i).trace.re) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (spatialReflection_trace_le W (hj i) (hj i)) (ht i)
  simp_rw [mul_add, mul_left_comm (t _) 2] at hsum
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  change spatialEnergyForm A A L J t + spatialEnergyForm B B R J t ≤ _
  simp only [spatialEnergyForm, hl, hr, ls, rs]
  linarith

open Classical in
/-- Right-hand holes represent a half-filled state by a coefficient matrix commuting
with the half-system number operator. Both reflected trial states preserve this sector. -/
theorem spatialReflection_charge {Q W : Sq ι} (hQ : Q.IsHermitian) (h : Commute W Q) :
    Commute (CFC.sqrt (W * Wᴴ)) Q ∧ Commute (CFC.sqrt (Wᴴ * W)) Q := by
  have ha : Commute Wᴴ Q := by
    have hs := congrArg Matrix.conjTranspose h.eq
    simpa [Commute, SemiconjBy, conjTranspose_mul, hQ.eq] using hs.symm
  simp only [CFC.sqrt_eq_cfc]
  exact ⟨(h.mul_left ha).cfc_nnreal _, (ha.mul_left h).cfc_nnreal _⟩

open Classical in
/-- Variational energy lower bounds for the reflected systems give a lower bound for
the original system in the same charge sector, including the half-filled sector. -/
theorem spatialReflection_sector_bound {κ : Type*} [Fintype κ] {Q : Sq ι} (hQ : Q.IsHermitian)
    (A B : Sq ι) (J : κ → Sq ι) (t : κ → ℝ) (hj : ∀ i, (J i).IsHermitian)
    (ht : ∀ i, 0 ≤ t i) {eL eR : ℝ}
    (hL : ∀ V : Sq ι, Commute V Q → (V * Vᴴ).trace = 1 → eL ≤ spatialEnergyForm A A V J t)
    (hR : ∀ V : Sq ι, Commute V Q → (V * Vᴴ).trace = 1 → eR ≤ spatialEnergyForm B B V J t)
    (W : Sq ι) (hq : Commute W Q) (hn : (W * Wᴴ).trace = 1) :
    eL + eR ≤ 2 * spatialEnergyForm A B W J t := by
  obtain ⟨hl, hr, he⟩ := spatialReflection_trial_energy A B W J t hj ht
  obtain ⟨hql, hqr⟩ := spatialReflection_charge hQ hq
  exact (add_le_add (hL _ hql (hl.trans hn)) (hR _ hqr (hr.trans hn))).trans he

end QM.ManyBody
