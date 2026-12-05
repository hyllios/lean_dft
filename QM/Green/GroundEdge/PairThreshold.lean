/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.GalitskiiMigdal
import QM.Green.GroundEdge.PairPositivity

/-!
# The two-particle threshold above a one-particle ground space

## Main results

* `pair_threshold` gives the lower bound `2e` and identifies the annihilations
  of a threshold eigenstate as vectors in the complete one-particle ground space.
-/

namespace QM.Green

open Matrix QM.ManyBody Complex
open scoped ComplexOrder

variable {M : ℕ} {h : Matrix (Fin M) (Fin M) ℂ}
  {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}

private lemma balance_threshold {κ : Type*} [Fintype κ] (ε w : κ → ℝ) {v e F : ℝ}
    (hv : 0 ≤ v) (hw : ∀ k, 0 ≤ w k) (hε : ∀ k, e ≤ ε k)
    (hs : ∑ k, w k = 2) (hm : ∑ k, (F - ε k) * w k = F + v) :
    2 * e ≤ F ∧ (F = 2 * e → ∀ k, ε k ≠ e → w k = 0) := by
  have bal : ∑ k, (ε k - e) * w k = F - 2 * e - v := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hs] at hm ⊢
    linarith
  have H (k) : 0 ≤ (ε k - e) * w k := mul_nonneg (sub_nonneg.mpr (hε k)) (hw k)
  have ht := Finset.sum_nonneg (s := Finset.univ) fun k _ => H k
  rw [bal] at ht
  refine ⟨by linarith, fun hf k hk => ?_⟩
  have hz : ∑ k, (ε k - e) * w k = 0 := by rw [bal]; linarith
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => H k).mp hz k
    (Finset.mem_univ _))).resolve_left (sub_ne_zero.mpr hk)

private lemma outer_zero_of_trace {v : Fin M → ℂ}
    (hv : (vecMulVec v (star v)).trace.re = 0) (i : Fin M) : v i = 0 := by
  have H := posSemidef_vecMulVec_self_star v
  have hw := H.trace_eq_zero_iff.mp (Complex.ext hv (Complex.nonneg_iff.mp H.trace_nonneg).2.symm)
  have hii := congrFun (congrFun hw i) i
  change v i * star (v i) = 0 at hii
  simpa using hii

private lemma hole_expansion {H : FockOp M} (hH : H.IsHermitian) {N : ℕ} {φ : Fock M}
    (hn : IsNState N φ) (i : Fin M) :
    ∑ k, holeVec hH N φ k i • sectorBasis hH (fun s => s.card + 1 = N) k = annOp i φ := by
  unfold holeVec
  apply sum_sectorBasis
  exact fun s hs => annOp_apply_eq_zero (fun t ht => isNState_apply_eq_zero hn ht) i hs

private lemma support_of_expansion {κ : Type*} [Fintype κ] {H : FockOp M} {e : ℝ}
    (b : κ → Fock M) (ε : κ → ℝ) (v : κ → Fin M → ℂ) (u : Fin M → Fock M)
    (hb : ∀ k, IsNState 1 (b k)) (he : ∀ k, toFockCLM H (b k) = (ε k : ℂ) • b k)
    (hmin : ∀ ψ, IsNState 1 ψ → e ≤ (inner ℂ ψ (toFockCLM H ψ)).re)
    {S : Submodule ℂ (Fock M)} (hS : ∀ ψ, IsNGround H 1 ψ e → ψ ∈ S)
    (hexp : ∀ i, ∑ k, v k i • b k = u i)
    (hz : ∀ k, ε k ≠ e → (vecMulVec (v k) (star (v k))).trace.re = 0) :
    ∀ i, u i ∈ S := by
  intro i
  rw [← hexp]
  apply Submodule.sum_mem
  intro k _
  by_cases hk : ε k = e
  · exact S.smul_mem _ (hS _ ⟨hb k, hk ▸ he k, hmin⟩)
  · rw [outer_zero_of_trace (hz k hk), zero_smul]
    exact S.zero_mem

private noncomputable abbrev removalTrace {H : FockOp M} (hH : H.IsHermitian) (φ : Fock M)
    (k : {s : Finset (Fin M) // s.card + 1 = 2}) :=
  (vecMulVec (holeVec hH 2 φ k) (star (holeVec hH 2 φ k))).trace

private lemma trace_mass_aux {κ : Type*} [Fintype κ] (W : κ → Matrix (Fin M) (Fin M) ℂ)
    (A : Matrix (Fin M) (Fin M) ℂ) (hs : ∑ k, W k = Aᵀ) (ht : A.trace = 2) :
    ∑ k, (W k).trace.re = 2 := by
  rw [← Complex.re_sum, ← trace_sum, hs, trace_transpose, ht, Complex.re_ofNat]

private lemma trace_mass {H : FockOp M} (hH : H.IsHermitian) {φ : Fock M} (hn : IsNState 2 φ) :
    ∑ k, (removalTrace hH φ k).re = 2 :=
  trace_mass_aux (fun k => vecMulVec (holeVec hH 2 φ k) (star (holeVec hH 2 φ k)))
    (rdm1 φ) (sum_hole_weight hn) (trace_rdm1 hn)

private lemma trace_energy (hH : (ham h V).IsHermitian) {φ : Fock M} {F : ℝ} (hn : IsNState 2 φ)
    (he : toFockCLM (ham h V) φ = (F : ℂ) • φ) :
    ∑ k, (F - sectorEnergy hH (fun s => s.card + 1 = 2) k) * (removalTrace hH φ k).re =
      F + (expectL φ (twoBody V)).re := by
  have hF : expectL φ (ham h V) = (F : ℂ) := by
    rw [expectL_apply, he, inner_smul_right, inner_self_eq_norm_sq_to_K, hn.1]
    simp
  have H := removal_energy_sum h V hH hn he
  rw [← add_assoc, ← ham, map_add, hF] at H
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, Complex.ofReal_re, removalTrace] using congrArg Complex.re H

/-- Annihilating either particle of a pair at threshold gives a vector in the ground
space. The variational inequality and the spanning hypothesis concern only normalized
one-particle states, as in `IsVRepGreenEqBy`. -/
theorem pair_threshold (hH : (ham h V).IsHermitian) (hV : PositiveOnPairs V)
    {e : ℝ} (hmin : ∀ ψ, IsNState 1 ψ → e ≤ (inner ℂ ψ (toFockCLM (ham h V) ψ)).re)
    {S : Submodule ℂ (Fock M)} (hS : ∀ ψ, IsNGround (ham h V) 1 ψ e → ψ ∈ S)
    {φ : Fock M} {F : ℝ} (hn : IsNState 2 φ)
    (he : toFockCLM (ham h V) φ = (F : ℂ) • φ) :
    2 * e ≤ F ∧ (F = 2 * e → ∀ i, annOp i φ ∈ S) := by
  let ε := sectorEnergy hH (fun s => s.card + 1 = 2)
  let b := sectorBasis hH (fun s => s.card + 1 = 2)
  let W (k) := vecMulVec (holeVec hH 2 φ k) (star (holeVec hH 2 φ k))
  have hW (k) : (W k).PosSemidef := posSemidef_vecMulVec_self_star _
  have hb (k) : IsNState 1 (b k) := isNState_of_support (norm_sectorBasis hH k)
    fun s hs => sectorBasis_apply_eq_zero hH k (by omega)
  have heig (k) : toFockCLM (ham h V) (b k) = (ε k : ℂ) • b k :=
    toFockCLM_sectorBasis hH (blk_card_succ (isNumConserving_ham h V) 2) k
  have hε (k) : e ≤ ε k := by
    have H := hmin _ (hb k)
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, (hb k).1] at H
    simpa using H
  obtain ⟨hFge, hzero⟩ := balance_threshold ε (fun k => (W k).trace.re) (hV φ hn)
    (fun k => (Complex.nonneg_iff.mp (hW k).trace_nonneg).1) hε (trace_mass hH hn)
    (trace_energy hH hn he)
  exact ⟨hFge, fun hEq => support_of_expansion b ε (holeVec hH 2 φ) (fun i => annOp i φ)
    hb heig hmin hS (hole_expansion hH hn) (hzero hEq)⟩

end QM.Green
