/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Pairs of indices in `Fin N` and relabellings

Combinatorial facts about `Fin N` and its permutations, used in the momentum-space proof of
Theorem 2.6 of arXiv:2611.22942 (`DFT/Continuum/Torus/TimeDependent/Density`) to move a particle pair `(j, k)` to
`(0, 1)`; the names keep the namespace `DFT.Continuum.Torus.TDDFT` until upstreamed.

## Main results

* `ne_exists_perm`: a permutation sending `j ↦ 0`, `k ↦ 1` for `j ≠ k`.
* `fb_sum_pairs_perm`: a sum over pairs `j < k` of a symmetric function is invariant under
  relabelling.
* `qb_eq_one_of_one_eq_zero`, `ne_one_ne_zero_of_lt`: `1 = 0` in `Fin N` only for `N = 1`.
-/

namespace DFT.Continuum.Torus.TDDFT

variable {D N : ℕ}

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- A double sum over ordered pairs `σ j < σ k` of a symmetric summand does not depend on `σ`. -/
theorem fb_sum_pairs_perm (σ : Equiv.Perm (Fin N)) (G : Fin N → Fin N → ℂ)
    (hG : ∀ j k, j ≠ k → G j k = G k j) :
    ∑ j, ∑ k, (if σ j < σ k then G j k else 0) = ∑ j, ∑ k, (if j < k then G j k else 0) := by
  have hsplit : ∀ j k, (if σ j < σ k then G j k else 0)
      = (if j < k then (if σ j < σ k then G j k else 0) else 0)
        + (if k < j then (if σ j < σ k then G j k else 0) else 0) := by
    intro j k
    rcases lt_trichotomy j k with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp
    · simp [h, h.not_gt]
  have h2 : ∑ j, ∑ k, (if k < j then (if σ j < σ k then G j k else 0) else 0)
      = ∑ j, ∑ k, (if j < k then (if σ k < σ j then G j k else 0) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h1 h3
    · exact hG k j (ne_of_lt h1).symm
    · rfl
    · rfl
  calc ∑ j, ∑ k, (if σ j < σ k then G j k else 0)
      = ∑ j, ∑ k, ((if j < k then (if σ j < σ k then G j k else 0) else 0)
          + (if k < j then (if σ j < σ k then G j k else 0) else 0)) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hsplit j k
    _ = ∑ j, ∑ k, (if j < k then (if σ j < σ k then G j k else 0) else 0)
          + ∑ j, ∑ k, (if k < j then (if σ j < σ k then G j k else 0) else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ j, ∑ k, (if j < k then (if σ j < σ k then G j k else 0) else 0)
          + ∑ j, ∑ k, (if j < k then (if σ k < σ j then G j k else 0) else 0) := by rw [h2]
    _ = ∑ j, ∑ k, ((if j < k then (if σ j < σ k then G j k else 0) else 0)
          + (if j < k then (if σ k < σ j then G j k else 0) else 0)) := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ j, ∑ k, (if j < k then G j k else 0) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        by_cases hjk : j < k
        · have hne : σ j ≠ σ k := fun h => (ne_of_lt hjk) (σ.injective h)
          rcases lt_or_gt_of_ne hne with h | h
          · simp [hjk, h, h.not_gt]
          · simp [hjk, h, h.not_gt]
        · simp [hjk]

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

variable [NeZero N]

theorem fb_sum_pos_const (c : ℂ) :
    ∑ k : Fin N, (if 0 < k then c else 0) = ((N : ℂ) - 1) * c := by
  have h : ∀ k : Fin N, (if 0 < k then c else 0) = c - (if k = 0 then c else 0) := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk, Fin.pos_iff_ne_zero.mpr hk]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

variable [NeZero N]

/-- A relabelling sending `j ↦ 0`, `k ↦ 1`. -/
theorem ne_exists_perm {j k : Fin N} (hjk : j ≠ k) (h01 : (1 : Fin N) ≠ 0) :
    ∃ π : Equiv.Perm (Fin N), π j = 0 ∧ π k = 1 := by
  set k' := Equiv.swap j 0 k with hk'def
  have hk' : k' ≠ 0 := by
    intro h
    apply hjk
    exact ((Equiv.swap j 0).injective (h.trans (Equiv.swap_apply_left j 0).symm)).symm
  refine ⟨(Equiv.swap j 0).trans (Equiv.swap k' 1), ?_, ?_⟩
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hk') (Ne.symm h01)
  · simp only [Equiv.trans_apply, ← hk'def, Equiv.swap_apply_left]

end

section

open Filter Set Topology Complex
open scoped ComplexConjugate

variable [NeZero N]

/-- `N = 1` when `1 = 0` in `Fin N`. -/
theorem qb_eq_one_of_one_eq_zero (h : (1 : Fin N) = 0) : N = 1 := by
  have h' := congrArg Fin.val h
  rw [Fin.val_one', Fin.val_zero] at h'
  exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mod_eq_zero h')

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

variable [NeZero N]

/-- A pair `j < k` exists only for `N ≥ 2`. -/
theorem ne_one_ne_zero_of_lt {j k : Fin N} (h : j < k) : (1 : Fin N) ≠ 0 := by
  intro h1
  have hN := qb_eq_one_of_one_eq_zero h1
  have h2 := Fin.lt_def.mp h
  have h3 := k.isLt
  omega

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- The sign `ε_σ` of an (anti)symmetric state satisfies `conj ε · ε = 1`. -/
theorem rg_conj_sign_mul (fermionic : Bool) (σ : Equiv.Perm (Fin N)) :
    conj (if fermionic then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1)
      * (if fermionic then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1) = 1 := by
  split_ifs
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · simp

end

end DFT.Continuum.Torus.TDDFT
