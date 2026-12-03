/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Preorder.Finite

/-!
# Reduced words for finite permutations

## Main results

* `Equiv.Perm.exists_isReducedWord` produces an expression by adjacent swaps of inversion length.
-/

namespace Equiv.Perm

/-- An adjacent pair of indices in an alphabet of size `r`. -/
abbrev AdjacentPair (r : ℕ) := {ij : Fin r × Fin r // ij.1.val + 1 = ij.2.val}

/-- Number of inversions of a permutation. -/
def inversionCount {r : ℕ} (v : Equiv.Perm (Fin r)) : ℕ :=
  (Finset.univ.filter fun ij : Fin r × Fin r => ij.1 < ij.2 ∧ v ij.2 < v ij.1).card

/-- A shortest expression for `v` as a product of adjacent transpositions. -/
def IsReducedWord {r : ℕ} (word : List (AdjacentPair r)) (v : Equiv.Perm (Fin r)) : Prop :=
  (word.map fun t => Equiv.swap t.val.1 t.val.2).prod = v ∧ word.length = inversionCount v

private lemma swap_adjacent_lt_iff {r : ℕ} (i j x y : Fin r) (hadj : i.val + 1 = j.val) :
    Equiv.swap i j x < Equiv.swap i j y ↔
      (x = j ∧ y = i) ∨ (x < y ∧ ¬ (x = i ∧ y = j)) := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

/-- Swapping adjacent values whose preimages are inverted removes exactly one inversion. -/
private lemma inversionCount_swap_of_lt {r : ℕ} (v : Equiv.Perm (Fin r))
    (t : AdjacentPair r) (ht : v.symm t.val.2 < v.symm t.val.1) :
    inversionCount (Equiv.swap t.val.1 t.val.2 * v) + 1 = inversionCount v := by
  let i := t.val.1
  let j := t.val.2
  have hadj : i.val + 1 = j.val := t.property
  have hlt : i < j := by change i.val < j.val; omega
  let inv (u : Equiv.Perm (Fin r)) :=
    Finset.univ.filter fun p : Fin r × Fin r => p.1 < p.2 ∧ u p.2 < u p.1
  let p := (v.symm j, v.symm i)
  change v.symm j < v.symm i at ht
  have hp : p ∈ inv v := by simp [inv, p, ht, hlt]
  have he : inv (Equiv.swap i j * v) = (inv v).erase p := by
    ext ⟨k, l⟩
    have hm (u : Equiv.Perm (Fin r)) : (k, l) ∈ inv u ↔ k < l ∧ u l < u k := by simp [inv]
    rw [hm, Finset.mem_erase, hm]
    change _ ↔ (k, l) ≠ (v.symm j, v.symm i) ∧ _
    have hne : (k, l) ≠ (v.symm j, v.symm i) ↔ ¬ (v k = j ∧ v l = i) := by
      apply not_congr
      constructor
      · intro he
        exact ⟨v.eq_symm_apply.mp (congrArg Prod.fst he), v.eq_symm_apply.mp (congrArg Prod.snd he)⟩
      · rintro ⟨hk, hl⟩
        exact Prod.ext (v.eq_symm_apply.mpr hk) (v.eq_symm_apply.mpr hl)
    rw [hne]
    simp only [Equiv.Perm.mul_apply]
    rw [swap_adjacent_lt_iff i j _ _ hadj]
    by_cases hkl : k < l
    · simp only [hkl, true_and]
      have hbad : ¬ (v k = i ∧ v l = j) := by
        rintro ⟨hk, hl⟩
        have h1 := (v.eq_symm_apply).mpr hk
        have h2 := (v.eq_symm_apply).mpr hl
        exact (not_lt_of_ge ht.le) (h1 ▸ h2 ▸ hkl)
      tauto
    · simp [hkl]
  change (inv (Equiv.swap i j * v)).card + 1 = (inv v).card
  rw [he, Finset.card_erase_add_one hp]

/-- Every permutation has an adjacent-swap expression of its inversion length. This
ensures quantification over reduced words tests every permutation, also in ranks zero and one. -/
theorem exists_isReducedWord {r : ℕ} (v : Equiv.Perm (Fin r)) :
    ∃ word, IsReducedWord word v := by
  classical
  generalize hm : inversionCount v = m
  induction m using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    by_cases hv : v = 1
    · subst v
      have hfalse (p : Fin r × Fin r) : ¬ (p.1 < p.2 ∧ p.2 < p.1) :=
        fun h => (lt_asymm h.1) h.2
      exact ⟨[], by simp [IsReducedWord, inversionCount, hfalse]⟩
    have hdes : ∃ t : AdjacentPair r, v.symm t.val.2 < v.symm t.val.1 := by
      cases r with
      | zero => exact (hv (Subsingleton.elim _ _)).elim
      | succ r =>
        by_contra! h
        have hm : StrictMono v.symm := Fin.strictMono_iff_lt_succ.mpr fun k =>
          lt_of_le_of_ne (h ⟨(k.castSucc, k.succ), rfl⟩)
            (fun he => (Fin.castSucc_lt_succ (i := k)).ne (v.symm.injective he))
        exact hv (Equiv.ext fun k => by simpa using (hm.apply_eq (x := v k)).symm)
    obtain ⟨t, ht⟩ := hdes
    let u := Equiv.swap t.val.1 t.val.2 * v
    have hlen : inversionCount u + 1 = inversionCount v := inversionCount_swap_of_lt v t ht
    obtain ⟨word, hprod, hword⟩ := ih (inversionCount u) (by omega) u rfl
    refine ⟨t :: word, ?_, ?_⟩
    · simp [hprod, u, ← mul_assoc]
    · simpa [hword] using hlen

end Equiv.Perm
