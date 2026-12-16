/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Current.Bonds
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Testing the ground form on a segment of the ring

The indicator of a proper nonempty segment has energy
equal to the sum of the two boundary weights. No
translation invariance of the Hamiltonian is needed.

## Main results

* `cut` computes the form on a segment.
* `positive_pair` excludes two nonpositive edges at a simple ground state.
-/

namespace DFT.Lattice.Bridge.Current

noncomputable section
open Matrix
open scoped ComplexConjugate

namespace Ring

variable {n : ℕ} {K G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}

def Sparse (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Prop :=
  ∀ i j, i ≠ j → j ≠ finRotate _ i → i ≠ finRotate _ j → K i j = 0

def realBond (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i : Fin (n + 1)) :=
  -(K i (finRotate _ i)).re

variable {p q : Fin (n + 1)}

def segment (p q i : Fin (n + 1)) : ℂ :=
  if p.val < i.val ∧ i.val ≤ q.val then 1 else 0

private lemma leaves (hp : p < q) (i : Fin (n + 1)) :
    p.val < i.val ∧ i.val ≤ q.val ∧
      ¬ (p.val < (finRotate _ i).val ∧ (finRotate _ i).val ≤ q.val) ↔ i = q := by
  rw [coe_finRotate]
  split <;> simp only [Fin.ext_iff, Fin.val_last, Fin.lt_def] at * <;> omega

private lemma enters (hp : p < q) (i : Fin (n + 1)) :
    p.val < (finRotate _ i).val ∧ (finRotate _ i).val ≤ q.val ∧
      ¬ (p.val < i.val ∧ i.val ≤ q.val) ↔ i = p := by
  rw [coe_finRotate]
  split <;> simp only [Fin.ext_iff, Fin.val_last, Fin.lt_def] at * <;> omega

private lemma separate (hn : 2 ≤ n) (hp : p < q) :
    ¬ (q = finRotate _ p ∧ finRotate _ q = p) := by
  rintro ⟨h₁,h₂⟩
  have hh := congrArg Fin.val h₁
  have hk := congrArg Fin.val h₂
  rw [coe_finRotate] at hh hk
  split at hh <;> split at hk <;>
    simp only [Fin.ext_iff, Fin.val_last, Fin.lt_def] at * <;> omega

private lemma crossing (hn : 2 ≤ n) (hp : p < q) (hs : Sparse K) (i j : Fin (n + 1)) :
    conj (segment p q i) * K i j * (segment p q j - segment p q i) =
      (if i = q then if j = finRotate _ q then -K q (finRotate _ q) else 0 else 0) +
      (if i = finRotate _ p then if j = p then -K (finRotate _ p) p else 0 else 0) := by
  by_cases h : i = q ∧ j = finRotate _ q
  · obtain ⟨rfl,rfl⟩ := h
    obtain ⟨h₁,h₂,h₃⟩ := (leaves hp i).mpr rfl
    have hh := separate hn hp
    by_cases he : i = finRotate _ p
    · have hne : finRotate _ i ≠ p := fun h => hh ⟨he,h⟩
      simp only [segment, ite_eq_left (And.intro h₁ h₂), ite_eq_right h₃, hne]; simp
    simp only [segment, ite_eq_left (And.intro h₁ h₂), ite_eq_right h₃, he]; simp
  by_cases g : i = finRotate _ p ∧ j = p
  · obtain ⟨rfl,rfl⟩ := g
    obtain ⟨h₁,h₂,h₃⟩ := (enters hp j).mpr rfl
    by_cases he : finRotate _ j = q
    · have hne : j ≠ finRotate _ q := fun he' => h ⟨he, he'⟩
      simp only [segment, ite_eq_left (And.intro h₁ h₂), ite_eq_right h₃, hne]; simp
    simp only [segment, ite_eq_left (And.intro h₁ h₂), ite_eq_right h₃, he]; simp
  have h₁ : (if i = q then if j = finRotate _ q then -K q (finRotate _ q) else 0 else 0) = 0 :=
    by split_ifs <;> tauto
  have h₂ : (if i = finRotate _ p then if j = p then -K (finRotate _ p) p else 0 else 0) = 0 :=
    by split_ifs <;> tauto
  rw [h₁, h₂, zero_add]
  by_cases hi : p.val < i.val ∧ i.val ≤ q.val
  swap
  · simp only [segment, ite_eq_right hi, map_zero, zero_mul]
  by_cases hj : p.val < j.val ∧ j.val ≤ q.val
  · simp only [segment, ite_eq_left hi, ite_eq_left hj, sub_self, mul_zero]
  have he : i ≠ j := by rintro rfl; contradiction
  have hf : j ≠ finRotate _ i := by
    rintro rfl
    exact h ⟨(leaves hp i).mp ⟨hi.1,hi.2,hj⟩, by
      rw [(leaves hp i).mp ⟨hi.1,hi.2,hj⟩]⟩
  have hg : i ≠ finRotate _ j := by
    rintro rfl
    have ht := (enters hp j).mp ⟨hi.1,hi.2,hj⟩
    exact g ⟨by rw [ht],ht⟩
  rw [hs i j he hf hg, mul_zero, zero_mul]

lemma cut (hn : 2 ≤ n) (hp : p < q) (hs : Sparse K) (hv : Valid K) :
    form K (segment p q) = realBond K p + realBond K q := by
  let v := segment p q
  have he (i : Fin (n + 1)) :
      star (v i) * (K *ᵥ v) i = ∑ j, conj (v i) * K i j * (v j - v i) := by
    have hz : ∑ j, K i j = 0 := by
      simpa [mulVec, dotProduct] using congrFun hv.2.1 i
    simp only [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, mul_assoc, ← Finset.mul_sum, hz, zero_mul, mul_zero,
      sub_zero, starRingEnd_apply]
  have hc : star v ⬝ᵥ K *ᵥ v = -K q (finRotate _ q) + -K (finRotate _ p) p := by
    simp only [dotProduct, Pi.star_apply, he]
    simp only [v, crossing hn hp hs, Finset.sum_add_distrib, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    simp
  have hh : (K (finRotate _ p) p).re = (K p (finRotate _ p)).re := by
    simpa using congrArg Complex.re (hv.1.apply p (finRotate _ p))
  change (star v ⬝ᵥ K *ᵥ v).re = _
  rw [hc, Complex.add_re, Complex.neg_re, Complex.neg_re, hh, add_comm]
  rfl

theorem positive_pair (hn : 2 ≤ n) (hs : Sparse K) (hv : Valid K) (hp : p ≠ q) :
    0 < realBond K p + realBond K q := by
  have hh {i j : Fin (n + 1)} (h : i < j) : 0 < realBond K i + realBond K j := by
    rw [← cut hn h hs hv]
    apply hv.2.2
    rintro ⟨z,hz⟩
    have he := (hz i).trans (hz j).symm
    simp [segment, h] at he
  rcases hp.lt_or_gt with h|h
  · exact hh h
  rw [add_comm]
  exact hh h

end Ring

end

end DFT.Lattice.Bridge.Current
