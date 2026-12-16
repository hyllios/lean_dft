/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.KohnSham.FractionalNumber

/-!
# A supporting line for the lower hull of a finite point set

The number coordinate may repeat and it need not be consecutive.
Choose the largest left secant or, when none exists, the smallest
right secant. This includes both endpoints without a limiting argument.

## Main results

* `support` constructs a slope at any attained minimum.
* `average_le` applies a supporting line to any mixture.
-/

namespace DFT.Lattice.KohnSham.Transfer

noncomputable section
open Finset

variable {ι : Type*} [Fintype ι] {M N : ℕ} {a b μ ν e : ℝ}

def Costs (n E : ι → ℝ) (ν : ℝ) :=
  {e | ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    ∑ i, p i * n i = ν ∧ ∑ i, p i * E i = e}

def Tilt (n E : ι → ℝ) (ν e μ : ℝ) :=
  ∀ i, e + μ * (n i - ν) ≤ E i

variable {n E : ι → ℝ}

theorem average_le (hh : Tilt n E ν e μ) (ha : b ∈ Costs n E a) :
    e + μ * (a - ν) ≤ b := by
  obtain ⟨p,hp,hs,rfl,rfl⟩ := ha
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hh i) (hp i))
  simp_rw [show ∀ i, p i * (e + μ * (n i - ν)) =
      p i * e + μ * (p i * n i) - p i * (μ * ν) by intro i; ring,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,hs] at he
  linarith

lemma pair (n E : ι → ℝ) (i j : ι) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1) :
    a * E i + b * E j ∈ Costs n E (a * n i + b * n j) := by
  classical
  let p := fun k => (if i = k then a else 0) + (if j = k then b else 0)
  have he (f : ι → ℝ) : ∑ k, p k * f k = a * f i + b * f j := by
    simp [p,add_mul,Finset.sum_add_distrib,ite_mul]
  exact ⟨p,fun k => add_nonneg (by split_ifs <;> linarith)
    (by split_ifs <;> linarith),by simpa [hs] using he (fun _ => 1),he _,he _⟩

lemma secants (hm : IsLeast (Costs n E ν) e) {i j : ι} (hi : n i < ν) (hj : ν < n j) :
    (E i - e) / (n i - ν) ≤ (E j - e) / (n j - ν) := by
  have hd := sub_pos.mpr (hi.trans hj)
  have he := pair n E i j (div_nonneg (sub_pos.mpr hj).le hd.le)
    (div_nonneg (sub_pos.mpr hi).le hd.le) (by rw [← add_div]; field_simp; ring)
  rw [show (n j - ν) / (n j - n i) * n i + (ν - n i) / (n j - n i) * n j = ν by
    field_simp; ring] at he
  have hh := hm.2 he
  rw [div_le_iff_of_neg (sub_neg.mpr hi)]
  field_simp at hh ⊢
  linarith

lemma coincident (hm : IsLeast (Costs n E ν) e) {i : ι} (hi : n i = ν) : e ≤ E i := by
  have hh := pair n E i i zero_le_one le_rfl (add_zero 1)
  simp only [one_mul,zero_mul,add_zero,hi] at hh
  exact hm.2 hh

theorem support (hm : IsLeast (Costs n E ν) e) : ∃ μ, Tilt n E ν e μ := by
  classical
  let L := Finset.univ.filter fun i => n i < ν
  let R := Finset.univ.filter fun i => ν < n i
  let s := fun i => (E i - e) / (n i - ν)
  by_cases hl : L.Nonempty
  · obtain ⟨i,hi,hh⟩ := L.exists_max_image s hl
    refine ⟨s i,fun j => ?_⟩
    rcases lt_trichotomy (n j) ν with hj|hj|hj
    · have ha := (div_le_iff_of_neg (sub_neg.mpr hj)).mp (hh j (by simp [L,hj]))
      linarith
    · simpa [hj] using coincident hm hj
    have ha := (le_div_iff₀ (sub_pos.mpr hj)).mp
      (secants hm (show n i < ν by simpa [L] using hi) hj)
    unfold s
    linarith
  have ht (i : ι) : ν ≤ n i := le_of_not_gt fun h => hl ⟨i,by simp [L,h]⟩
  by_cases hr : R.Nonempty
  · obtain ⟨i,_,hh⟩ := R.exists_min_image s hr
    refine ⟨s i,fun j => ?_⟩
    rcases (ht j).eq_or_lt with hj|hj
    · simpa [← hj] using coincident hm hj.symm
    have ha := (le_div_iff₀ (sub_pos.mpr hj)).mp (hh j (by simp [R,hj]))
    linarith
  refine ⟨0,fun j => ?_⟩
  have hj : n j = ν := le_antisymm (le_of_not_gt fun h => hr ⟨j,by simp [R,h]⟩) (ht j)
  simpa using coincident hm hj

end

end DFT.Lattice.KohnSham.Transfer
