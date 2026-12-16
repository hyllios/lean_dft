/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.KohnSham.Transfer.Support

/-!
# Disconnected fragments at fixed mean charges

The two marginal minima are simultaneously attainable by a
product distribution. A joint distribution with correlations
cannot improve either marginal energy.

## Main results

* `fixed` gives the minimum with both means prescribed.
* `relax` embeds any such competitor in the total-mean problem.
-/

namespace DFT.Lattice.KohnSham.Transfer

noncomputable section
open Finset

variable {ι : Type*} [Fintype ι] {M N : ℕ} {a b μ ν e : ℝ}

abbrev Sector (M : ℕ) := Fin (M + 1)
abbrev Data (M : ℕ) := Sector M → ℝ

def num (i : Sector M) : ℝ := i.val
def count (k : Sector M × Sector N) := num k.1 + num k.2
def sumE (A : Data M) (B : Data N) (k : Sector M × Sector N) := A k.1 + B k.2

def separate (A : Data M) (B : Data N) (a b : ℝ) :=
  {e | ∃ p : Sector M × Sector N → ℝ, (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧
    ∑ k, p k * num k.1 = a ∧ ∑ k, p k * num k.2 = b ∧ ∑ k, p k * sumE A B k = e}

variable {A : Data M} {B : Data N} {f : ℝ}

lemma fragment (A : Data M) (ha : a ∈ Set.Icc (0 : ℝ) M) :
    IsLeast (Costs num A a) (numberEnsembleEnergy A a) := by
  obtain ⟨_,_,_,_,_,hm,_⟩ := exists_two_sector_minimizer A ha
  rw [numberEnsembleEnergy,hm.csInf_eq]
  exact hm

theorem relax (he : e ∈ separate A B a b) : e ∈ Costs count (sumE A B) (a+b) := by
  obtain ⟨p,hp,hs,rfl,rfl,rfl⟩ := he
  exact ⟨p,hp,hs,by simp [count,mul_add,sum_add_distrib],rfl⟩

lemma product (he : e ∈ Costs num A a) (hf : f ∈ Costs num B b) :
    e + f ∈ separate A B a b := by
  obtain ⟨p,hp,hs,rfl,rfl⟩ := he
  obtain ⟨q,hq,ht,rfl,rfl⟩ := hf
  let r := fun k : Sector M × Sector N => p k.1 * q k.2
  have hl (g : Data M) : ∑ k, r k * g k.1 = ∑ i, p i * g i := by
    rw [Fintype.sum_prod_type]
    simp [r,mul_right_comm (p _) (q _),← mul_sum,ht]
  have hr (g : Data N) : ∑ k, r k * g k.2 = ∑ i, q i * g i := by
    rw [Fintype.sum_prod_type]
    simp [r,mul_assoc,← mul_sum,← sum_mul,hs]
  refine ⟨r,fun k => mul_nonneg (hp _) (hq _),?_,hl _,hr _,?_⟩
  · simpa [hs] using hl (fun _ => 1)
  simp only [sumE,mul_add,sum_add_distrib,hl,hr]

lemma independent_minimum (he : IsLeast (Costs num A a) e)
    (hf : IsLeast (Costs num B b) f) : IsLeast (separate A B a b) (e+f) := by
  obtain ⟨s,hs⟩ := support he
  obtain ⟨t,ht⟩ := support hf
  refine ⟨product he.1 hf.1,?_⟩
  rintro _ ⟨p,hp,hm,ha,hb,rfl⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) fun k =>
    fun _ => mul_le_mul_of_nonneg_left (add_le_add (hs k.1) (ht k.2)) (hp k)
  simp only [mul_add,mul_sub,mul_left_comm (p _) s,mul_left_comm (p _) t,
    sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,hm,ha,hb] at hh
  simp only [sumE,mul_add,sum_add_distrib]
  linarith

theorem fixed (A : Data M) (B : Data N) (ha : a ∈ Set.Icc (0 : ℝ) M)
    (hb : b ∈ Set.Icc (0 : ℝ) N) :
    IsLeast (separate A B a b) (numberEnsembleEnergy A a + numberEnsembleEnergy B b) :=
  independent_minimum (fragment A ha) (fragment B hb)

end

end DFT.Lattice.KohnSham.Transfer
