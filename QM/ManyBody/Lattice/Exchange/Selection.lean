/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Exchange.Hopping
import QM.ManyBody.Lattice.LiebAttractive

/-!
# Selection rules for virtual transfers

Local charge conservation forces a second hop to reverse the first.
For a bipartite graph the charge on one sublattice changes by one
in either direction, so a sequence of three hops cannot return.

## Main results

* `return_pair` identifies the surviving ordered bond.
* `no_triangle` kills the third-order contribution bond by bond.
-/

namespace QM.ManyBody.Exchange

noncomputable section
open Matrix Finset
open scoped InnerProductSpace

variable {M : ℕ}

def entry (q p : State M) : Op M →ₗ[ℂ] ℂ where
  toFun T := ⟪q, toFockCLM T p⟫_ℂ
  map_add' T S := by rw [map_add,_root_.add_apply,inner_add_right]
  map_smul' c T := by rw [map_smul,_root_.smul_apply,inner_smul_right]; rfl

lemma apply_prod (X Y : Op M) (p : State M) :
    toFockCLM (X*Y) p = toFockCLM X (toFockCLM Y p) := by rw [map_mul]; rfl

lemma entry_prod (X Y : Op M) (q p : State M) :
    entry q p (X*Y) = ⟪toFockCLM Xᴴ q, toFockCLM Y p⟫_ℂ := by
  change ⟪q, toFockCLM (X*Y) p⟫_ℂ = _
  rw [apply_prod,inner_toFockCLM_conjTranspose]

variable {q p : State M} {T : Op M} {d : Fin M → ℤ}

lemma balance (hq : Single q) (hp : Single p) (h : entry q p T ≠ 0)
    (hd : ∀ x, Changes (charge x) T (d x)) (x : Fin M) : d x = 0 := by
  have he := congrArg (entry q p) (show charge x*T-T*charge x = (d x : ℂ) • T from hd x)
  rw [map_sub,map_smul,entry_prod,(charge_hermitian x).eq,hq x] at he
  have hh : entry q p (T*charge x) = ⟪q,toFockCLM T p⟫_ℂ := by
    change ⟪q, toFockCLM (T*charge x) p⟫_ℂ = _
    rw [apply_prod,hp x]
  rw [hh,sub_self,smul_eq_mul] at he
  exact_mod_cast (mul_eq_zero.mp he.symm).resolve_right h

lemma no_single (hq : Single q) (hp : Single p) {i j : Fin M} (hij : i ≠ j) :
    entry q p (transfer i j) = 0 := by
  by_contra hn
  have hh := balance hq hp hn (fun x => transfer_charge x i j) i
  simp [gain,hij] at hh

theorem return_pair (hq : Single q) (hp : Single p) {i j k l : Fin M}
    (hij : i ≠ j) (h : entry q p (transfer i j * transfer k l) ≠ 0) : k = j ∧ l = i := by
  have hh := balance hq hp h
    (fun x => (transfer_charge x i j).product (transfer_charge x k l))
  have hi := hh i
  have hj := hh j
  simp only [gain,ite_true,hij,hij.symm,ite_false] at hi hj
  constructor
  · by_contra hn
    simp [Ne.symm hn] at hj
    split_ifs at hj <;> omega
  · by_contra hn
    simp [Ne.symm hn] at hi
    split_ifs at hi <;> omega

lemma sum_gain (A : Finset (Fin M)) (i j : Fin M) (h : i ∈ A ↔ j ∉ A) :
    ∑ x ∈ A, gain x i j = 1 ∨ ∑ x ∈ A, gain x i j = -1 := by
  by_cases hi : i ∈ A
  · left
    simp [gain,Finset.sum_sub_distrib,hi,h.mp hi]
  · have hj : j ∈ A := by tauto
    right
    simp [gain,Finset.sum_sub_distrib,hi,hj]

theorem no_triangle (hq : Single q) (hp : Single p) {A : Finset (Fin M)}
    {i j k l m n : Fin M} (hij : i ∈ A ↔ j ∉ A) (hkl : k ∈ A ↔ l ∉ A)
    (hmn : m ∈ A ↔ n ∉ A) :
    entry q p (transfer i j * (transfer k l * transfer m n)) = 0 := by
  by_contra hn
  have hh := balance hq hp hn fun x =>
    (transfer_charge x i j).product ((transfer_charge x k l).product (transfer_charge x m n))
  have he := Finset.sum_eq_zero (s := A) (fun x _ => hh x)
  simp only [Finset.sum_add_distrib] at he
  have hi := sum_gain A i j hij
  have hk := sum_gain A k l hkl
  have hm := sum_gain A m n hmn
  omega

end

end QM.ManyBody.Exchange
