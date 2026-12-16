/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Exchange.Selection

/-!
# Energy of a single virtual transfer

The local doublon projector is N(N-1)/2. After one hop only
the receiving site has N = 2. Thus the entire image of the
singly occupied space under hopping lies at cost one.

## Main results

* `cost_zero` annihilates singly occupied states.
* `cost_one` computes the doublon count after hopping.
-/

namespace QM.ManyBody.Exchange

noncomputable section
open Matrix Finset
open scoped InnerProductSpace

variable {M : ℕ}

def act (p : State M) : Op M →ₗ[ℂ] State M where
  toFun T := toFockCLM T p
  map_add' T S := by rw [map_add,_root_.add_apply]
  map_smul' c T := by rw [map_smul,_root_.smul_apply]; rfl

lemma act_eq (p : State M) (X : Op M) : act p X = toFockCLM X p := rfl

lemma local_cost (x : Fin M) :
    num (upM x)*num (dnM x) = (1/2 : ℂ) • (charge x * charge x - charge x) := by
  rw [charge,add_mul,mul_add,mul_add,num_mul_num,num_mul_num,(commute_num (dnM x) _).eq]
  module

lemma cost_eigen {p : State M} (x : Fin M) {c : ℂ}
    (hx : toFockCLM (charge x) p = c • p) :
    act p (num (upM x)*num (dnM x)) = ((c*c-c)/2) • p := by
  rw [local_cost,map_smul,map_sub,act_eq,act_eq,apply_prod,hx,map_smul,hx,smul_smul]
  module

variable {p : State M}

theorem cost_zero (hp : Single p) : toFockCLM doublons p = 0 := by
  change act p doublons = 0
  rw [doublons,map_sum]
  refine sum_eq_zero fun x _ => ?_
  rw [cost_eigen x (c := 1) (by rw [hp x,one_smul])]
  simp

lemma after_transfer (hp : Single p) (x i j : Fin M) :
    toFockCLM (charge x) (toFockCLM (transfer i j) p) =
      (1+(gain x i j : ℂ)) • toFockCLM (transfer i j) p := by
  have he := transfer_charge x i j
  unfold Changes at he
  have hh := congrArg (act p) he
  rw [map_sub,map_smul,act_eq,act_eq,act_eq,apply_prod,apply_prod,hp x] at hh
  rw [add_smul,one_smul]
  exact eq_add_of_sub_eq' hh

lemma transferred_cost (hp : Single p) {i j : Fin M} (h : i ≠ j) :
    toFockCLM doublons (toFockCLM (transfer i j) p) = toFockCLM (transfer i j) p := by
  change act _ doublons = _
  rw [doublons,map_sum,sum_eq_single i]
  · rw [cost_eigen i (after_transfer hp i i j)]
    norm_num [gain,h]
  · intro x _ hx
    rw [cost_eigen x (after_transfer hp x i j)]
    by_cases hj : x = j <;> norm_num [gain,hx,hj,h.symm]
  · simp

lemma hopping_sum (t : Bonds M) (p : State M) :
    toFockCLM (kinetic t) p = ∑ i, ∑ j, (t i j : ℂ) • toFockCLM (transfer i j) p := by
  change act p (kinetic t) = _
  simp only [kinetic,map_sum,map_smul,act_eq]

theorem cost_one (hp : Single p) {t : Bonds M} (h0 : ∀ i, t i i = 0) :
    toFockCLM doublons (toFockCLM (kinetic t) p) = toFockCLM (kinetic t) p := by
  rw [hopping_sum]
  simp only [map_sum,map_smul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j
    simp [h0]
  · rw [transferred_cost hp h]

end

end QM.ManyBody.Exchange
