/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Exchange.Selection

/-!
# Spin algebra of a virtual doublon and hole

Anticommuting the two annihilators in a pair of hops separates
the direct and spin-exchange terms. The singly occupied sector
then leaves twice the singlet projector on the bond.

## Main results

* `return_operator` expands the reversed hops on full Fock space.
* `bond_action` identifies the result on a singly occupied state.
-/

namespace QM.ManyBody.Exchange

noncomputable section
open Matrix Finset
open scoped InnerProductSpace

variable {M : ℕ}

def raising (i : Fin M) : Op M := cre (upM i) * ann (dnM i)
def lowering (i : Fin M) : Op M := cre (dnM i) * ann (upM i)
def zSpin (i : Fin M) : Op M := (1/2 : ℂ) • (num (upM i) - num (dnM i))

def scalarSpin (i j : Fin M) : Op M :=
  zSpin i * zSpin j +
    (1/2 : ℂ) • (raising i * lowering j + lowering i * raising j)

def singlet (i j : Fin M) : Op M := (1/4 : ℂ) • 1 - scalarSpin i j

private lemma reorder {K : ℕ} (a b c d : Fin K) (hd : d ≠ c) :
    (cre a * ann b) * (cre c * ann d) =
      (if b = c then cre a * ann d else 0) - (cre a * ann d) * (cre c * ann b) := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc (cre a * ann d),cre_ann_mul_cre,cre_ann_mul_cre,
    ite_eq_right hd,zero_add,add_mul]
  have he : cre c * (cre a * ann b) * ann d = -(cre c * (cre a * ann d) * ann b) := by
    simp only [Matrix.mul_assoc]
    rw [ann_mul_ann_eq b d,mul_neg,mul_neg]
  rw [he]
  split_ifs <;> simp [sub_eq_add_neg]

theorem return_operator {i j : Fin M} (h : i ≠ j) :
    transfer i j * transfer j i =
      charge i - (1/2 : ℂ) • (charge i * charge j) - (2 : ℂ) • scalarSpin i j := by
  have hu : upM i ≠ upM j := upM_injective.ne h
  have hd : dnM i ≠ dnM j := dnM_injective.ne h
  rw [transfer,transfer,add_mul,mul_add,mul_add,
    reorder _ _ _ _ hu,reorder _ _ _ _ hd,reorder _ _ _ _ hu,reorder _ _ _ _ hd]
  simp only [ite_true,ite_eq_right (upM_ne_dnM j j),ite_eq_right (upM_ne_dnM j j).symm,
    scalarSpin,zSpin,raising,lowering,charge,num,smul_mul_assoc,mul_smul_comm,
    sub_mul,mul_sub,add_mul,mul_add]
  module

theorem bond_action {i j : Fin M} (h : i ≠ j) {p : State M} (hp : Single p) :
    toFockCLM (transfer i j * transfer j i) p =
      toFockCLM ((2 : ℂ) • singlet i j) p := by
  rw [return_operator h,singlet,map_sub,map_sub,map_smul,map_smul,map_smul,
    map_sub,map_smul,map_one]
  simp only [_root_.sub_apply,_root_.smul_apply,apply_prod,hp i,hp j,
    _root_.one_apply_eq_self]
  module

end

end QM.ManyBody.Exchange
