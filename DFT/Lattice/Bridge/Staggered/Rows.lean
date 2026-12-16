/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Configurations
import DFT.Lattice.Bridge.PairingStability

/-!
# A dimer with opposite pair fields

The interaction is a product of the two centered site charges.
The constant shift places the bottom at zero for d at least one.

## Main results

* `paired_rows` and `split_rows` couple the even configurations.
* `single_rows` and `triple_rows` evaluate the odd configurations.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder

abbrev Vec := Config → ℂ
abbrev Op := FockOp 4

def drive := pairA + pairAᴴ - (pairB + pairBᴴ)
def interaction := (countA - 1) * (countB - 1)
def system (d : ℝ) : Op := hop + ((d : ℂ)^2 - 1) • interaction - (d : ℂ) • drive
def shifted (d : ℝ) := system d + ((d : ℂ)^2 + 1) • (1 : Op)

lemma shifted_hermitian (d : ℝ) : (shifted d).IsHermitian := by
  have hc : countB * countA = countA * countB := by
    apply Matrix.ext_of_mulVec_single
    intro i
    simp only [countA, countB, ← mulVec_mulVec, add_mulVec, mulVec_add, num_mulVec_single,
      mulVec_smul]
    module
  have ha : countAᴴ = countA := (num_isHermitian _).add (num_isHermitian _)
  have hb : countBᴴ = countB := (num_isHermitian _).add (num_isHermitian _)
  have hi : interactionᴴ = interaction := by
    simp only [interaction,conjTranspose_mul,conjTranspose_sub,conjTranspose_one,ha,hb,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,hc]
  simp [shifted,IsHermitian,system,hop_hermitian.eq,hi,drive,add_comm pairA,add_comm pairB]

private lemma adj_ann (i : Fin 4) : (ann i)ᴴ = cre i := conjTranspose_conjTranspose _

local macro "rows" : tactic => `(tactic|
  (simp only [shifted,system,interaction,drive,hop,countA,countB,pairA,pairB,add_mulVec,
     sub_mulVec,neg_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,num_mulVec,conjTranspose_add,
     conjTranspose_mul,adj_ann,← show ∀ k : Fin 4, ann k = (cre k)ᴴ from fun _ => rfl,
     Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,ann_mulVec,cre_mulVec]
   norm_num [jwSign,below,Finset.filter_insert,Finset.filter_singleton,Finset.erase_insert,
     Finset.erase_insert_of_ne,Finset.insert_comm]
   try rw [show ({3,0} : Config) = {0,3} by decide]
   try rw [show ({2,1} : Config) = {1,2} by decide]
   try rw [show ({0,2,3,1} : Config) = {0,1,2,3} by decide]
   try rw [show ({1,0} : Config) = {0,1} by decide]
   try rw [show ({2,3,0} : Config) = {0,2,3} by decide]
   try rw [show ({2,3,1} : Config) = {1,2,3} by decide]
   try rw [show ({0,3,2} : Config) = {0,2,3} by decide]
   try rw [show ({3,2} : Config) = {2,3} by decide]
   try rw [show ({2,0,3} : Config) = {0,2,3} by decide]
   repeat' apply And.intro
   all_goals ring))

variable (d : ℝ) (x : Vec)

theorem paired_rows :
    (shifted d *ᵥ x) ∅ = 2*d^2*x ∅ - d*(x {0,1}-x {2,3}) ∧
    (shifted d *ᵥ x) {2,3} = 2*x {2,3} + d*(x ∅-x {0,1,2,3}) - (x {0,3}-x {1,2}) ∧
    (shifted d *ᵥ x) {0,1} = 2*x {0,1} - d*(x ∅-x {0,1,2,3}) - (x {0,3}-x {1,2}) ∧
    (shifted d *ᵥ x) {0,1,2,3} = 2*d^2*x {0,1,2,3} + d*(x {0,1}-x {2,3}) := by
  rows

theorem split_rows :
    (shifted d *ᵥ x) {0,2} = (d^2+1)*x {0,2} ∧
    (shifted d *ᵥ x) {0,3} = (d^2+1)*x {0,3} - (x {0,1}+x {2,3}) ∧
    (shifted d *ᵥ x) {1,2} = (d^2+1)*x {1,2} + (x {0,1}+x {2,3}) ∧
    (shifted d *ᵥ x) {1,3} = (d^2+1)*x {1,3} := by
  rows

theorem single_rows :
    (shifted d *ᵥ x) {2} = (d^2+1)*x {2} - x {0} - d*x {0,1,2} ∧
    (shifted d *ᵥ x) {3} = (d^2+1)*x {3} - x {1} - d*x {0,1,3} ∧
    (shifted d *ᵥ x) {0} = (d^2+1)*x {0} - x {2} + d*x {0,2,3} ∧
    (shifted d *ᵥ x) {1} = (d^2+1)*x {1} - x {3} + d*x {1,2,3} := by
  rows

theorem triple_rows :
    (shifted d *ᵥ x) {0,1,2} = (d^2+1)*x {0,1,2} + x {0,2,3} - d*x {2} ∧
    (shifted d *ᵥ x) {0,1,3} = (d^2+1)*x {0,1,3} + x {1,2,3} - d*x {3} ∧
    (shifted d *ᵥ x) {0,2,3} = (d^2+1)*x {0,2,3} + x {0,1,2} + d*x {0} ∧
    (shifted d *ᵥ x) {1,2,3} = (d^2+1)*x {1,2,3} + x {0,1,3} + d*x {1} := by
  rows

end

end DFT.Lattice.Bridge.Staggered
