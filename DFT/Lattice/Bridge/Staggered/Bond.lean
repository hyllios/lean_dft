/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Ground

/-!
# Two independent ground vectors of the local quadratic endpoint

The bonding pair carries no anomalous data. The staggered product
carries the largest possible opposite real pair amplitudes.

## Main results

* `bond_zero` and `end_zero` give two ground vectors.
* `independent` rules out a common ground line.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder

def bond : Fock 4 := WithLp.toLp 2
  (Pi.single {0,1} (1/2) + Pi.single {2,3} (1/2) +
    Pi.single {0,3} (1/2) - Pi.single {1,2} (1/2))

lemma bond_unit : ‖bond‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, all_configs]
  norm_num [bond, Pi.single_apply, Finset.ext_iff, Fin.forall_fin_succ, norm_div]

lemma bond_zero : shifted 1 *ᵥ bond.ofLp = 0 := by
  apply (positive le_rfl).dotProduct_mulVec_zero_iff.mp
  rw [form]
  norm_num [bond,Pi.single_apply,Finset.ext_iff,Fin.forall_fin_succ,energy,evenForm,oddForm]

lemma bond_data : Data bond 0 := by
  unfold Data
  rw [charge_A _ bond_unit,charge_B _ bond_unit,pair_A,pair_B]
  norm_num [bond,Pi.single_apply,Finset.ext_iff,Fin.forall_fin_succ,evenEven,evenOdd,
    oddEven,Table.delta,Table.pair,Table.flip,norm_div]

lemma end_zero : shifted 1 *ᵥ (state 1).ofLp = 0 := zero_mode _ le_rfl

lemma end_data : Data (state 1) (1/2) := by
  rw [← show amplitude 1 = 1/2 by norm_num [amplitude]]
  exact observations 1

lemma independent {x : Vec} {a b : ℂ} (ha : bond.ofLp = a • x) (hb : (state 1).ofLp = b • x) :
    False := by
  have he : b • bond.ofLp = a • (state 1).ofLp := by
    rw [ha,hb,smul_comm]
  have hz := congrFun he ∅
  have hn : (scale 1 : ℂ) ≠ 0 := by exact_mod_cast (scale_pos 1).ne'
  norm_num [bond,state,raw,Pi.single_apply,hn] at hz
  rw [hz,zero_smul] at ha
  have hu := congrFun ha {0,1}
  norm_num [bond,Pi.single_apply,Finset.ext_iff,Fin.forall_fin_succ] at hu

end

end DFT.Lattice.Bridge.Staggered
