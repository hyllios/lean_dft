/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Heat
import DFT.Lattice.Bridge.Staggered.Drive

/-!
# Four-dimensional ground projector

Recover the four coefficients from the vacuum, an opposite-spin
configuration and the two singly occupied configurations.

## Main results

* `fixed` proves that the projector is complete on the ground space.
* `four_limit` gives the unperturbed low-temperature limit.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder
open QM.Finite Filter Topology
open scoped Matrix.Norms.L2Operator

def four := fockDensity (state 1) + fockDensity bond +
  fockDensity oddVector + fockDensity otherOdd

lemma scale_one : (scale 1 : ℂ) = 1/2 := by
  have he : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num [scale,he]

private lemma coeff (Ψ : Fock 4) (h : shifted 1 *ᵥ Ψ.ofLp = 0) :
    star (state 1).ofLp ⬝ᵥ Ψ.ofLp = 2*Ψ.ofLp ∅ ∧
    star bond.ofLp ⬝ᵥ Ψ.ofLp = 2*Ψ.ofLp {0,3} ∧
    star oddVector.ofLp ⬝ᵥ Ψ.ofLp = 2*Ψ.ofLp {0} ∧
    star otherOdd.ofLp ⬝ᵥ Ψ.ofLp = 2*Ψ.ofLp {1} := by
  obtain ⟨hee,hoo,heo,hoe⟩ := tables h
  simp only [evenEven,oddOdd,evenOdd,oddEven,Table.mk.injEq] at hee hoo heo hoe
  norm_num [dotProduct,all_configs,bond,oddVector,otherOdd,state,raw,scale_one,
    Pi.single_apply,Finset.ext_iff,Fin.forall_fin_succ,hee,hoo,heo,hoe,map_ofNat]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

private lemma act (Ψ : Fock 4) (x : Vec) :
    fockDensity Ψ *ᵥ x = (star Ψ.ofLp ⬝ᵥ x) • Ψ.ofLp := by
  rw [fockDensity,vecMulVec_mulVec]
  funext s
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul]
  exact mul_comm _ _

theorem fixed (x : Vec) (h : shifted 1 *ᵥ x = 0) : four *ᵥ x = x := by
  let Ψ : Fock 4 := WithLp.toLp 2 x
  have hc := coeff Ψ h
  have ht := tables (Ψ := Ψ) h
  simp only [Ψ] at hc
  simp only [evenEven,oddOdd,evenOdd,oddEven,Table.mk.injEq,Ψ] at ht
  simp only [four,add_mulVec,act,hc]
  funext s
  rcases configs s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [bond,oddVector,otherOdd,state,raw,scale_one,Pi.single_apply,Finset.ext_iff,
      Fin.forall_fin_succ,ht] <;> ring

lemma four_limit : Tendsto (boltzmann (shifted 1)) atTop (𝓝 four) := by
  have hz : shifted 1 * four = 0 := by
    simp only [four,Matrix.mul_add,pure_zero end_zero,pure_zero bond_zero,pure_zero odd_zero,
      pure_zero other_zero,add_zero]
  have hq : fourᴴ = four := by
    simp [four,fockDensity,conjTranspose_vecMulVec]
  apply heat_limit (positive le_rfl) _ fixed
  simpa only [conjTranspose_mul, hq,(shifted_hermitian 1).eq,conjTranspose_zero] using
    congrArg Matrix.conjTranspose hz

end

end DFT.Lattice.Bridge.Staggered
