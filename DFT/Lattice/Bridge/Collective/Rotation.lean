/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Dicke

/-!
# Local rotations of hard-core bits

The product of one-site Hadamard matrices is a self-adjoint
involution. Relabeling sites simultaneously in rows and columns
does not change its matrix elements.

## Main results

* `tensor_mul` composes general hard-core tensor products.
* `rotate_iso` verifies the product rotation.
* `rotate_perm` gives permutation invariance.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix QM.ManyBody Finset HardCore

variable {L : ℕ}

theorem tensor_mul (A B : Fin L → Local) :
    tensor A * tensor B = tensor (fun i => A i * B i) := by
  ext u v
  let f (i : Fin L) (x : Fin 2) := A i (bits L u i) x * B i x (bits L v i)
  simp only [tensor,Matrix.mul_apply,Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact ((bits L).sum_comp (fun x => ∏ i, f i (x i))).trans (Fintype.prod_sum f).symm

lemma tensor_one (L : ℕ) : tensor (fun _ : Fin L => 1) = 1 := by
  ext s t
  rw [tensor,Matrix.of_apply,Matrix.one_apply]
  by_cases h : s = t
  · subst t
    simp
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ((bits L).injective.ne h)
  exact prod_eq_zero (mem_univ i) (Matrix.one_apply_ne hi)

def a : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
def H : Local := !![a,a; a,-a]
def rotate (L : ℕ) : FockOp L := tensor fun _ => H

lemma a_sq : a^2 = 1/2 := by
  rw [a,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

lemma H_squared : H * H = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [H,Matrix.one_apply] <;>
    linear_combination 2*a_sq

lemma rotate_herm (L : ℕ) : (rotate L)ᴴ = rotate L := by
  have he (i j : Fin 2) : star (H i j) = H j i := by
    fin_cases i <;> fin_cases j <;> simp [H,a]
  ext u v
  simp [rotate,tensor,star_prod,he]

theorem rotate_iso (L : ℕ) : (rotate L)ᴴ * rotate L = 1 := by
  rw [rotate_herm,rotate,tensor_mul]
  simp only [H_squared,tensor_one]

lemma bit_perm (p : Equiv.Perm (Fin L)) (s : Config L) (i : Fin L) :
    bits L (p.finsetCongr s) (p i) = bits L s i := by
  simp [bit,Equiv.finsetCongr_apply]

theorem rotate_perm (p : Equiv.Perm (Fin L)) (s t : Config L) :
    rotate L (p.finsetCongr s) (p.finsetCongr t) = rotate L s t := by
  simp only [rotate,tensor,Matrix.of_apply]
  rw [← Equiv.prod_comp p (fun i => H (bits L (p.finsetCongr s) i) (bits L (p.finsetCongr t) i))]
  simp only [bit_perm]

end

end DFT.Lattice.Bridge.Collective
