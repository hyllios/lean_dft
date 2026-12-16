/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Embedding.Covariance
import QM.ManyBody.Lattice.Exchange.Reflection

/-!
# Interaction subtraction and uniform thermal occupations

The local centered interaction contains the counterterm
minus one half times the charge as well as a scalar. It
preserves the full staggered particle–hole symmetry.

## Main results

* `centered_site` displays the subtraction for a single site.
* `full_symmetry` treats arbitrary site-dependent interactions.
* `half_per_spin` gives every spin occupation at zero chemical shift.
-/

namespace DFT.Lattice.Bridge.Embedding

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace
open QM.ManyBody QM.ManyBody.Exchange

variable {M : ℕ} {t : Bonds M} {A : Finset (Fin M)}

def centeredSite (x : Fin M) : Op M :=
  (num (upM x)-(2⁻¹ : ℂ) • 1) * (num (dnM x)-(2⁻¹ : ℂ) • 1)

theorem centered_site (x : Fin M) :
    centeredSite x = num (upM x)*num (dnM x) -
      (1/2 : ℂ) • charge x + (1/4 : ℂ) • 1 := by
  rw [centeredSite,charge,sub_mul,mul_sub,mul_sub,mul_smul_comm,smul_mul_assoc,
    smul_mul_assoc,one_mul,mul_one,one_mul]
  module

lemma reflect_center (A : Finset (Fin M)) (i : Fin (M + M)) :
    flip A * (num i - (2⁻¹ : ℂ) • 1) * (flip A)ᴴ = -(num i - (2⁻¹ : ℂ) • 1) := by
  rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,unit_right,flip_num]
  module

lemma centered_form (t : Bonds M) (U : Fin M → ℝ) :
    hubbardHamPH t U = kinetic t + ∑ x, (U x : ℂ) • centeredSite x := by
  simp only [hubbardHamPH,spinOneBody,kinetic,transfer,Matrix.map_apply,smul_add,centeredSite]

variable (ht : t.IsSymm) (ha : Crosses t A)
include ht ha

theorem full_symmetry (U : Fin M → ℝ) :
    rotate (flip A) (hubbardHamPH t U) = hubbardHamPH t U := by
  rw [centered_form,rotate,mul_add,add_mul,flip_kinetic ht ha,Finset.mul_sum,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul,centeredSite,flip_prod,reflect_center,reflect_center,
    neg_mul_neg]

theorem half_per_spin (U : Fin M → ℝ) (β : ℝ) (i : Fin (M + M)) :
    thermal (hubbardHamPH t U) β (num i) = 1/2 := by
  have hh := hubbardHamPH_isHermitian ht U
  have he := thermal_transport (unit_left A) (unit_right A) hh hh
    (full_symmetry ht ha U) β (num i)
  rw [rotate,flip_num,thermal,thermal,Matrix.mul_sub,trace_sub,Matrix.mul_one,
    trace_gibbs hh] at he
  unfold thermal
  linear_combination he/2

end

end DFT.Lattice.Bridge.Embedding
