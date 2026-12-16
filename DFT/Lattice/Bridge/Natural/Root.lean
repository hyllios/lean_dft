/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Pure
import Mathlib.Analysis.Matrix.Order

/-!
# Matrix square root in the dimer functional

An explicit positive square root works on the whole disk,
including the rank-one boundary. The approximate exchange
uses the diagonal of that matrix in the site basis.

## Main results

* `root_spec` verifies positivity and the square identity.
* `muller_formula` reduces the spin-restricted expression to two scalars.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate
open scoped ComplexOrder

def gap (x z : ℝ) := √(1-R x z)
def divisor (x z : ℝ) := √(1+gap x z)

def root (x z : ℝ) :=
  ((divisor x z : ℂ)⁻¹) • (gamma x 0 z + ((gap x z : ℂ)/2) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

variable {x z : ℝ}

lemma gap_sq (hr : R x z ≤ 1) : gap x z ^ 2 = 1-R x z :=
  sq_sqrt (sub_nonneg.mpr hr)

lemma gap_nonneg (x z : ℝ) : 0 ≤ gap x z := sqrt_nonneg _

lemma divisor_pos (x z : ℝ) : 0 < divisor x z := by unfold divisor gap; positivity

lemma divisor_sq (x z : ℝ) : divisor x z ^ 2 = 1+gap x z :=
  sq_sqrt (by have := gap_nonneg x z; positivity)

lemma gamma_pos (hr : R x z ≤ 1) : (gamma x 0 z).PosSemidef := by
  obtain ⟨v,hv,hx,hy,hz⟩ := pure_domain.mpr hr
  have he := v.reduction hv
  rw [hx,hy,hz] at he
  rw [← he]
  exact posSemidef_self_mul_conjTranspose _

lemma root_pos (hr : R x z ≤ 1) : (root x z).PosSemidef := by
  have hg : (0 : ℂ) ≤ (gap x z : ℂ) := by exact_mod_cast gap_nonneg x z
  have hd : (0 : ℂ) < (divisor x z : ℂ) := by exact_mod_cast divisor_pos x z
  exact ((gamma_pos hr).add (PosSemidef.one.smul (div_nonneg hg (by norm_num)))).smul
    (inv_nonneg.mpr hd.le)

lemma root_identity_matrix (hr : R x z ≤ 1) :
    let M := gamma x 0 z + ((gap x z : ℂ)/2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    M * M = (divisor x z : ℂ)^2 • gamma x 0 z := by
  have hh : (gap x z : ℂ)^2 = 1-((x : ℂ)^2+(z : ℂ)^2) := by
    exact_mod_cast (show gap x z ^ 2 = 1-(x^2+z^2) from gap_sq hr)
  have he : (divisor x z : ℂ)^2 = 1+(gap x z : ℂ) := by exact_mod_cast divisor_sq x z
  dsimp only
  rw [he]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gamma,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
    first | ring1 | linear_combination hh/4

theorem root_spec (hr : R x z ≤ 1) :
    (root x z).PosSemidef ∧ root x z * root x z = gamma x 0 z := by
  refine ⟨root_pos hr,?_⟩
  have hd : (divisor x z : ℂ) ≠ 0 := by exact_mod_cast (divisor_pos x z).ne'
  rw [root,Matrix.smul_mul,Matrix.mul_smul,root_identity_matrix hr,smul_smul,smul_smul]
  rw [mul_assoc,show (divisor x z : ℂ)⁻¹*((divisor x z : ℂ)⁻¹*(divisor x z : ℂ)^2) = 1 by
    field_simp,one_smul]

def muller (x z : ℝ) := z^2 + x^2/(2*(1+gap x z))

theorem muller_formula (hr : R x z ≤ 1) :
    2*(∑ i, ((gamma x 0 z) i i).re^2) - (∑ i, ((root x z) i i).re^2) = muller x z := by
  have hd := divisor_pos x z
  have hp := gap_nonneg x z
  have he := gap_sq hr
  unfold R at he
  simp only [root,Matrix.smul_apply,smul_eq_mul,← Complex.ofReal_inv,Complex.re_ofReal_mul,
    Fin.sum_univ_two]
  norm_num [gamma,Complex.mul_re,muller]
  field_simp
  rw [divisor_sq]
  nlinarith [congrArg (fun y => (1+gap x z)*y) he]

end

end DFT.Lattice.Bridge.Natural
