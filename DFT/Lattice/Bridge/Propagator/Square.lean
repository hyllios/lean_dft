/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Square
import QM.Green.LocalGreen

/-!
# Resolvent of the square with a hidden field

In cyclic site order the one-body Hamiltonian is a sum of two
commuting two-state terms. At energy two the difference of those
terms inverts their sum up to a scalar.

## Main results

* `square_lift` checks the two-fermion sector entry by entry.
* `single_sample` determines a signed field from a single site.
-/

namespace DFT.Lattice.Bridge.Propagator

noncomputable section
open Real Matrix QM.Green
open scoped InnerProductSpace
open DFT.Lattice.Fermions DFT.Lattice.HK DFT.Lattice.TDDFT QM.ManyBody Square

def ringH (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![11/4+a, -1, 0, -1;
     -1, 5/4+a, -1, 0;
     0, -1, 5/4-a, -1;
     -1, 0, -1, 11/4-a]

def ringC (a : ℝ) := (ringH a).map Complex.ofReal

theorem square_lift (a : ℝ) (i j : Fin 6) :
    Γ (ringH a) (cfg i) (cfg j) = hamN H0sq occ4 (vsq0 + a • wsq) i j := by
  let v := vsq0 + a • wsq
  have he : ringH a = (-1 : ℝ) • sqG.adjMatrix ℝ + Matrix.diagonal (fun i => 2+v i) := by
    ext k l
    fin_cases k <;> fin_cases l <;>
      simp +decide [ringH,v,vsq0,wsq] <;> ring
  have hr := congrArg (fun A => A i j) (hamN_reindex (fun i => 2+v i))
  rw [hamN_H0F, ← he, Matrix.diagonal_zero, add_zero] at hr
  change Γ (ringH a) (cfg i) (cfg j) = _ at hr
  rw [hr]
  have ho : ∑ k, occ4 k i = 2 := by fin_cases i <;> norm_num [Fin.sum_univ_succ,occ4]
  simp only [hamN,Matrix.add_apply,Matrix.diagonal_apply,add_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,ho,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,v]
  split_ifs <;> ring

def numerator (a : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![a-3/4, 1, 0, -1;
     1, a+3/4, -1, 0;
     0, -1, -a+3/4, 1;
     -1, 0, 1, -a-3/4]

lemma product (a : ℝ) :
    ((2 : ℂ) • 1 - ringC a) * numerator a =
      (9/16-(a : ℂ)^2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, ringC, ringH,
      numerator] <;> ring

theorem single_sample {a : ℝ} (ha : |a| < 3 / 4) :
    greenFree (ringC a) 2 0 0 = -1/((a : ℂ)+3/4) := by
  obtain ⟨hl,hu⟩ := abs_lt.mp ha
  have hn : (9/16-(a : ℂ)^2) ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr (show 9/16-a^2 ≠ 0 by nlinarith)
  have hp : (a : ℂ)+3/4 ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr (show a+3/4 ≠ 0 by linarith)
  have he : greenFree (ringC a) 2 = (9/16-(a : ℂ)^2)⁻¹ • numerator a := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, product, inv_smul_smul₀ hn]
  rw [he,Matrix.smul_apply,smul_eq_mul]
  change _ * ((a : ℂ)-3/4) = _
  rw [inv_mul_eq_div,div_eq_div_iff hn hp]
  ring

end

end DFT.Lattice.Bridge.Propagator
