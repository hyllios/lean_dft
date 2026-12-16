/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Reference
import DFT.Lattice.Bridge.HubbardDimer

/-!
# Symmetric dimer in the singlet sector

The bright odd level is the difference of the doublons. The lower
and upper levels mix the even doublon with the covalent state.

## Main results

* `Dimer.restriction` relates the three-level matrix to the Hubbard dimer.
* `Dimer.sym_eigen` gives the full singlet eigenbasis for any positive hopping.
* `Dimer.neutral_minimum` computes the neutral weighted energy.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Real Matrix QM.Finite QM.Finite.Ensemble HubbardDimer HubbardDimer.Response DFT.Lattice.TDDFT

def symH (t U : ℝ) : Mat :=
  let v : ℂ := -(√2 : ℝ) * (t : ℂ)
  !![U,v,0; v,0,v; 0,v,U]

theorem restriction (t U : ℝ) :
    (hubD t U).map Complex.ofReal * singletEmbedding = singletEmbedding * symH t U := by
  have he : (↑(√2 : ℝ) : ℂ)^2 = 2 := by exact_mod_cast sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hubD, singletEmbedding, symH, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.sum_univ_succ] <;> ring_nf <;> rw [he] <;> ring

def length (t U : ℝ) := √((cH t U - U)^2 + (4*t)^2)
def ionicAmp (t U : ℝ) := (cH t U - U) / length t U
def covAmp (t U : ℝ) := 4*t / length t U
def halfRoot := √2 / 2

def symE (t U : ℝ) : Fin 3 → ℝ := ![E0 t U, U, (U+cH t U)/2]

def parityRows (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a*halfRoot,b,a*halfRoot; halfRoot,0,-halfRoot; b*halfRoot,-a,b*halfRoot]

def symVec (t U : ℝ) (i : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun j => (parityRows (ionicAmp t U) (covAmp t U) i j : ℂ)

variable {t U : ℝ}

lemma length_pos (ht : 0 < t) (U : ℝ) : 0 < length t U := by unfold length; positivity

theorem amp_unit (ht : 0 < t) (U : ℝ) : ionicAmp t U ^ 2 + covAmp t U ^ 2 = 1 := by
  rw [ionicAmp, covAmp, div_pow, div_pow, ← add_div, length, sq_sqrt (by positivity)]
  exact div_self (by positivity)

lemma halfRoot_sq : halfRoot ^ 2 = 1 / 2 := by
  rw [halfRoot, div_pow, sq_sqrt (by norm_num)]
  norm_num

private lemma ortho_sym (ht : 0 < t) (U : ℝ) : Orthonormal ℂ (symVec t U) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  let R := parityRows (ionicAmp t U) (covAmp t U)
  have he : ∑ k, R j k * R i k = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;>
      norm_num [R, parityRows, Fin.sum_univ_three] <;>
      ring_nf <;> rw [halfRoot_sq] <;> nlinarith [amp_unit ht U]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [symVec, WithLp.ofLp_toLp, dotProduct, Pi.star_apply, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  change ((∑ k, R j k * R i k : ℝ) : ℂ) = _
  rw [he]
  split <;> simp

def symBasis (ht : 0 < t) (U : ℝ) : Frame :=
  OrthonormalBasis.mk (ortho_sym ht U)
    ((ortho_sym ht U).linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

lemma symBasis_eq (ht : 0 < t) (U : ℝ) (i : Fin 3) :
    symBasis ht U i = symVec t U i := by simp [symBasis]

private lemma coordinates (t U : ℝ) :
    (U+cH t U) * ionicAmp t U = 4*t * covAmp t U ∧
    (cH t U-U) * covAmp t U = 4*t * ionicAmp t U := by
  unfold ionicAmp covAmp
  rw [← mul_div_assoc, ← mul_div_assoc]
  constructor
  · congr 1
    nlinarith [cH_sq (t := t) (U := U)]
  · ring

theorem sym_eigen (ht : 0 < t) (U : ℝ) (i : Fin 3) :
    symH t U *ᵥ (symBasis ht U i).ofLp =
      (symE t U i : ℂ) • (symBasis ht U i).ofLp := by
  let R := parityRows (ionicAmp t U) (covAmp t U)
  let H : Matrix (Fin 3) (Fin 3) ℝ :=
    !![U,-√2*t,0; -√2*t,0,-√2*t; 0,-√2*t,U]
  have he : H *ᵥ R i = symE t U i • R i := by
    obtain ⟨hl,hu⟩ := coordinates t U
    have hr : (√2 : ℝ)^2 = 2 := sq_sqrt (by norm_num)
    ext j
    fin_cases i <;> fin_cases j <;>
      norm_num [H,R,parityRows,symE,E0,halfRoot,mulVec,dotProduct,Fin.sum_univ_three] <;>
      ring_nf <;> try rw [hr]
    all_goals linarith [congrArg (fun y => √2 * y) hl, congrArg (fun y => √2 * y) hu]
  have hm : symH t U = H.map Complex.ofReal := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [H, symH]
  rw [hm, symBasis_eq]
  ext j
  have h := congrFun he j
  change ∑ k, (H j k : ℂ) * (R i k : ℂ) = (symE t U i : ℂ) * (R i j : ℂ)
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
  exact congrArg Complex.ofReal h

theorem sym_hermitian (t U : ℝ) : (symH t U).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symH]

def neutral (t U p q : ℝ) := E0 t U + p*((U+cH t U)/2) + q*cH t U

theorem neutral_minimum (ht : 0 < t) (U : ℝ) {p q : ℝ} (h : Allowed p q) :
    IsLeast (Set.range (energy (symH t U) (weights h))) (neutral t U p q) := by
  have ho : Monotone (symE t U) := by
    have hh := abs_lt_cH (U := U) ht.ne'
    have h' := abs_lt.mp hh
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [symE, E0] at * <;> linarith
  have he : neutral t U p q = ∑ i, (weights h).w i * symE t U i := by
    simp [neutral, E0, symE, weights, Fin.sum_univ_three]
    ring
  rw [he]
  exact minimum (d := 2) (sym_hermitian t U) ho (sym_eigen ht U) _

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
