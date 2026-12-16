/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Parameters

/-!
# Real singlet completions of two-site data

Take spin-independent normal hopping coherence and a spin-singlet
anomalous intersite matrix. The four scalar equations imply every
entry of the doubled projection identity.

## Main results

* `real_data` identifies the prescribed entries.
* `real_projection` verifies the full Nambu matrix.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Matrix QM.ManyBody

def normal (p q x : ℝ) : Mat :=
  !![p,0,x,0; 0,p,0,x; x,0,q,0; 0,x,0,q]

def anomalous (a b y : ℝ) : Mat :=
  !![0,-a,0,-y; a,0,y,0; 0,-y,0,-b; y,0,b,0]

variable {p q a b x y : ℝ}

theorem real_data (p q a b x y : ℝ) :
    LocalData (normal p q x) (anomalous a b y) p q a b := by
  constructor <;> rfl

private lemma diag_eq (h : Parameters p q a b x y) :
    normal p q x * normal p q x - anomalous a b y * anomalous a b y = normal p q x := by
  have ha : (p : ℂ)^2 + (a : ℂ)^2 + (x : ℂ)^2 + (y : ℂ)^2 = p := by
    exact_mod_cast h.left
  have hb : (q : ℂ)^2 + (b : ℂ)^2 + (x : ℂ)^2 + (y : ℂ)^2 = q := by
    exact_mod_cast h.right
  have hc : ((p : ℂ)+q-1)*x + ((a : ℂ)+b)*y = 0 := by exact_mod_cast h.sum
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normal, anomalous] <;>
    first | linear_combination ha | linear_combination hb | linear_combination hc

private lemma off_eq (h : Parameters p q a b x y) :
    anomalous a b y * normal p q x = normal p q x * anomalous a b y := by
  have hc : ((b : ℂ)-a)*x + ((p : ℂ)-q)*y = 0 := by exact_mod_cast h.diff
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normal, anomalous, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first | ring1 | linear_combination hc | linear_combination -hc

theorem real_projection (h : Parameters p q a b x y) :
    Projector (normal p q x) (anomalous a b y) := by
  let G := normal p q x
  let A := anomalous a b y
  have ht : Gᵀ = G := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hh : Aᴴ = -A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,anomalous]
  refine ⟨?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [normal]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [anomalous]
  have hd : G*G - A*A = G := diag_eq h
  have hc : A*G = G*A := off_eq h
  change nambuMatrix G A * nambuMatrix G A = nambuMatrix G A
  rw [nambuMatrix, fromBlocks_multiply, fromBlocks_inj, ht, hh]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul,hc]
  refine ⟨?_,by abel,by abel,?_⟩
  · exact (sub_eq_add_neg _ _).symm.trans hd
  · rw [show G*G = G + A*A from sub_eq_iff_eq_add.mp hd]
    abel

end

end DFT.Lattice.Bridge.Onsite
