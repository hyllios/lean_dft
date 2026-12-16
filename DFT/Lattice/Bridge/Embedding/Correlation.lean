/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Embedding.Impurity

/-!
# Double occupation separates the two interaction signs

Compare two grand Hamiltonians with the same hopping and
one centered interacting site. The sign is detected locally.

## Main results

* `opposite_sides` puts the two double occupations on
  strictly opposite sides of the uncorrelated value.
* `chain_bipartite` verifies the hypotheses on four sites.
-/

namespace DFT.Lattice.Bridge.Embedding

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace
open QM.ManyBody QM.ManyBody.Exchange

variable {M : ℕ} {t : Bonds M} {A : Finset (Fin M)}

def doublonMean (t : Bonds M) (U : Fin M → ℝ) (β : ℝ) (x : Fin M) :=
  (thermal (hubbardHamPH t U) β (num (upM x)*num (dnM x))).re

lemma centered_mean (ht : t.IsSymm) (ha : Crosses t A) (U : Fin M → ℝ) (β : ℝ) (x : Fin M) :
    (thermal (hubbardHamPH t U) β (centeredSite x)).re = doublonMean t U β x - 1/4 := by
  have h : thermal (hubbardHamPH t U) β (centeredSite x) =
      thermal (hubbardHamPH t U) β (num (upM x)*num (dnM x)) - 1/4 := by
    have hu := half_per_spin ht ha U β (upM x)
    have hd := half_per_spin ht ha U β (dnM x)
    unfold thermal at *
    rw [centered_site,charge,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_add,
      Matrix.mul_smul,Matrix.mul_one,trace_add,trace_sub,trace_smul,trace_smul,
      trace_add,hu,hd,trace_gibbs (hubbardHamPH_isHermitian ht U)]
    simp only [smul_eq_mul]
    ring
  rw [h,doublonMean,Complex.sub_re]
  norm_num

lemma sum_rule (ht : t.IsSymm) (ha : Crosses t A) (U : Fin M → ℝ) (β : ℝ) (x : Fin M) :
    doublonMean t U β x = 1/2 - doublonMean t (-U) β x := by
  have he : rotate (phDn A) (hubbardHamPH t U) = hubbardHamPH t (-U) :=
    phDn_hubbardHamPH A ht ha U
  have h := thermal_transport (phDn_conjTranspose_mul A) (phDn_mul_conjTranspose A)
    (hubbardHamPH_isHermitian ht U) (hubbardHamPH_isHermitian ht (-U)) he β
    (num (upM x)*num (dnM x))
  rw [rotate_mul (phDn_conjTranspose_mul A),rotate,rotate,phDn_num_upM,phDn_num_dnM,
    Matrix.mul_sub,Matrix.mul_one] at h
  have hu := half_per_spin ht ha (-U) β (upM x)
  unfold thermal at h hu
  rw [Matrix.mul_sub,trace_sub,hu] at h
  unfold doublonMean thermal
  rw [h,Complex.sub_re]
  norm_num

theorem opposite_sides (ht : t.IsSymm) (ha : Crosses t A) (x : Fin M)
    {u β : ℝ} (hu : 0 < u) (hb : 0 < β) :
    doublonMean t (impurity x u) β x < 1/4 ∧ 1/4 < doublonMean t (-impurity x u) β x := by
  have h := response_strict ht x hu hb
  rw [centered_mean ht ha,centered_mean ht ha] at h
  have e := sum_rule ht ha (impurity x u) β x
  constructor <;> linarith

def openBonds (a b c : ℝ) : Bonds 4 :=
  !![0,-a,0,0; -a,0,-b,0; 0,-b,0,-c; 0,0,-c,0]

theorem chain_bipartite (a b c : ℝ) :
    (openBonds a b c).IsSymm ∧ Crosses (openBonds a b c) {0,2} := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [openBonds]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [openBonds]

end

end DFT.Lattice.Bridge.Embedding
