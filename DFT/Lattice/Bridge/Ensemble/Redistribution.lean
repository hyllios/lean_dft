/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Isospectral

/-!
# Information missing from fixed-density excitation energies

Keep the interacting ground state, gaps, stationary densities and free
reference fixed. Altering the transition strengths moves the inverse
response pole through the interval between the squared gaps.

## Main results

* `Dimer.Mix.fixed_search` gives the same constrained energy for every mixing.
* `Dimer.Mix.corrections` computes the common ensemble corrections.
* `Dimer.Mix.pole_lt` orders the kernel poles by the fraction in the upper line.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer.Mix

noncomputable section
open Real Matrix QM.Finite QM.Finite.Ensemble HubbardDimer HubbardDimer.Response

variable (m : Mix) {t U p q : ℝ}

theorem fixed_search (ht : 0 < t) (U : ℝ) (h : Allowed p q) :
    IsLeast (fibre (m.ham ht U) (weights h) 0) (neutral t U p q) := by
  let v := m.basis (symBasis ht U)
  have hz (i : Fin 3) : (proj (v i) * bias).trace = 0 := by
    rw [proj, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    exact m.diag_zero ht U i
  have he (i : Fin 3) : (proj (v i) * m.ham ht U).trace = (symE t U i : ℂ) := by
    rw [proj, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, m.eigen, smul_dotProduct,
      ← EuclideanSpace.inner_eq_star_dotProduct, orthonormal_iff_ite.mp v.orthonormal]
    simp
  have hs : neutral t U p q = ∑ i, (weights h).w i * symE t U i := by
    simp [neutral, E0, symE, weights, Fin.sum_univ_three]
    ring
  rw [hs]
  refine ⟨⟨v,?_,?_⟩,?_⟩
  · simp [energy, state, Matrix.sum_mul, trace_sum, trace_smul, hz]
  · rw [energy, state, Matrix.sum_mul, trace_sum, Complex.re_sum]
    simp only [smul_mul_assoc, trace_smul, smul_eq_mul, he, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  · rintro _ ⟨φ,_,rfl⟩
    exact (minimum (d := 2) (m.hermitian ht U) (sym_strict ht U).monotone
      (m.eigen ht U) (weights h)).2 ⟨φ,rfl⟩

theorem corrections (ht : 0 < t) (U p q : ℝ) :
    HasDerivAt (fun x => neutral t U x q - neutral t 0 x q) (single t U - 2*t) p ∧
    HasDerivAt (fun y => neutral t U p y - neutral t 0 p y) (cH t U - 4*t) q := by
  obtain ⟨_,ha,hb⟩ := gap_slopes t U p q 0
  obtain ⟨_,hc,hd⟩ := gap_slopes t 0 p q 0
  constructor
  · apply (ha.sub hc).congr_deriv
    rw [free_split ht, single]
    ring
  · apply (hb.sub hd).congr_deriv
    rw [free_split ht]

def spectrum (t U : ℝ) : TwoLines where
  A := single t U ^ 2
  B := cH t U ^ 2
  S := lowerStrength t U * m.c^2
  T := 2*cH t U * ionicAmp t U ^ 2 * m.s^2

theorem strengths (ht : 0 < t) (U : ℝ) :
    (m.spectrum t U).S = 2 * single t U * Complex.normSq (m.element ht U 0 1) ∧
    (m.spectrum t U).T = 2 * cH t U * Complex.normSq (m.element ht U 0 2) := by
  rw [(m.weights_eq ht U).1, (m.weights_eq ht U).2]
  constructor <;> simp [spectrum, lowerStrength, mul_assoc]

private lemma factors (ht : 0 < t) (U : ℝ) :
    single t U ^ 2 < cH t U ^ 2 ∧ 0 < 2*cH t U * ionicAmp t U ^ 2 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp (abs_lt_cH (U := U) ht.ne')
  have ha : 0 < ionicAmp t U := div_pos (cH_sub_pos ht.ne') (length_pos ht U)
  have hg : 0 < cH t U := by linarith
  constructor
  · exact pow_lt_pow_left₀ (by unfold single; linarith) (by unfold single; linarith)
      (by decide)
  · positivity

theorem active (ht : 0 < t) (U : ℝ) (hc : m.c ≠ 0) (hs : m.s ≠ 0) :
    (m.spectrum t U).Active :=
  ⟨(factors ht U).1, mul_pos (strength_pos ht U) (sq_pos_of_ne_zero hc),
    mul_pos (factors ht U).2 (sq_pos_of_ne_zero hs)⟩

theorem pole_lt (n : Mix) (ht : 0 < t) (U : ℝ) (h : m.s ^ 2 < n.s ^ 2) :
    (n.spectrum t U).zero < (m.spectrum t U).zero := by
  let A := single t U ^ 2
  let B := cH t U ^ 2
  let L := lowerStrength t U
  let H := 2*cH t U * ionicAmp t U ^ 2
  have hL : 0 < L := strength_pos ht U
  have hH : 0 < H := (factors ht U).2
  have hG : 0 < B - A := sub_pos.mpr (factors ht U).1
  have hd (k : Mix) : 0 < L*k.c^2 + H*k.s^2 := by
    rcases eq_or_ne k.c 0 with hz | hn
    · have he := k.unit
      rw [hz, zero_pow (by decide : 2 ≠ 0), zero_add] at he
      rw [he]
      positivity
    · positivity
  apply (div_lt_div_iff₀ (hd n) (hd m)).mpr
  change (L*n.c^2*B + H*n.s^2*A) * (L*m.c^2 + H*m.s^2) <
    (L*m.c^2*B + H*m.s^2*A) * (L*n.c^2 + H*n.s^2)
  rw [show n.c^2 = 1 - n.s^2 by linarith [n.unit],
      show m.c^2 = 1 - m.s^2 by linarith [m.unit]]
  linarith only [mul_pos (mul_pos (mul_pos hL hH) hG) (sub_pos.mpr h)]

theorem pole_identifies (n : Mix) (ht : 0 < t) (U : ℝ)
    (h : (m.spectrum t U).zero = (n.spectrum t U).zero) : m.s^2 = n.s^2 := by
  rcases lt_trichotomy (m.s^2) (n.s^2) with hl | he | hr
  · exact ((m.pole_lt n ht U hl).ne h.symm).elim
  · exact he
  · exact ((n.pole_lt m ht U hr).ne h).elim

end
end Dimer.Mix

end DFT.Lattice.Bridge.Ensemble
