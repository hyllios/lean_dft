/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Cooling.Matrix
import QM.ManyBody.Pairing.ProjectorInverse

/-!
# Degenerate natural occupations at the hopping optimum

## Main results

* `multiplicities` determines all four occupations and their multiplicities.
-/

namespace DFT.Lattice.Bridge.PairedSites.Cooling
open Matrix QM.ManyBody Nambu QM.Finite
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

abbrev Modes := Fin 4 ⊕ Fin 4

def low (r q : ℝ) := (1 - Real.sqrt (1 - 4 * (r * q / 5))) / 2

variable {r q : ℝ}

lemma low_bounds (h : Root r q) :
    0 < low r q ∧ low r q < 1 / 2 ∧ low r q * (1 - low r q) = r * q / 5 := by
  have ha : 0 < 1 - 4 * (r * q / 5) := by nlinarith [h.eq]
  have hb := Real.sq_sqrt ha.le
  have hc := Real.sqrt_pos.mpr ha
  unfold low
  refine ⟨?_, by linarith, ?_⟩
  · have hl : Real.sqrt (1 - 4 * (r * q / 5)) < 1 := by nlinarith [h.pos]
    linarith
  · linear_combination -hb / 4

def defect (G : Doubled) := G - G * G

lemma defect_square (h : Root r q) :
    let D := defect (candidate q)
    D * D = (r * q / 5 : ℝ) • D := by
  intro D
  unfold D defect
  rw [root_defect h, Matrix.smul_mul, Matrix.mul_smul, weight_sq (by rw [neg_sq, h.sq]),
    ← Complex.coe_smul, smul_smul, smul_smul, smul_smul]
  push_cast
  congr 1
  ring

lemma defect_trace (h : Root r q) :
    (defect (candidate q)).trace = ((4 * (r * q / 5) : ℝ) : ℂ) := by
  have hs : splitMatrix.trace = 0 := by
    norm_num [trace, Fintype.sum_sum_type, splitMatrix, swapSites, Fin.sum_univ_four]
  rw [defect, root_defect h, trace_smul, weight, trace_add, trace_smul, trace_smul, hs,
    trace_one]
  norm_num [smul_eq_mul, Fintype.card_sum]
  ring

private lemma half_trace {G : Doubled} (hc : Compatible G) :
    trace (G * defect G) + trace (G * defect G) = trace (defect G) := by
  let e := Equiv.sumComm (Fin 4) (Fin 4)
  have he : Gᵀ.submatrix e e = 1 - G := (complement hc).symm
  have hd : (defect G)ᵀ.submatrix e e = defect G := by
    rw [defect, transpose_sub, transpose_mul, submatrix_sub, Pi.sub_apply,
      Pi.sub_apply, ← submatrix_mul_equiv _ _ e e e, he]
    noncomm_ring
  have hs : trace ((G * defect G)ᵀ.submatrix e e) = trace (G * defect G) := by
    exact e.sum_comp (fun i => (G * defect G) i i)
  rw [transpose_mul, ← submatrix_mul_equiv _ _ e e e, hd, he, Matrix.mul_sub, Matrix.mul_one,
    trace_sub, trace_mul_comm (defect G)] at hs
  exact (sub_eq_iff_eq_add.mp hs).symm

def occupations (q : ℝ) : Modes → ℝ := (candidate_hermitian q).eigenvalues

private lemma sums (h : Root r q) :
    let p := occupations q
    let d := fun i => p i - p i * p i
    (∑ i, p i) = 4 ∧ (∑ i, d i) = 4 * (r * q / 5) ∧
      (∑ i, p i * d i) = 2 * (r * q / 5) := by
  intro p d
  let G := candidate q
  have hh : G.IsHermitian := candidate_hermitian q
  let f := fun x : ℝ => x - x * x
  have hd : cfc f G = defect G := by
    rw [show f = fun x => id x - id x * id x from rfl, cfc_sub, cfc_mul,
      cfc_id ℝ G hh.isSelfAdjoint]
    rfl
  have ht (g : ℝ → ℝ) : (cfc g G).trace = ↑(∑ i, g (p i)) := by
    rw [hh.trace_cfc hh.eigenvectorBasis (E := hh.eigenvalues) (mulVec_eigenvectorBasis' hh),
      Complex.ofReal_sum]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have hs := ht id
    rw [cfc_id ℝ G hh.isSelfAdjoint, trace_compatible (candidate_compatible q)] at hs
    exact Complex.ofReal_injective (by simpa using hs.symm)
  · have hs := ht f
    rw [hd, defect_trace h, Complex.ofReal_inj] at hs
    exact hs.symm
  have hs := ht (fun x => id x * f x)
  rw [cfc_mul, cfc_id ℝ G hh.isSelfAdjoint, hd] at hs
  have ha := half_trace (candidate_compatible q)
  rw [hs, defect_trace h, ← Complex.ofReal_add, Complex.ofReal_inj] at ha
  change (∑ i, p i * d i) + (∑ i, p i * d i) = _ at ha
  linarith

private lemma eigen_eq {G : Doubled} (hh : G.IsHermitian) (i : Modes) {δ : ℝ}
    (hs : defect G * defect G = δ • defect G) :
    let p := hh.eigenvalues i
    (p - p * p) * (p - p * p) = δ * (p - p * p) := by
  intro p
  let x := (hh.eigenvectorBasis i).ofLp
  have hn : x ≠ 0 := by
    intro he
    have hz : hh.eigenvectorBasis i = 0 := WithLp.ofLp_injective _ he
    simpa [hz] using hh.eigenvectorBasis.orthonormal.norm_eq_one i
  have hx : G *ᵥ x = p • x := hh.mulVec_eigenvectorBasis i
  have hd : defect G *ᵥ x = (p - p * p) • x := by
    rw [defect, sub_mulVec, ← mulVec_mulVec, hx, mulVec_smul, hx, smul_smul, sub_smul]
  have he := congrArg (fun A => A *ᵥ x) hs
  rw [← mulVec_mulVec, smul_mulVec, hd, mulVec_smul, hd, smul_smul, smul_smul] at he
  exact smul_left_injective ℝ hn he

lemma four_values (h : Root r q) (i : Modes) :
    let p := occupations q i
    p = 0 ∨ p = 1 ∨ p = low r q ∨ p = 1 - low r q := by
  intro p
  have hm : (p - p * p) * (p - p * p) = r * q / 5 * (p - p * p) :=
    eigen_eq (candidate_hermitian q) i (defect_square h)
  have h0 : p * (p - 1) * (p - low r q) * (p - (1 - low r q)) = 0 := by
    linear_combination hm + (p * (p - 1)) * (low_bounds h).2.2
  simpa only [mul_eq_zero, sub_eq_zero, or_assoc] using h0

def group (q a : ℝ) : Finset Modes := Finset.univ.filter fun i => occupations q i = a

private lemma sum_groups (h : Root r q) (f : ℝ → ℝ) :
    let a := low r q
    (∑ i, f (occupations q i)) = (group q 0).card * f 0 + (group q 1).card * f 1 +
      (group q a).card * f a + (group q (1 - a)).card * f (1 - a) := by
  intro a
  obtain ⟨hl, hh, _⟩ := low_bounds h
  have ha : a ≠ 0 := hl.ne'
  have hb : a ≠ 1 := by unfold a; linarith
  have hc : 1 - a ≠ 0 := by unfold a; linarith
  have hd : 1 - a ≠ 1 := by unfold a; linarith
  have he : a ≠ 1 - a := by unfold a; linarith
  have hr (c : ℝ) : ((group q c).card : ℝ) * f c =
      ∑ i, if occupations q i = c then f c else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  simp only [hr, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hx : occupations q i = 0 ∨ occupations q i = 1 ∨ occupations q i = a ∨
      occupations q i = 1 - a := four_values h i
  rcases hx with hx | hx | hx | hx <;>
    simp [hx, ha, hb, hc, hd, he, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm he]

theorem multiplicities (h : Root r q) :
    let a := low r q
    (group q 0).card = 2 ∧ (group q 1).card = 2 ∧
      (group q a).card = 2 ∧ (group q (1 - a)).card = 2 := by
  intro a
  let δ := r * q / 5
  have hd : 0 < δ := div_pos h.pos (by norm_num)
  have he : a - a * a = δ := by
    have := (low_bounds h).2.2
    unfold a δ
    linarith
  have he' : (1 - a) - (1 - a) * (1 - a) = δ := by linarith
  have hn : (2 * a - 1) ≠ 0 := by unfold a; linarith [(low_bounds h).2.1]
  obtain ⟨hp, hs, ht⟩ := sums h
  have hc := sum_groups h (fun _ => 1)
  rw [sum_groups h (fun x => x)] at hp
  rw [sum_groups h (fun x => x - x * x)] at hs
  rw [sum_groups h (fun x => x * (x - x * x))] at ht
  dsimp only at hp hs ht hc
  rw [show low r q = a from rfl] at hp hs ht hc
  norm_num [Modes, he, he'] at hp hs ht hc
  rw [← add_mul] at hs
  rw [← mul_assoc, ← mul_assoc, ← add_mul] at ht
  have h4 := mul_right_cancel₀ hd.ne' hs
  have h2 := mul_right_cancel₀ hd.ne' ht
  have hl : ((group q a).card : ℝ) = 2 := by
    apply mul_right_cancel₀ hn
    linear_combination h2 - (1 - a) * h4
  have hh : ((group q (1 - a)).card : ℝ) = 2 := by linarith
  have h1 : ((group q 1).card : ℝ) = 2 := by linarith
  have h0 : ((group q 0).card : ℝ) = 2 := by linarith
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast hl, by exact_mod_cast hh⟩

end
end DFT.Lattice.Bridge.PairedSites.Cooling
