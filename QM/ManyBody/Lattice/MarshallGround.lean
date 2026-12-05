/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.Gibbs
import QM.Finite.GroundState
import Mathlib.Analysis.Matrix.Order

/-!
# Real ground vectors of sign-transformed Hamiltonians

## Main results

* `real_ground_data` gives a real eigenvector at the complex ground energy and its variational bound.
* `abs_eigen_of_nonpos` takes the coordinatewise absolute value of a lowest eigenvector
  when the off-diagonal entries are nonpositive.
-/

namespace QM.ManyBody.Marshall

open Matrix QM.Finite
open scoped MatrixOrder ComplexOrder

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Complex matrix of a Hamiltonian whose entries in the configuration basis are real. -/
abbrev complexMatrix (H : Matrix C C ℝ) : Matrix C C ℂ := H.map (fun x => (x : ℂ))

lemma complex_eigen_parts {H : Matrix C C ℝ} {e : ℝ} {z : C → ℂ}
    (hz : complexMatrix H *ᵥ z = (e : ℂ) • z) :
    H *ᵥ (fun i => (z i).re) = e • (fun i => (z i).re) ∧
    H *ᵥ (fun i => (z i).im) = e • (fun i => (z i).im) := by
  constructor <;> funext i
  · simpa [complexMatrix, mulVec, dotProduct, Complex.re_sum, Complex.mul_re] using
      congrArg Complex.re (congrFun hz i)
  · simpa [complexMatrix, mulVec, dotProduct, Complex.im_sum, Complex.mul_im] using
      congrArg Complex.im (congrFun hz i)

lemma complexify_eigen {H : Matrix C C ℝ} {e : ℝ} {u : C → ℝ} (hu : H *ᵥ u = e • u) :
    complexMatrix H *ᵥ (fun i => (u i : ℂ)) = (e : ℂ) • (fun i => (u i : ℂ)) := by
  funext i
  simpa [complexMatrix, mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hu i)

/-- The finite-dimensional spectral ground energy of a real symmetric Hamiltonian bounds
all real trial energies and admits a nonzero real eigenvector. -/
theorem real_ground_data [Nonempty C] {H : Matrix C C ℝ} (hH : H.IsSymm) :
    let e := groundEnergy (complexMatrix H)
    (∀ v, e * (v ⬝ᵥ v) ≤ qf H v) ∧ ∃ v : C → ℝ, v ≠ 0 ∧ H *ᵥ v = e • v := by
  let K := complexMatrix H
  let e := groundEnergy K
  have hK : K.IsHermitian := by
    ext i j
    simpa [K, complexMatrix, conjTranspose_apply] using congrArg Complex.ofReal (hH.apply i j)
  have he := groundEnergy_eq hK
  change e = _ at he
  constructor
  · have hl (x : ℝ) (hx : x ∈ spectrum ℝ K) : e ≤ x := by
      rw [hK.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      rw [he]
      exact Finset.inf'_le _ (Finset.mem_univ i)
    have hps : (K - algebraMap ℝ (Matrix C C ℂ) e).PosSemidef := nonneg_iff_posSemidef.mp
      (sub_nonneg.mpr (algebraMap_le_of_le_spectrum hl hK.isSelfAdjoint))
    intro v
    have h := hps.re_dotProduct_nonneg (fun i => (v i : ℂ))
    rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, dotProduct_sub] at h
    change e * (v ⬝ᵥ v) ≤ qf H v
    simpa [K, complexMatrix, qf, mulVec, dotProduct, Complex.re_sum, Complex.mul_re,
      Complex.sub_re, Finset.mul_sum, mul_left_comm e, sub_nonneg] using h
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hK.eigenvalues
    have hz := hK.mulVec_eigenvectorBasis i
    rw [← he.trans hi] at hz
    let z : C → ℂ := ⇑(hK.eigenvectorBasis i)
    have hparts := complex_eigen_parts (H := H) (z := z) (e := e) (by
      change K *ᵥ (hK.eigenvectorBasis i).ofLp = (e : ℂ) • (hK.eigenvectorBasis i).ofLp
      funext j
      simpa [Pi.smul_apply, Complex.real_smul] using congrFun hz j)
    by_cases hr : (fun i => (z i).re) = 0
    · refine ⟨_, ?_, hparts.2⟩
      intro him
      apply (hK.eigenvectorBasis.toBasis.ne_zero i)
      apply PiLp.ext
      intro j
      apply Complex.ext
      · exact congrFun hr j
      · exact congrFun him j
    · exact ⟨_, hr, hparts.1⟩

/-- Site-dependent real sign change of a vector. -/
def twist (ε v : C → ℝ) (i : C) := ε i * v i

/-- Matrix in the sign-changed basis. -/
def signedMatrix (H : Matrix C C ℝ) (ε : C → ℝ) : Matrix C C ℝ := fun i j => ε i * H i j * ε j

lemma twist_twice (ε : C → ℝ) (hε : ∀ i, ε i ^ 2 = 1) (v : C → ℝ) :
    twist ε (twist ε v) = v := by
  funext i
  simp [twist, ← mul_assoc, ← sq, hε]

lemma twist_dot (ε : C → ℝ) (hε : ∀ i, ε i ^ 2 = 1) (v w : C → ℝ) :
    twist ε v ⬝ᵥ twist ε w = v ⬝ᵥ w := by
  apply Finset.sum_congr rfl
  intro i _
  change (ε i * v i) * (ε i * w i) = v i * w i
  linear_combination v i * w i * hε i

lemma signed_mulVec (H : Matrix C C ℝ) (ε v : C → ℝ) :
    signedMatrix H ε *ᵥ v = twist ε (H *ᵥ twist ε v) := by
  funext i
  simp only [signedMatrix, twist, mulVec, dotProduct, Finset.mul_sum, mul_assoc]

lemma signed_isSymm {H : Matrix C C ℝ} (hH : H.IsSymm) (ε : C → ℝ) :
    (signedMatrix H ε).IsSymm := by
  ext i j
  change ε j * H j i * ε i = ε i * H i j * ε j
  rw [hH.apply]; ring

lemma signed_bound {H : Matrix C C ℝ} {e : ℝ} (hb : ∀ v, e * (v ⬝ᵥ v) ≤ qf H v)
    (ε : C → ℝ) (hε : ∀ i, ε i ^ 2 = 1) (v : C → ℝ) : e * (v ⬝ᵥ v) ≤ qf (signedMatrix H ε) v := by
  have h := hb (twist ε v)
  rw [twist_dot ε hε] at h
  unfold qf at h ⊢
  rw [signed_mulVec]
  simpa only [twist_dot ε hε, twist_twice ε hε] using
    h.trans_eq (twist_dot ε hε (twist ε v) (H *ᵥ twist ε v)).symm

lemma signed_eigen_iff {H : Matrix C C ℝ} (ε : C → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (v : C → ℝ) (e : ℝ) : signedMatrix H ε *ᵥ v = e • v ↔ H *ᵥ twist ε v = e • twist ε v := by
  have hs (w : C → ℝ) : twist ε (e • w) = e • twist ε w := by
    funext i; exact mul_left_comm _ _ _
  rw [signed_mulVec]
  constructor
  · intro h
    simpa only [twist_twice ε hε, hs] using congrArg (twist ε) h
  · intro h
    rw [h, hs, twist_twice ε hε]

private lemma qf_abs_le {K : Matrix C C ℝ} (hoff : ∀ i j, i ≠ j → K i j ≤ 0) (v : C → ℝ) :
    qf K (fun i => |v i|) ≤ qf K v := by
  simp only [qf, dotProduct, mulVec, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases he : i = j
  · subst j
    rw [mul_left_comm, ← abs_mul, abs_mul_self, mul_left_comm]
  · rw [mul_left_comm, ← abs_mul, mul_left_comm (v i)]
    exact mul_le_mul_of_nonpos_left (le_abs_self _) (hoff i j he)

/-- Absolute value preserves the ground eigenvalue for a real matrix with nonpositive
off-diagonal entries. The variational bound applies even before normalizing the vector. -/
theorem abs_eigen_of_nonpos {K : Matrix C C ℝ} (hK : K.IsSymm)
    (hoff : ∀ i j, i ≠ j → K i j ≤ 0) {e : ℝ} (hb : ∀ w, e * (w ⬝ᵥ w) ≤ qf K w)
    {v : C → ℝ} (hv : K *ᵥ v = e • v) :
    K *ᵥ (fun i => |v i|) = e • (fun i => |v i|) := by
  let w := fun i => |v i|
  have hw : w ⬝ᵥ w = v ⬝ᵥ v := by simp [w, dotProduct, abs_mul_abs_self]
  have hq : qf K w = e * (w ⬝ᵥ w) := by
    apply le_antisymm _ (hb w)
    calc qf K w ≤ qf K v := qf_abs_le hoff v
      _ = _ := by rw [qf, hv, dotProduct_smul, smul_eq_mul, hw]
  by_cases hz : w = 0
  · change K *ᵥ w = e • w; rw [hz, mulVec_zero, smul_zero]
  have hg : IsGroundState K w := ⟨hz, fun u => by
    rw [hq]
    have hn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_right (hb u) hn]⟩
  have hn : w ⬝ᵥ w ≠ 0 := by
    intro h; exact hz (dotProduct_self_eq_zero.mp h)
  simpa only [hq, mul_div_cancel_right₀ e hn] using isGroundState_eigen hK hg

/-- A zero of a nonnegative eigenvector propagates through a strictly negative off-diagonal entry. -/
lemma zero_of_negative_bond {K : Matrix C C ℝ} (hoff : ∀ i j, i ≠ j → K i j ≤ 0)
    {w : C → ℝ} (hw : ∀ i, 0 ≤ w i) {e : ℝ} (he : K *ᵥ w = e • w)
    {i j : C} (hij : K i j < 0) (hi : w i = 0) : w j = 0 := by
  have hsum : ∑ k, K i k * w k = 0 := by simpa [mulVec, dotProduct, hi] using congrFun he i
  have hn (k : C) (_ : k ∈ Finset.univ) : K i k * w k ≤ 0 := by
    by_cases hk : i = k
    · subst k; simp [hi]
    · exact mul_nonpos_of_nonpos_of_nonneg (hoff i k hk) (hw k)
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos hn).mp hsum j (Finset.mem_univ j))).resolve_left hij.ne

end QM.ManyBody.Marshall
