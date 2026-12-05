/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.OneMode

/-!
# Determinant Green functions for diagonal Hamiltonians

## Main results

* `greenMat_detKet_diagonal` evaluates each entry from the addition or removal energy
  of the corresponding mode.
-/

namespace QM.Green
open Matrix QM.ManyBody Complex
noncomputable section

/-- The normalized Fock basis vector of one occupation configuration. -/
abbrev detKet {M : ℕ} (s : Finset (Fin M)) : Fock M := EuclideanSpace.single s 1

/-- A zero-energy state whose single-particle excitations have opposite eigenvalues
has a diagonal retarded Green matrix. -/
lemma greenMat_diagonal_of_eigen_zero {M : ℕ} {H : FockOp M} (hH : H.IsHermitian) {Ψ : Fock M}
    (hn : ‖Ψ‖ = 1) (h0 : toFockCLM H Ψ = (0 : ℂ) • Ψ) (w : Fin M → ℝ)
    (hp : ∀ i, toFockCLM H (creOp i Ψ) = (w i : ℂ) • creOp i Ψ)
    (hm : ∀ i, toFockCLM H (annOp i Ψ) = ((-w i : ℝ) : ℂ) • annOp i Ψ)
    {z : ℂ} (hz : 0 < z.im) :
    greenMat H Ψ z = diagonal fun i => (z - w i)⁻¹ := by
  ext i j
  have hcar := congrArg (fun T : Fock M →L[ℂ] Fock M => inner ℂ Ψ (T Ψ)) (annOp_mul_creOp_add i j)
  simp only [_root_.add_apply, mul_apply_eq_comp, inner_add_right] at hcar
  have hg (t : ℝ) (ht : 0 < t) : greenRet H Ψ i j t =
      -I * ∑ _ : Unit, (if i = j then (1 : ℂ) else 0) * Complex.exp (-I * (w i : ℂ) * t) := by
    rw [greenRet, ite_eq_left ht, Fintype.sum_unique, _root_.add_apply, inner_add_right]
    change -I * (inner ℂ Ψ (evol H (-t) (annOp i (evol H t (creOp j Ψ)))) +
      inner ℂ Ψ (creOp j (evol H (-t) (annOp i (evol H t Ψ))))) = _
    have hzero : toFockCLM H Ψ = ((0 : ℝ) : ℂ) • Ψ := h0
    rw [inner_evol_of_eigen hH hzero, inner_annOp, inner_evol_of_eigen hH (hp i),
      evol_apply_of_eigen hzero]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_mul, one_smul]
    rw [evol_apply_of_eigen (hm i), map_smul, inner_smul_right, ← inner_annOp]
    push_cast
    rw [show -(t : ℂ) * I * (w i : ℂ) = -I * w i * t by ring,
      show -(-(t : ℂ)) * I * -(w i : ℂ) = -I * w i * t by ring, ← mul_add, hcar]
    split_ifs <;> simp [inner_self_eq_norm_sq_to_K, hn]
  have h := greenZ_eq_sum_of_greenRet (fun _ : Unit => if i = j then (1 : ℂ) else 0)
    (fun _ => w i) hg hz
  change greenZ H Ψ i j z = _
  simpa [diagonal_apply, div_eq_mul_inv, ite_mul] using h

/-- Creation on a determinant ket. -/
lemma creOp_detKet {M : ℕ} (i : Fin M) (s : Finset (Fin M)) :
    creOp i (detKet s) = if i ∉ s then jwSign i s • detKet (insert i s) else 0 := by
  change toFockCLM _ (WithLp.toLp 2 (Pi.single s 1)) = _
  rw [toEuclideanCLM_toLp, cre_mulVec_single]
  split_ifs <;> rfl

/-- Annihilation on a determinant ket. -/
lemma annOp_detKet {M : ℕ} (i : Fin M) (s : Finset (Fin M)) :
    annOp i (detKet s) = if i ∈ s then jwSign i (s.erase i) • detKet (s.erase i) else 0 := by
  change toFockCLM _ (WithLp.toLp 2 (Pi.single s 1)) = _
  rw [toEuclideanCLM_toLp, ann_mulVec_single]
  split_ifs <;> rfl


/-- In a determinant, each mode has one pole, the energy with that orbital occupied
minus the energy with it empty. -/
theorem greenMat_detKet_diagonal {M : ℕ} {H : FockOp M} (e : Finset (Fin M) → ℝ)
    (hH : H.IsHermitian) (he : ∀ s, toFockCLM H (detKet s) = (e s : ℂ) • detKet s)
    (s : Finset (Fin M)) {z : ℂ} (hz : 0 < z.im) :
    greenMat H (detKet s) z = diagonal fun i => (z - (e (insert i s) - e (s.erase i) : ℝ))⁻¹ := by
  let K := H + ((-e s : ℝ) : ℂ) • 1
  have hk : K.IsHermitian := hH.add (by simp [Matrix.IsHermitian])
  have eig (t : Finset (Fin M)) : toFockCLM K (detKet t) = ((e t - e s : ℝ) : ℂ) • detKet t := by
    simp only [K, map_add, map_smul, map_one, _root_.add_apply, _root_.smul_apply,
      _root_.one_apply_eq_self, he, ← add_smul]
    push_cast
    rw [sub_eq_add_neg]
  rw [← greenMat_add_const hH (-e s)]
  apply greenMat_diagonal_of_eigen_zero hk (by simp [detKet]) (by simpa using eig s) _ _ _ hz
  · intro i
    by_cases hi : i ∈ s
    · simp [creOp_detKet, hi]
    · rw [creOp_detKet, ite_eq_left hi, map_smul, eig, Finset.erase_eq_of_notMem hi, smul_comm]
  · intro i
    by_cases hi : i ∈ s
    · rw [annOp_detKet, ite_eq_left hi, map_smul, eig, Finset.insert_eq_of_mem hi, neg_sub,
        smul_comm]
    · simp [annOp_detKet, hi]

end
end QM.Green
