/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Klyachko.AlgebraicFlags

/-!
# Verifying orbital weights one row at a time

## Main results

* `hasOrbitalWeight_of_rows` reduces a triangular transformation law to
  the action of matrices that replace a single row of the identity.
-/

namespace QM.ManyBody.Klyachko

open Matrix

/-- A lower triangular matrix is a product of single-row replacements of the identity
in increasing row order. A scalar transformation law on these factors gives the full
orbital weight. -/
theorem hasOrbitalWeight_of_rows {d N : ℕ} (P : MvPolynomial (Conf d N) ℂ) (k : Fin d → ℕ)
    (row : ∀ (i : Fin d) (v : Fin d → ℂ), (∀ j, i < j → v j = 0) → ∀ z : Fock d,
      sectorEval P (modeRotOp ((1 : Matrix _ _ ℂ).updateRow i v) z) = v i ^ k i * sectorEval P z) :
    HasOrbitalWeight P k := by
  intro b hl _ z _
  let M (m : ℕ) : Matrix (Fin d) (Fin d) ℂ := of fun i =>
    if i.val < m then b i else (1 : Matrix (Fin d) (Fin d) ℂ) i
  have step (i : Fin d) : M (i.val + 1) = M i.val * (1 : Matrix _ _ ℂ).updateRow i (b i) := by
    ext a j
    by_cases h : a < i
    · have h' : a.val < i.val := h
      have h'' : a.val < i.val + 1 := by omega
      change M (i.val + 1) a j = ∑ s, M i.val a s * ((1 : Matrix _ _ ℂ).updateRow i (b i)) s j
      simp only [M, of_apply, h', h'', ↓reduceIte]
      conv_lhs => rw [← Matrix.mul_one b, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : s = i
      · simp [hs, hl h]
      · rw [updateRow_ne hs]
    · have h' : ¬ a.val < i.val := h
      simp only [Matrix.mul_apply, M, of_apply, h', ↓reduceIte, Matrix.one_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
      by_cases hi : a = i
      · subst a
        simp
      · have hh : ¬ a.val < i.val + 1 := by have := Fin.val_ne_of_ne hi; omega
        simp [hh, hi]
  have induction_step (m : ℕ) (hm : m ≤ d) (z : Fock d) :
      sectorEval P (modeRotOp (M m) z) =
        (∏ i : Fin d, if i.val < m then b i i ^ k i else 1) * sectorEval P z := by
    induction m generalizing z with
    | zero =>
      have he : M 0 = 1 := by ext; simp [M]
      simp [he, modeRotOp_one_apply]
    | succ m ih =>
      let i : Fin d := ⟨m, by omega⟩
      change sectorEval P (modeRotOp (M (i.val + 1)) z) = _
      rw [step]
      rw [modeRotOp_mul_arbitrary, _root_.mul_apply_eq_comp, ih (by omega),
        row i _ (fun j h => hl h), ← mul_assoc]
      congr 1
      have split (j : Fin d) : (if j.val < m + 1 then b j j ^ k j else 1) =
          (if j.val < m then b j j ^ k j else 1) * (if j = i then b i i ^ k i else 1) := by
        by_cases h : j = i
        · subst j; simp [i]
        · have ne : j.val ≠ m := Fin.val_ne_of_ne (show j ≠ i from h)
          by_cases h' : j.val < m <;> simp [h, h', show (j.val < m + 1) ↔ j.val < m by omega]
      simp only [split, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
      rfl
  have he : M d = b := by ext i; simp [M]
  simpa only [he, Fin.isLt, ↓reduceIte] using induction_step d le_rfl z

end QM.ManyBody.Klyachko
