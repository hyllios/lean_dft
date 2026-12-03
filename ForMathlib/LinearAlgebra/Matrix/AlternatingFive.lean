/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination

/-!
# Common kernels of alternating five-dimensional matrices

## Main results

* `exists_common_kernel` gives a shared null vector for two alternating forms whose
  exterior product vanishes. In coordinates this condition says that the vector of signed
  principal Pfaffians is additive on the two forms.
-/

namespace Matrix.AlternatingFive

variable {K : Type*} [Field K]

/-- Alternating matrix with its ten upper triangular entries in lexicographic order. -/
def ofCoeffs (a : Fin 10 → K) : Matrix (Fin 5) (Fin 5) K :=
  !![0, a 0, a 1, a 2, a 3; -a 0, 0, a 4, a 5, a 6; -a 1, -a 4, 0, a 7, a 8;
    -a 2, -a 5, -a 7, 0, a 9; -a 3, -a 6, -a 8, -a 9, 0]

/-- Signed Pfaffians of the four-dimensional principal submatrices, in omitted-index order. -/
def pfaffianVector (a : Fin 10 → K) : Fin 5 → K :=
  ![a 4 * a 9 - a 5 * a 8 + a 6 * a 7, -(a 1 * a 9 - a 2 * a 8 + a 3 * a 7),
    a 0 * a 9 - a 2 * a 6 + a 3 * a 5, -(a 0 * a 8 - a 1 * a 6 + a 3 * a 4),
    a 0 * a 7 - a 1 * a 5 + a 2 * a 4]

private lemma ofCoeffs_pfaffianVector (a : Fin 10 → K) :
    ofCoeffs a *ᵥ pfaffianVector a = 0 := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, ofCoeffs, pfaffianVector, Fin.sum_univ_succ] <;> ring

private lemma pfaffianVector_cross [CharZero K] {a b : Fin 10 → K}
    (h : pfaffianVector (a + b) = pfaffianVector a + pfaffianVector b) :
    ofCoeffs a *ᵥ pfaffianVector b = 0 ∧ ofCoeffs b *ᵥ pfaffianVector a = 0 := by
  have hsub : pfaffianVector (a - b) = pfaffianVector a + pfaffianVector b := by
    funext i
    have hh := congrFun h i
    fin_cases i <;> simp [pfaffianVector] at hh ⊢ <;> linear_combination -hh
  have expand (f g : Fin 10 → K) : ofCoeffs (f + g) = ofCoeffs f + ofCoeffs g := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ofCoeffs] <;> ring
  have sub (f g : Fin 10 → K) : ofCoeffs (f - g) = ofCoeffs f - ofCoeffs g := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ofCoeffs] <;> ring
  have hp := ofCoeffs_pfaffianVector (a + b)
  have hm := ofCoeffs_pfaffianVector (a - b)
  rw [expand, h, add_mulVec, mulVec_add, mulVec_add, ofCoeffs_pfaffianVector,
    ofCoeffs_pfaffianVector, zero_add, add_zero] at hp
  rw [sub, hsub, sub_mulVec, mulVec_add, mulVec_add, ofCoeffs_pfaffianVector,
    ofCoeffs_pfaffianVector, zero_add, add_zero] at hm
  -- Polarization leaves twice the mixed term.
  have he := sub_eq_zero.mp hm
  rw [← he] at hp
  have hz : (2 : K) • (ofCoeffs a *ᵥ pfaffianVector b) = 0 := by rwa [two_smul]
  have hzero := (smul_eq_zero.mp hz).resolve_left two_ne_zero
  exact ⟨hzero, he ▸ hzero⟩

private def leftIndex : Fin 10 → Fin 5 := ![0, 0, 0, 0, 1, 1, 1, 2, 2, 3]
private def rightIndex : Fin 10 → Fin 5 := ![1, 2, 3, 4, 2, 3, 4, 3, 4, 4]

/-- If all principal Pfaffians vanish, the four-index Plücker relation holds in any order. -/
private lemma plucker_zero (a : Fin 10 → K) (h : pfaffianVector a = 0) :
    let A := ofCoeffs a
    ∀ i j k l, A i j * A k l - A i k * A j l + A i l * A j k = 0 := by
  let A := ofCoeffs a
  let P (i j k l : Fin 5) := A i j * A k l - A i k * A j l + A i l * A j k
  have skew (i j) : A i j = -A j i := by
    fin_cases i <;> fin_cases j <;> simp [A, ofCoeffs]
  have diag (i) : A i i = 0 := by fin_cases i <;> rfl
  have swap1 (i j k l) : P i j k l = -P j i k l := by
    dsimp [P]; rw [skew j i]; ring
  have swap2 (i j k l) : P i j k l = -P i k j l := by
    dsimp [P]; rw [skew k j]; ring
  have swap3 (i j k l) : P i j k l = -P i j l k := by
    dsimp [P]; rw [skew l k]; ring
  have sorted (i j k l : Fin 5) (h1 : i ≤ j) (h2 : j ≤ k) (h3 : k ≤ l) : P i j k l = 0 := by
    rcases h1.eq_or_lt with rfl | h1
    · simp [P, diag]; ring
    rcases h2.eq_or_lt with rfl | h2
    · simp [P, diag]
    rcases h3.eq_or_lt with rfl | h3
    · simp [P, diag]
    have hkeys : (i = 1 ∧ j = 2 ∧ k = 3 ∧ l = 4) ∨ (i = 0 ∧ j = 2 ∧ k = 3 ∧ l = 4) ∨
        (i = 0 ∧ j = 1 ∧ k = 3 ∧ l = 4) ∨ (i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 4) ∨
        (i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 3) := by omega
    rcases hkeys with h' | h' | h' | h' | h' <;> rcases h' with ⟨rfl, rfl, rfl, rfl⟩
    all_goals first
      | exact congrFun h 0
      | exact neg_eq_zero.mp (congrFun h 1)
      | exact congrFun h 2
      | exact neg_eq_zero.mp (congrFun h 3)
      | exact congrFun h 4
  -- Adjacent transpositions sort the four labels, changing only the sign.
  let rec reorder (i j k l : Fin 5) : P i j k l = 0 := by
    by_cases h1 : j < i
    · rw [swap1, reorder j i k l, neg_zero]
    by_cases h2 : k < j
    · rw [swap2, reorder i k j l, neg_zero]
    by_cases h3 : l < k
    · rw [swap3, reorder i j l k, neg_zero]
    exact sorted i j k l (le_of_not_gt h1) (le_of_not_gt h2) (le_of_not_gt h3)
  termination_by (i.val, j.val, k.val, l.val)
  decreasing_by all_goals decreasing_tactic
  exact reorder

/-- When all the principal Pfaffians vanish, two rows span the row space. -/
private lemma two_rows_of_pfaffianVector_eq_zero (a : Fin 10 → K) (h : pfaffianVector a = 0) :
    ∃ r s : Fin 5, ∀ x : Fin 5 → K, ofCoeffs a r ⬝ᵥ x = 0 →
      ofCoeffs a s ⬝ᵥ x = 0 → ofCoeffs a *ᵥ x = 0 := by
  by_cases ha : a = 0
  · subst a
    refine ⟨0, 1, fun x _ _ => ?_⟩
    have hz : ofCoeffs (0 : Fin 10 → K) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ofCoeffs]
    rw [hz, zero_mulVec]
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by simpa [funext_iff] using ha
  let A := ofCoeffs a
  let r := leftIndex k
  let s := rightIndex k
  have hp (i j) : a k * A i j = A i s * A r j - A i r * A s j := by
    have pivot : A r s = a k := by fin_cases k <;> rfl
    have skew (u v) : A u v = -A v u := by fin_cases u <;> fin_cases v <;> simp [A, ofCoeffs]
    have hminor := plucker_zero a h r s i j
    change A r s * A i j - A r i * A s j + A r j * A s i = 0 at hminor
    rw [pivot, skew r i, skew s i] at hminor
    linear_combination hminor
  refine ⟨r, s, fun x hr hs => ?_⟩
  ext i
  apply (mul_left_cancel₀ hk)
  change a k * (∑ j, A i j * x j) = a k * 0
  simp_rw [Finset.mul_sum, ← mul_assoc, hp, sub_mul, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum]
  change A i s * (A r ⬝ᵥ x) - A i r * (A s ⬝ᵥ x) = _
  rw [hr, hs]; ring

/-- Vanishing of the mixed Pfaffians gives a common nonzero vector in the two kernels. -/
theorem exists_common_kernel [CharZero K] (a b : Fin 10 → K)
    (h : pfaffianVector (a + b) = pfaffianVector a + pfaffianVector b) :
    ∃ x : Fin 5 → K, x ≠ 0 ∧ ofCoeffs a *ᵥ x = 0 ∧ ofCoeffs b *ᵥ x = 0 := by
  obtain ⟨hab, hba⟩ := pfaffianVector_cross h
  by_cases ha : pfaffianVector a = 0
  · by_cases hb : pfaffianVector b = 0
    · obtain ⟨i, j, hA⟩ := two_rows_of_pfaffianVector_eq_zero a ha
      obtain ⟨k, l, hB⟩ := two_rows_of_pfaffianVector_eq_zero b hb
      let F : Matrix (Fin 4) (Fin 5) K := ![ofCoeffs a i, ofCoeffs a j, ofCoeffs b k, ofCoeffs b l]
      obtain ⟨x, hx, hFx⟩ : ∃ x ≠ 0, F *ᵥ x = 0 := by
        by_contra! h
        have hinj := LinearMap.ker_eq_bot.mp (ker_mulVecLin_eq_bot_iff.mpr (fun x hx =>
          by_contra fun hn => h x hn hx))
        have := LinearMap.finrank_le_finrank_of_injective hinj
        simp at this
      exact ⟨x, hx, hA x (congrFun hFx 0) (congrFun hFx 1),
        hB x (congrFun hFx 2) (congrFun hFx 3)⟩
    · exact ⟨_, hb, hab, ofCoeffs_pfaffianVector b⟩
  · exact ⟨_, ha, ofCoeffs_pfaffianVector a, hba⟩

end Matrix.AlternatingFive
