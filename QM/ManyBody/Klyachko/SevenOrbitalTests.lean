/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Klyachko.SevenOrbitalBasis

/-!
# Four Schubert tests at filling $(3,7)$

Each of Klyachko's four inequalities for three fermions in seven orbitals is the wall test
of the indicator of the first four orbitals, with cutoff at the fifth determinant. The
Schubert polynomial is the product of the four leading determinant weights, and each
coefficient equals one.

## Main results

* `klyachko_seven_of_satisfiesKlyachko` extracts the four inequalities from the general
  Schubert tests.
-/

namespace QM.ManyBody.Klyachko

open MvPolynomial Equiv.Perm

open SevenOrbital

private def adj (i : Fin 6) : AdjacentPair 7 := ⟨(i.castSucc, i.succ), rfl⟩

-- Reduced words of the four Grassmannian permutations sending the first four positions
-- to `{0,1,3,6}`, `{0,1,4,5}`, `{1,2,3,4}` and `{0,2,3,5}`.
private def word (t : Fin 4) : List (AdjacentPair 7) :=
  (![([2,5,4,3] : List (Fin 6)), [3,2,4,3], [0,1,2,3], [1,2,4,3]] t).map adj

private def wall (i : Fin 7) : ℚ := if i.val < 4 then 1 else 0

private def factor (a b c : Fin 7) : DividedDifferenceExpr (Fin 7) :=
  .add (.add (.var a) (.var b)) (.var c)

private def columnExpr : DividedDifferenceExpr (Fin 7) :=
  .mul (.mul (.mul (factor 0 1 2) (factor 0 1 3)) (factor 0 2 3)) (factor 1 2 3)

private lemma column_denote : columnExpr.denote =
    ∏ k ∈ Finset.Iio (4 : Fin 35), ∑ i ∈ (tripleOrder k).val, (X i : MvPolynomial (Fin 7) ℤ) := by
  have four : Finset.Iio (4 : Fin 35) = {0,1,2,3} := by decide
  change _ = ∏ k ∈ Finset.Iio (4 : Fin 35), ∑ i ∈ triples k, _
  norm_num [columnExpr, four, triples, modes, factor, DividedDifferenceExpr.denote]
  ring

private lemma four_tests {n : Fin 7 → ℝ} (hn : SatisfiesKlyachko (by decide : 3 ≤ 7) n)
    (t : Fin 4) :
    ∑ i, ((wall i : ℚ) : ℝ) * n (wordPermutation (word t) i) ≤
      ((∑ i ∈ triples 4, wall i : ℚ) : ℝ) := by
  let u : Fin 7 → ℚ := ![1064, 1032, 1016, 1008, 4, 2, 1]
  have hu : StrictAnti u := by decide
  have hou : StrictAnti (fun k => ∑ i ∈ (tripleOrder k).val, u i) := by
    change StrictAnti (fun k => ∑ i ∈ triples k, u i)
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro k
    fin_cases k <;> norm_num [triples, modes, u]
  have ha : Antitone wall := by decide
  have hoa : Antitone (fun k => ∑ i ∈ (tripleOrder k).val, wall i) := by
    change Antitone (fun k => ∑ i ∈ triples k, wall i)
    apply Fin.antitone_iff_succ_le.mpr
    intro k
    fin_cases k <;> norm_num [triples, modes, wall] <;> decide
  let v := wordPermutation (word t)
  have hr : IsReducedWord (word t) v :=
    ⟨rfl, (by decide : ∀ t, (word t).length = inversionCount (wordPermutation (word t))) t⟩
  have hl : inversionCount v = inversionCount (4 : Fin 35).cycleRange := by
    rw [← hr.2, inversionCount_eq_sum_digit]
    simp only [inversionDigit_cycleRange, Finset.sum_boole]
    have he : (Finset.univ.filter fun k => k < (4 : Fin 35)) = Finset.Iio 4 := by ext; simp
    rw [he, Fin.card_Iio]
    exact (by decide : ∀ t, (word t).length = 4) t
  obtain ⟨sw, hsw, hcol⟩ := exists_reducedWord_column (4 : Fin 35)
  have hcoeff : schubertCoefficient tripleOrder (word t) sw = 1 := by
    simp only [schubertCoefficient, hcol, map_prod, bind₁_X_right, ← column_denote,
      ← DividedDifferenceExpr.denote_foldr_diff, ← DividedDifferenceExpr.atZero_eq]
    exact (by decide : ∀ t, ((word t).foldr DividedDifferenceExpr.diff columnExpr).atZero = 1) t
  have H := test_le_on_chamber_wall (by decide : 3 ≤ 7) hn tripleOrder u wall hu hou ha hoa
    v (4 : Fin 35).cycleRange hl (word t) sw hr hsw (hcoeff.trans_ne one_ne_zero)
  have hfirst : (4 : Fin 35).cycleRange.symm ⟨0, by decide⟩ = 4 := Fin.cycleRange_symm_zero _
  change (∑ i, (wall i : ℝ) * n (v i)) ≤
    ∑ i ∈ triples ((4 : Fin 35).cycleRange.symm ⟨0, by decide⟩), (wall i : ℝ) at H
  rw [hfirst] at H
  simpa only [Rat.cast_sum] using H

/-- At filling $(3,7)$ four Schubert coefficients of value one give Klyachko's four
inequalities. -/
theorem klyachko_seven_of_satisfiesKlyachko {n : Fin 7 → ℝ}
    (hn : SatisfiesKlyachko (by decide : 3 ≤ 7) n) :
    n 0 + n 1 + n 3 + n 6 ≤ 2 ∧ n 0 + n 1 + n 4 + n 5 ≤ 2 ∧
      n 1 + n 2 + n 3 + n 4 ≤ 2 ∧ n 0 + n 2 + n 3 + n 5 ≤ 2 := by
  have H := four_tests hn
  let perm : Fin 4 → Fin 7 → Fin 7 :=
    ![![0,1,3,6,2,4,5], ![0,1,4,5,2,3,6], ![1,2,3,4,0,5,6], ![0,2,3,5,1,4,6]]
  have he (t : Fin 4) (i : Fin 7) : wordPermutation (word t) i = perm t i :=
    (by decide : ∀ t i, wordPermutation (word t) i = perm t i) t i
  simp only [he] at H
  have H₀ := H 0
  have H₁ := H 1
  have H₂ := H 2
  have H₃ := H 3
  have c : (({0, 1, 4} : Finset (Fin 7)).filter fun i => i.val < 4).card = 2 := by decide
  norm_num [wall, triples, modes, perm, Fin.sum_univ_succ, c] at H₀ H₁ H₂ H₃
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end QM.ManyBody.Klyachko
