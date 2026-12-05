/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Klyachko.SixOrbitalBasis

/-!
# Four Schubert tests for the Borland–Dennis constraints

## Main results

* `borlandDennis_of_satisfiesKlyachko` extracts all three pair equalities and
  the remaining occupation inequality from the general Schubert tests.
-/

namespace QM.ManyBody.Klyachko

open MvPolynomial Equiv.Perm

open SixOrbital

private def adj (i : Fin 5) : AdjacentPair 6 := ⟨(i.castSucc, i.succ), rfl⟩

-- The first three words send the first two positions to the three complementary
-- pairs. The last sends the first three positions to 0,1,3.
private def word (t : Fin 4) : List (AdjacentPair 6) :=
  (![([4,3,2,1] : List (Fin 5)), [0,3,2,1], [1,0,2,1], [2]] t).map adj

private def cut (t : Fin 4) : Fin 20 := if t = 3 then 1 else 4

private def wall (t : Fin 4) (i : Fin 6) : ℚ := if i.val < (if t = 3 then 3 else 2) then 1 else 0

private def factor (i : Fin 6) : DividedDifferenceExpr (Fin 6) :=
  .add (.add (.var 0) (.var 1)) (.var i)

private def columnExpr (t : Fin 4) : DividedDifferenceExpr (Fin 6) :=
  if t = 3 then factor 2 else .mul (.mul (.mul (factor 2) (factor 3)) (factor 4)) (factor 5)

private lemma column_denote (t : Fin 4) : (columnExpr t).denote =
    ∏ k ∈ Finset.Iio (cut t), ∑ i ∈ (tripleOrder k).val, (X i : MvPolynomial (Fin 6) ℤ) := by
  have one : Finset.Iio (1 : Fin 20) = {0} := by decide
  have four : Finset.Iio (4 : Fin 20) = {0,1,2,3} := by decide
  change _ = ∏ k ∈ Finset.Iio (cut t), ∑ i ∈ triples k, _
  by_cases h : t = 3 <;>
    norm_num [columnExpr, cut, h, one, four, triples, modes, factor,
      DividedDifferenceExpr.denote] <;> ring

private lemma four_tests {n : Fin 6 → ℝ} (hn : SatisfiesKlyachko (by decide : 3 ≤ 6) n)
    (t : Fin 4) :
    ∑ i, ((wall t i : ℚ) : ℝ) * n (wordPermutation (word t) i) ≤
      ((∑ i ∈ triples (cut t), wall t i : ℚ) : ℝ) := by
  let u : Fin 6 → ℚ := ![1132,1116,1008,4,2,1]
  have hu : StrictAnti u := by decide
  have hou : StrictAnti (fun k => ∑ i ∈ (tripleOrder k).val, u i) := by
    change StrictAnti (fun k => ∑ i ∈ triples k, u i)
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro k
    fin_cases k <;> norm_num [triples, modes, u]
  have ha : Antitone (wall t) := (by decide : ∀ t, Antitone (wall t)) t
  have hoa : Antitone (fun k => ∑ i ∈ (tripleOrder k).val, wall t i) := by
    change Antitone (fun k => ∑ i ∈ triples k, wall t i)
    apply Fin.antitone_iff_succ_le.mpr
    intro k
    by_cases h : t = 3 <;> fin_cases k <;> norm_num [triples, modes, wall, h] <;> decide
  let v := wordPermutation (word t)
  have hr : IsReducedWord (word t) v :=
    ⟨rfl, (by decide : ∀ t, (word t).length = inversionCount (wordPermutation (word t))) t⟩
  have hl : inversionCount v = inversionCount (cut t).cycleRange := by
    rw [← hr.2, inversionCount_eq_sum_digit]
    simp only [inversionDigit_cycleRange, Finset.sum_boole]
    have he : (Finset.univ.filter fun k => k < cut t) = Finset.Iio (cut t) := by ext; simp
    rw [he, Fin.card_Iio]
    exact (by decide : ∀ t, (word t).length = (cut t).val) t
  obtain ⟨sw, hsw, hcol⟩ := exists_reducedWord_column (cut t)
  have hcoeff : schubertCoefficient tripleOrder (word t) sw = 1 := by
    simp only [schubertCoefficient, hcol, map_prod, bind₁_X_right, ← column_denote,
      ← DividedDifferenceExpr.denote_foldr_diff, ← DividedDifferenceExpr.atZero_eq]
    exact (by decide : ∀ t, ((word t).foldr DividedDifferenceExpr.diff (columnExpr t)).atZero = 1) t
  have H := test_le_on_chamber_wall (by decide : 3 ≤ 6) hn tripleOrder u (wall t) hu hou ha hoa
    v (cut t).cycleRange hl (word t) sw hr hsw (hcoeff.trans_ne one_ne_zero)
  have hfirst : (cut t).cycleRange.symm ⟨0, by decide⟩ = cut t := Fin.cycleRange_symm_zero _
  change (∑ i, (wall t i : ℝ) * n (v i)) ≤
    ∑ i ∈ triples ((cut t).cycleRange.symm ⟨0, by decide⟩), (wall t i : ℝ) at H
  rw [hfirst] at H
  simpa only [Rat.cast_sum] using H

/-- At filling $(3,6)$ four Schubert coefficients of value one imply all of the
Borland–Dennis constraints for a trace-three spectrum. -/
theorem borlandDennis_of_satisfiesKlyachko {n : Fin 6 → ℝ} (hs : ∑ i, n i = 3)
    (hn : SatisfiesKlyachko (by decide : 3 ≤ 6) n) :
    (n 0 + n 5 = 1 ∧ n 1 + n 4 = 1 ∧ n 2 + n 3 = 1) ∧ n 3 ≤ n 4 + n 5 := by
  have H := four_tests hn
  let perm : Fin 4 → Fin 6 → Fin 6 :=
    ![![0,5,1,2,3,4], ![1,4,0,2,3,5], ![2,3,0,1,4,5], ![0,1,3,2,4,5]]
  have he (t : Fin 4) (i : Fin 6) : wordPermutation (word t) i = perm t i :=
    (by decide : ∀ t i, wordPermutation (word t) i = perm t i) t i
  simp only [he] at H
  have H₀ := H 0
  have H₁ := H 1
  have H₂ := H 2
  have H₃ := H 3
  norm_num [wall, cut, triples, modes, perm, Fin.sum_univ_succ] at H₀ H₁ H₂ H₃ hs
  have c₁ : (({0,2,3} : Finset (Fin 6)).filter fun i => i.val ≤ 1).card = 1 := by decide
  have c₂ : (({0,1,3} : Finset (Fin 6)).filter fun i => i.val < 3).card = 2 := by decide
  rw [c₁] at H₀ H₁ H₂
  rw [c₂] at H₃
  norm_num at H₀ H₁ H₂ H₃
  exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩

end QM.ManyBody.Klyachko
