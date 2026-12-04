/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Algebra.MvPolynomial.DividedDifferenceExpr
import QM.ManyBody.Klyachko.Criterion
import QM.ManyBody.SeparatedConfigurations

/-!
# Two fermions in four orbitals

## Main results

* `exists_rdm1_iff_paired_four_modes` characterizes the pure spectra by two equal pairs.
* `exists_rdm1_of_klyachko_four_modes` constructs a pure realization of every spectrum
  satisfying the generalized Pauli tests, including their degenerate endpoints.
* `four_mode_necessity_iff_endpoints` reduces necessity to two specific spectra.
-/

namespace QM.ManyBody.Klyachko

open MvPolynomial Equiv.Perm

private def pairs : Fin 6 → Finset (Fin 4) :=
  ![{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}]

private def pairConfig (k : Fin 6) : QM.ManyBody.Conf 4 2 :=
  ⟨pairs k, (by decide : ∀ i, (pairs i).card = 2) k⟩

private noncomputable def pairOrder : Fin 6 ≃ QM.ManyBody.Conf 4 2 := Equiv.ofBijective pairConfig (by
  simp only [Function.Bijective, Function.Injective, Function.Surjective]
  decide)

private def adj {r : ℕ} (i : Fin r) : AdjacentPair (r + 1) := ⟨(i.castSucc, i.succ), rfl⟩

/-- Reduced word for the first adjacent swap times the longest permutation of six letters. -/
private def firstSchubertWord : List (AdjacentPair 6) :=
  [1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0].map adj

private lemma firstSchubert :
    firstSchubertWord.foldr adjacentDividedDifference
      (∏ k : Fin 6, (X k : MvPolynomial (Fin 6) ℤ) ^ (6 - 1 - k.val)) = X 0 := by
  let e (k : Fin 6) := 6 - 1 - k.val
  let g (k : Fin 6) := if k = 0 then 1 else 0
  have h : lowerStaircase firstSchubertWord e = some g := by decide
  rw [foldr_diff_of_lowerStaircase _ e g h]
  simp [g, pow_ite]

private lemma firstCoefficient :
    schubertCoefficient pairOrder [adj (1 : Fin 3)] firstSchubertWord = 1 := by
  simp only [schubertCoefficient, firstSchubert, bind₁_X_right, List.foldr_cons, List.foldr_nil]
  change constantCoeff (adjacentDividedDifference (adj (1 : Fin 3))
    (∑ i ∈ ({0, 1} : Finset (Fin 4)), X i)) = 1
  have h : ∑ i ∈ ({0, 1} : Finset (Fin 4)), (X i : MvPolynomial (Fin 4) ℤ) = X 0 + X 1 := by
    norm_num
  rw [h]
  let p : DividedDifferenceExpr (Fin 4) := .add (.var 0) (.var 1)
  change constantCoeff (adjacentDividedDifference _ p.denote) = 1
  rw [← DividedDifferenceExpr.denote_diff, ← DividedDifferenceExpr.atZero_eq]
  decide

private lemma four_mode_cut {n : Fin 4 → ℝ} (hk : SatisfiesKlyachko (by decide : 2 ≤ 4) n) :
    n 0 + n 2 ≤ 1 := by
  let v := Equiv.swap (1 : Fin 4) 2
  let w := Equiv.swap (0 : Fin 6) 1
  have hlen : inversionCount v = inversionCount w := by decide
  have hv : IsReducedWord [adj (1 : Fin 3)] v := by unfold IsReducedWord; decide
  have hw : IsReducedWord firstSchubertWord (w⁻¹ * Fin.revPerm) := by unfold IsReducedWord; decide
  have bound (m : ℝ) (hm : 0 ≤ m) : (m + 4) * n 0 + (m + 2) * n 2 + n 1 ≤ m + 5 := by
    let a : Fin 4 → ℝ := ![m + 4, m + 2, 1, 0]
    have ha : StrictAnti a := by
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro i
      fin_cases i <;> norm_num [a]
      linarith
    have ho : StrictAnti (fun k => ∑ i ∈ pairs k, a i) := by
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro k; fin_cases k <;> norm_num [pairs, a] <;> linarith
    have H := hk a ha pairOrder ho v w hlen _ _ hv hw (firstCoefficient.trans_ne one_ne_zero)
    change (∑ i, a i * n (v i)) ≤ ∑ i ∈ pairs (w.symm 0), a i at H
    norm_num [a, v, w, pairs, Equiv.swap_apply_def, Fin.sum_univ_succ, add_assoc] at H ⊢
    exact H
  by_contra! h
  obtain ⟨m, hm⟩ := exists_nat_gt ((5 - 4 * n 0 - 2 * n 2 - n 1) / (n 0 + n 2 - 1))
  have hlt := (div_lt_iff₀ (sub_pos.mpr h)).mp hm
  linarith [bound m (Nat.cast_nonneg _)]

private lemma paired_of_cut {n : Fin 4 → ℝ} (hn : Antitone n) (hs : ∑ i, n i = 2)
    (hc : n 0 + n 2 ≤ 1) : n 0 = n 1 ∧ n 2 = n 3 := by
  have h01 := hn (by decide : (0 : Fin 4) ≤ 1)
  have h23 := hn (by decide : (2 : Fin 4) ≤ 3)
  simp [Fin.sum_univ_succ] at hs
  constructor <;> linarith

/-- Two fermions in four orbitals have a pure realization exactly when their ordered
occupations come in equal pairs. The realizing superposition uses just the two
disjoint determinants formed by the pairs. -/
theorem exists_rdm1_iff_paired_four_modes (n : Fin 4 → ℝ) (hn : Antitone n)
    (hb : ∀ i, n i ∈ Set.Icc (0 : ℝ) 1) (hs : ∑ i, n i = 2) :
    (∃ Ψ : Fock 4, IsNState 2 Ψ ∧ rdm1 Ψ = Matrix.diagonal (fun i => (n i : ℂ))) ↔
      n 0 = n 1 ∧ n 2 = n 3 := by
  constructor
  · rintro ⟨Ψ, hΨ, hd⟩
    have h := min_occupation_le_sum_holes hΨ hd {0} (by decide)
      (i := 1) (j := 2) (by decide) (by decide) (by decide)
    rw [min_eq_right (hn (by decide : (1 : Fin 4) ≤ 2)), Finset.sum_singleton] at h
    exact paired_of_cut hn hs (by linarith)
  · rintro ⟨h01, h23⟩
    let c : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
    let p : Fin 2 → ℝ := ![n 0, n 2]
    have hp : ∀ k, 0 ≤ p k := by intro k; fin_cases k <;> apply (hb _).1
    have hs' : ∑ k, p k = 1 := by
      simp [Fin.sum_univ_succ] at hs
      simp [p, Fin.sum_univ_succ]
      linarith
    obtain ⟨Ψ, hΨ, hd, _⟩ :=
      exists_rdm1_of_separated_configs c (N := 2) (by decide) (by decide) p hp hs'
    refine ⟨Ψ, hΨ, hd.trans ?_⟩
    congr 1
    funext i
    fin_cases i <;> simp [Fin.sum_univ_succ, p, c, h01, h23]

/-- At filling (2,4) the generalized Pauli inequalities are sufficient for a pure
realization. The Schubert test on the second determinant weight forces the pair equalities. -/
theorem exists_rdm1_of_klyachko_four_modes (n : Fin 4 → ℝ) (hn : Antitone n)
    (hb : ∀ i, n i ∈ Set.Icc (0 : ℝ) 1) (hs : ∑ i, n i = 2)
    (hk : SatisfiesKlyachko (by decide : 2 ≤ 4) n) :
    ∃ Ψ : Fock 4, IsNState 2 Ψ ∧ rdm1 Ψ = Matrix.diagonal (fun i => (n i : ℂ)) :=
  (exists_rdm1_iff_paired_four_modes n hn hb hs).mpr (paired_of_cut hn hs (four_mode_cut hk))

/-- The Schubert necessity implication at filling (2,4) reduces to its
values at the determinant and the uniformly occupied spectrum. -/
theorem four_mode_necessity_iff_endpoints :
    (∀ n : Fin 4 → ℝ, Antitone n → (∀ i, n i ∈ Set.Icc (0 : ℝ) 1) → ∑ i, n i = 2 →
      (∃ Ψ : Fock 4, IsNState 2 Ψ ∧ rdm1 Ψ = Matrix.diagonal (fun i => (n i : ℂ))) →
        SatisfiesKlyachko (by decide : 2 ≤ 4) n) ↔
      SatisfiesKlyachko (by decide : 2 ≤ 4) ![1, 1, 0, 0] ∧
        SatisfiesKlyachko (by decide : 2 ≤ 4) (fun _ => 1 / 2) := by
  let d : Fin 4 → ℝ := ![1, 1, 0, 0]
  let u : Fin 4 → ℝ := fun _ => 1 / 2
  constructor
  · intro H
    have test (n : Fin 4 → ℝ) (hn : Antitone n) (hb : ∀ i, n i ∈ Set.Icc (0 : ℝ) 1)
        (hs : ∑ i, n i = 2) (hp : n 0 = n 1 ∧ n 2 = n 3) :=
      H n hn hb hs ((exists_rdm1_iff_paired_four_modes n hn hb hs).mpr hp)
    constructor
    · apply test d
      · apply Fin.antitone_iff_succ_le.mpr
        intro i; fin_cases i <;> norm_num [d]
      · intro i; fin_cases i <;> norm_num [d, Set.mem_Icc]
      · norm_num [d, Fin.sum_univ_succ]
      · exact ⟨rfl, rfl⟩
    · apply test u
      · exact antitone_const
      · intro i; norm_num [u, Set.mem_Icc]
      · norm_num [u, Fin.sum_univ_succ]
      · exact ⟨rfl, rfl⟩
  · rintro ⟨hd, hu⟩ n hn hb hs hp
    obtain ⟨h01, h23⟩ := (exists_rdm1_iff_paired_four_modes n hn hb hs).mp hp
    have h02 := hn (by decide : (0 : Fin 4) ≤ 2)
    have ht : 0 ≤ 2 * n 2 := mul_nonneg (by norm_num) (hb 2).1
    have hsum : (n 0 - n 2) + 2 * n 2 = 1 := by
      simp [Fin.sum_univ_succ] at hs
      linarith
    have he : (n 0 - n 2) • d + (2 * n 2) • u = n := by
      funext i
      fin_cases i <;> simp [d, u, h01, h23] <;> ring
    rw [← he]
    exact convex_satisfiesKlyachko (by decide : 2 ≤ 4) (x := d) hd (y := u) hu
      (sub_nonneg.mpr h02) ht hsum

end QM.ManyBody.Klyachko
