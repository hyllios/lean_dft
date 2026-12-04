/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Algebra.MvPolynomial.DividedDifferenceExpr
import QM.ManyBody.Klyachko.Criterion

/-!
# Generalized Pauli constraints in three orbitals

## Main results

* `pureFermionCriterion_three_modes` proves that the three-orbital Schubert tests characterize
  pure representability for one and two fermions.
-/

namespace QM.ManyBody.Klyachko

open MvPolynomial Equiv.Perm

private abbrev Expr := DividedDifferenceExpr (Fin 3)
private abbrev Word := List (AdjacentPair 3)
private abbrev Perm := Equiv.Perm (Fin 3)

private def leftPair : AdjacentPair 3 := ⟨(0, 1), rfl⟩
private def rightPair : AdjacentPair 3 := ⟨(1, 2), rfl⟩

private def words : ℕ → List Word
  | 0 => [[]]
  | k + 1 => (words k).map (leftPair :: ·) ++ (words k).map (rightPair :: ·)

private lemma mem_words (w : Word) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons t w ih =>
    have ht : ∀ t : AdjacentPair 3, t = leftPair ∨ t = rightPair := by decide
    rcases ht t with rfl | rfl <;> simp [words, ih]

private def wordPerm (w : Word) : Perm := (w.map fun t => Equiv.swap t.val.1 t.val.2).prod

private def subsetExpr (hole : Bool) : Fin 3 → Expr :=
  if hole then ![.add (.var 0) (.var 1), .add (.var 0) (.var 2), .add (.var 1) (.var 2)]
  else DividedDifferenceExpr.var

private def top : Expr := .mul (.mul (.var 0) (.var 0)) (.var 1)

private def coefficient (hole : Bool) (vw sw : Word) : ℤ :=
  (vw.foldr DividedDifferenceExpr.diff
    ((sw.foldr DividedDifferenceExpr.diff top).subst (subsetExpr hole))).atZero

private lemma coefficient_eq {N : ℕ} (hole : Bool) (order : Fin 3 ≃ QM.ManyBody.Conf 3 N)
    (h : ∀ k, (subsetExpr hole k).denote = ∑ i ∈ (order k).val, X i) (vw sw : Word) :
    coefficient hole vw sw = schubertCoefficient order vw sw := by
  have htop : top.denote = ∏ k : Fin 3, X k ^ (3 - 1 - k.val) := by
    simp [top, DividedDifferenceExpr.denote, Fin.prod_univ_succ, pow_two]
  simp [coefficient, schubertCoefficient, DividedDifferenceExpr.atZero_eq,
    DividedDifferenceExpr.denote_foldr_diff, DividedDifferenceExpr.denote_subst, htop, h]

private def orbitPerm (hole : Bool) (w : Perm) : Perm :=
  if hole then Fin.revPerm * w * Fin.revPerm else w

-- The two simple reflections give eight length-three strings and four possible splits.
private lemma coefficient_table :
    ∀ b : Bool, ∀ k : Fin 4, ∀ vw ∈ words k.val, ∀ sw ∈ words (3 - k.val),
      coefficient b vw sw ≠ 0 →
        wordPerm vw = orbitPerm b (Fin.revPerm * (wordPerm sw)⁻¹) := by decide

private lemma perm_of_coefficient (b : Bool) (v w : Perm)
    (hlen : inversionCount v = inversionCount w)
    (vw sw : Word) (hv : IsReducedWord vw v) (hw : IsReducedWord sw (w⁻¹ * Fin.revPerm))
    (hc : coefficient b vw sw ≠ 0) : v = orbitPerm b w := by
  have hlen3 : ∀ w : Perm, inversionCount w + inversionCount (w⁻¹ * Fin.revPerm) = 3 := by decide
  have hsum : vw.length + sw.length = 3 := by rw [hv.2, hw.2, hlen, hlen3]
  let k : Fin 4 := ⟨vw.length, by omega⟩
  have hsw : sw ∈ words (3 - k.val) := by
    change sw ∈ words (3 - vw.length)
    rw [show 3 - vw.length = sw.length by omega]
    exact mem_words sw
  have he := coefficient_table b k vw (mem_words vw) sw hsw hc
  have pv : wordPerm vw = v := hv.1
  have pw : wordPerm sw = w⁻¹ * Fin.revPerm := hw.1
  simpa [pv, pw, mul_assoc] using he

private def filling (hole : Bool) : ℕ := if hole then 2 else 1

private def configs (hole : Bool) : Fin 3 → Finset (Fin 3) :=
  if hole then ![{0, 1}, {0, 2}, {1, 2}] else fun k => {k}

private def config (hole : Bool) (k : Fin 3) : QM.ManyBody.Conf 3 (filling hole) :=
  ⟨configs hole k, by revert hole k; decide⟩

private noncomputable def canonicalOrder (hole : Bool) : Fin 3 ≃ QM.ManyBody.Conf 3 (filling hole) :=
  Equiv.ofBijective (config hole) (by
    simp only [Function.Bijective, Function.Injective, Function.Surjective]
    revert hole
    decide)

private lemma subsetExpr_denote (b : Bool) (k : Fin 3) :
    (subsetExpr b k).denote = ∑ i ∈ configs b k, X i := by
  cases b <;> fin_cases k <;> norm_num [subsetExpr, configs, DividedDifferenceExpr.denote]

private lemma canonical_strict (b : Bool) {a : Fin 3 → ℝ} (ha : StrictAnti a) :
    StrictAnti (fun k => ∑ i ∈ configs b k, a i) := by
  have h01 := ha (by decide : (0 : Fin 3) < 1)
  have h12 := ha (by decide : (1 : Fin 3) < 2)
  apply Fin.strictAnti_iff_succ_lt.mpr
  intro i
  cases b <;> fin_cases i <;> norm_num [configs] <;> linarith

private lemma eq_order_of_strict {ι : Type*} (o p : Fin 3 ≃ ι) (f : ι → ℝ)
    (ho : StrictAnti (fun k => f (o k))) (hp : StrictAnti (fun k => f (p k))) : o = p := by
  have hm : StrictMono (fun k => p.symm (o k)) := by
    intro i j hij
    apply hp.lt_iff_gt.mp
    simpa using ho hij
  ext i
  exact p.symm_apply_eq.mp (hm.apply_eq (x := i))

private lemma test_bound (b : Bool) {n : Fin 3 → ℝ}
    (hNd : filling b ≤ 3) (hk : SatisfiesKlyachko hNd n) :
    2 * n 2 + n 1 ≤ if b then 1 else 0 := by
  let a : Fin 3 → ℝ := ![2, 1, 0]
  have ha : StrictAnti a := by
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro i; fin_cases i <;> norm_num [a]
  let vw : Word := [leftPair, rightPair, leftPair]
  have hv : IsReducedWord vw (Fin.revPerm : Perm) := by unfold IsReducedWord; decide
  have hw : IsReducedWord [] ((Fin.revPerm : Perm)⁻¹ * Fin.revPerm) := by
    unfold IsReducedWord; decide
  have hc : coefficient b vw [] ≠ 0 :=
    (by decide : ∀ b, coefficient b [leftPair, rightPair, leftPair] [] ≠ 0) b
  rw [coefficient_eq b (canonicalOrder b) (subsetExpr_denote b)] at hc
  have bound : ∑ i, a i * n (Fin.revPerm i) ≤
      ∑ i ∈ configs b ((Fin.revPerm : Perm).symm 0), a i := by
    cases b <;> exact hk a ha (canonicalOrder _) (canonical_strict _ ha) Fin.revPerm Fin.revPerm
      rfl vw [] hv hw hc
  cases b <;> simpa [a, configs, Fin.sum_univ_succ, Fin.revPerm, Fin.rev] using bound

private lemma state_bound (b : Bool) {n : Fin 3 → ℝ} (hn : Antitone n)
    (hb : ∀ i, n i ∈ Set.Icc (0 : ℝ) 1) {Ψ : Fock 3} (hΨ : IsNState (filling b) Ψ)
    (hd : rdm1 Ψ = Matrix.diagonal fun i => (n i : ℂ)) :
    2 * n 2 + n 1 ≤ if b then 1 else 0 := by
  have h12 := hn (by decide : (1 : Fin 3) ≤ 2)
  cases b with
  | false =>
    have h := min_occupation_le_sum_holes hΨ hd ∅ (by decide)
      (i := 0) (j := 1) (by simp) (by simp) (by decide)
    simp only [min_eq_right (hn (by decide : (0 : Fin 3) ≤ 1)), Finset.sum_empty] at h
    change 2 * n 2 + n 1 ≤ 0
    linarith
  | true =>
    have h := occupation_le_sum_compl hΨ hd Finset.univ (by decide)
      (l := n 2) (fun i _ => hn (Fin.le_last i))
    simp only [Finset.compl_univ, Finset.sum_empty] at h
    change 2 * n 2 + n 1 ≤ 1
    linarith [(hb 1).2]

private lemma spectrum_of_bound (b : Bool) {n : Fin 3 → ℝ} (hb : ∀ i, n i ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∑ i, n i = filling b) (h : 2 * n 2 + n 1 ≤ if b then 1 else 0) :
    ∀ i, n i = if i ∈ configs b 0 then 1 else 0 := by
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  simp only [Set.mem_Icc] at h0 h1 h2
  intro i
  cases b <;> fin_cases i <;> norm_num [configs, filling, Fin.sum_univ_succ] at * <;> linarith

private lemma all_tests (b : Bool) (hNd : filling b ≤ 3) {n : Fin 3 → ℝ}
    (hn : ∀ i, n i = if i ∈ configs b 0 then 1 else 0) : SatisfiesKlyachko hNd n := by
  have mem : ∀ (b : Bool) (w : Perm) (i : Fin 3),
      orbitPerm b w i ∈ configs b 0 ↔ i ∈ configs b (w.symm 0) := by decide
  have ht (a : Fin 3 → ℝ) (ha : StrictAnti a) (o : Fin 3 ≃ QM.ManyBody.Conf 3 (filling b))
      (ho : StrictAnti (fun k => ∑ i ∈ (o k).val, a i)) (v w : Perm)
      (hlen : inversionCount v = inversionCount w) (vw sw : Word) (hv : IsReducedWord vw v)
      (hw : IsReducedWord sw (w⁻¹ * Fin.revPerm)) (hc : schubertCoefficient o vw sw ≠ 0) :
      ∑ i, a i * n (v i) ≤ ∑ i ∈ (o (w.symm 0)).val, a i := by
    have he := eq_order_of_strict o (canonicalOrder b) (fun c => ∑ i ∈ c.val, a i)
      ho (canonical_strict b ha)
    subst o
    rw [← coefficient_eq b _ (subsetExpr_denote b)] at hc
    rw [perm_of_coefficient b v w hlen vw sw hv hw hc]
    change _ ≤ ∑ i ∈ configs b (w.symm 0), a i
    simp only [hn, mul_ite, mul_one, mul_zero, mem, Finset.sum_ite_mem, Finset.univ_inter, le_refl]
  cases b <;> exact fun a ha o ho v w hlen vw sw hv hw hc => ht a ha o ho v w hlen vw sw hv hw hc

private lemma interior_criterion (b : Bool) (hNd : filling b ≤ 3) (n : Fin 3 → ℝ)
    (hn : Antitone n) (hb : ∀ i, n i ∈ Set.Icc (0 : ℝ) 1) (hs : ∑ i, n i = filling b) :
    (∃ Ψ : Fock 3, IsNState (filling b) Ψ ∧ rdm1 Ψ = Matrix.diagonal (fun i => (n i : ℂ))) ↔
      SatisfiesKlyachko hNd n := by
  constructor
  · rintro ⟨Ψ, hΨ, hd⟩
    exact all_tests b hNd (spectrum_of_bound b hb hs (state_bound b hn hb hΨ hd))
  · intro hk
    have h := spectrum_of_bound b hb hs (test_bound b hNd hk)
    let s := configs b 0
    refine ⟨EuclideanSpace.single s 1, ?_, ?_⟩
    · exact (config b 0).property ▸ isNState_single s
    · rw [rdm1_single]
      congr 1
      funext i
      by_cases hi : i ∈ configs b 0 <;> simp [h, s, hi]

/-- In three orbitals the generalized Pauli tests are necessary and sufficient for
every positive filling. The one- and two-fermion spectra are respectively (1,0,0) and (1,1,0). -/
theorem pureFermionCriterion_three_modes {N : ℕ} (hN : 0 < N) (hNd : N ≤ 3)
    (n : Fin 3 → ℝ) (hn : Antitone n) (hb : ∀ i, n i ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∑ i, n i = N) :
    (∃ Ψ : Fock 3, IsNState N Ψ ∧ rdm1 Ψ = Matrix.diagonal (fun i => (n i : ℂ))) ↔
      SatisfiesKlyachko hNd n := by
  interval_cases N
  · exact interior_criterion false hNd n hn hb hs
  · exact interior_criterion true hNd n hn hb hs
  · exact pureFermionCriterion_full (fun i => (hb i).2) hs

end QM.ManyBody.Klyachko
