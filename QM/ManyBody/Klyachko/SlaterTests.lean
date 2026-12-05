/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Algebra.MvPolynomial.PairShuffle
import ForMathlib.Algebra.MvPolynomial.SchubertVanishing
import QM.ManyBody.Klyachko.Criterion
import QM.ManyBody.QuasiFree

/-!
# Schubert tests for Slater determinant occupations

The sorted one-body spectrum of a Slater determinant is one on the first `N` orbitals
and zero on the rest. The proof tests the Schubert coefficient on distinct orbital
labels whose sum over the occupied orbitals vanishes.

## Main results

* `satisfiesKlyachko_slater` proves every test for this spectrum at arbitrary filling.
* `satisfiesKlyachko_slaterState` applies it to the natural occupations in any orbital basis.
-/

namespace QM.ManyBody.Klyachko

open Equiv.Perm MvPolynomial

/-- For at least one subword, every determinant above the Schubert cutoff has
nonzero label sum. The orbital labels may be any distinct integers. -/
theorem exists_subword_nonzero {d N : ℕ} (hNd : N ≤ d)
    (label : Fin d → ℤ) (hinj : Function.Injective label)
    (o : Fin (d.choose N) ≃ QM.ManyBody.Conf d N) (w : Equiv.Perm (Fin (d.choose N)))
    (vw sw) (hw : IsReducedWord sw (w⁻¹ * Fin.revPerm))
    (hc : schubertCoefficient o vw sw ≠ 0) :
    ∃ q, q.Sublist vw ∧ ∀ k < w.symm ⟨0, Nat.choose_pos hNd⟩,
      (∑ i ∈ (o k).val, label (wordPermutation q i)) ≠ 0 := by
  let D := d.choose N
  let first : Fin D := ⟨0, Nat.choose_pos hNd⟩
  let last := first.rev
  let top := ∏ k : Fin D, (X k : MvPolynomial (Fin D) ℤ) ^ (D - 1 - k.val)
  let P := sw.foldr adjacentDividedDifference top
  let F := bind₁ (fun k => ∑ i ∈ (o k).val, X i) P
  let x (i : Fin d) := Polynomial.C (label i) * Polynomial.X
  have hx : Function.Injective x := by
    intro i j h
    apply hinj
    simpa [x, Polynomial.coeff_C_mul_X] using congrArg (fun p : Polynomial ℤ => p.coeff 1) h
  obtain ⟨q, hq, hne⟩ := exists_sublist_eval_ne_zero Polynomial.C F vw x hx
    (eval_line_ne_zero label _ hc)
  refine ⟨q, hq, ?_⟩
  intro k hk hz
  have ht (i : Fin D) (hi : i < last) : (X i : MvPolynomial (Fin D) ℤ) ∣ top := by
    have H : D - 1 - i.val ≠ 0 := by
      have := last.isLt
      change i.val < last.val at hi
      omega
    exact (dvd_pow_self _ H).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  have hdvd : X k ∣ P := X_dvd_foldr_of_lt_last_image top last
    (fun i => by change i.val ≤ D - (first.val + 1); dsimp [first]; omega) ht hw k
    (by simpa [last, first] using hk)
  obtain ⟨G, hG⟩ := hdvd
  apply hne
  change eval₂Hom Polynomial.C (x ∘ wordPermutation q) (bind₁ _ P) = 0
  rw [eval₂Hom_bind₁, hG, map_mul, eval₂Hom_X', map_sum]
  simp only [eval₂Hom_X', Function.comp_apply, x, ← Finset.sum_mul, ← map_sum, hz, map_zero,
    zero_mul]

/-- Deleting reflections from a reduced word increases each prefix sum of ordered weights. -/
theorem subword_prefixWeight_le {d : ℕ} (a : Fin d → ℝ) (ha : Antitone a)
    {l q : List (AdjacentPair d)} {v : Equiv.Perm (Fin d)}
    (hr : IsReducedWord l v) (hq : q.Sublist l) (m : ℕ) :
    (∑ i ∈ orbitalPrefix d m, a (v.symm i)) ≤
      ∑ i ∈ orbitalPrefix d m, a ((wordPermutation q).symm i) := by
  let b (u : Equiv.Perm (Fin d)) (k : Fin d) : ℝ := if (u k).val < m then 1 else 0
  have hs (u : Equiv.Perm (Fin d)) : ∑ i, b u i = (orbitalPrefix d m).card := by
    rw [← Equiv.sum_comp u.symm (b u)]
    simp [b, orbitalPrefix]
  have hw (u : Equiv.Perm (Fin d)) : ∑ i, a i * b u i = ∑ i ∈ orbitalPrefix d m, a (u.symm i) := by
    rw [← Equiv.sum_comp u.symm (fun i => a i * b u i)]
    simp [b, orbitalPrefix, Finset.sum_filter, mul_ite]
  rw [← hw, ← hw]
  apply test_le_of_prefix ha ((hs _).trans (hs _).symm)
  intro j
  simpa only [b, Finset.sum_boole, Nat.cast_le] using
    (show (((Finset.Iic j).filter (fun k => (v k).val < m)).card : ℝ) ≤
      (((Finset.Iic j).filter (fun k => (wordPermutation q k).val < m)).card : ℝ) by
      exact_mod_cast subword_prefix_count hr hq j m)

/-- Distinct integer labels can be centered to sum to zero on any chosen determinant. -/
lemma exists_injective_label_sum_zero {d : ℕ} (A : Finset (Fin d)) :
    ∃ label : Fin d → ℤ, Function.Injective label ∧ ∑ i ∈ A, label i = 0 := by
  let total : ℤ := ∑ i ∈ A, (i.val : ℤ)
  let scale : ℤ := if A.card = 0 then 1 else (A.card : ℤ)
  let label (i : Fin d) : ℤ := scale * i.val - total
  have hscale : scale ≠ 0 := by by_cases h : A.card = 0 <;> simp [scale, h]
  have hinj : Function.Injective label := by
    intro i j h
    apply Fin.ext
    exact_mod_cast mul_left_cancel₀ hscale (sub_left_inj.mp h)
  refine ⟨label, hinj, ?_⟩
  simp only [label, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul]
  change scale * total - (A.card : ℤ) * total = 0
  by_cases hN : A.card = 0
  · simp [Finset.card_eq_zero.mp hN, scale, total]
  · simp [scale, hN]

/-- The ordered occupations of a Slater determinant satisfy every generalized Pauli
inequality for every number of particles and orbitals, including the vacuum. -/
theorem satisfiesKlyachko_slater {d N : ℕ} (hNd : N ≤ d) :
    SatisfiesKlyachko hNd (fun i => if i.val < N then 1 else 0) := by
  classical
  let A := orbitalPrefix d N
  have hcA : A.card = N := card_orbitalPrefix hNd
  obtain ⟨label, hinj, hz⟩ := exists_injective_label_sum_zero A
  intro a ha o
  dsimp only
  intro ho v w _ vw sw hv hw hc
  obtain ⟨q, hq, hnz⟩ := exists_subword_nonzero hNd label hinj o w vw sw hw hc
  let u := wordPermutation q
  let c : QM.ManyBody.Conf d N := ⟨A.map u.symm.toEmbedding, by simpa using hcA⟩
  let cut := w.symm ⟨0, Nat.choose_pos hNd⟩
  have hcut : cut ≤ o.symm c := by
    apply le_of_not_gt
    intro h
    apply hnz _ h
    simpa [c, u, Finset.sum_map] using hz
  have hbound := ho.antitone hcut
  change (∑ i ∈ (o (o.symm c)).val, a i) ≤ ∑ i ∈ (o cut).val, a i at hbound
  rw [o.apply_symm_apply] at hbound
  calc
    ∑ i, a i * (if (v i).val < N then 1 else 0) = ∑ i ∈ A, a (v.symm i) := by
      rw [← Equiv.sum_comp v.symm (fun i => a i * (if (v i).val < N then 1 else 0))]
      simp [A, orbitalPrefix, Finset.sum_filter, mul_ite]
    _ ≤ ∑ i ∈ A, a (u.symm i) := subword_prefixWeight_le a ha.antitone hv hq N
    _ ≤ _ := by simpa [c, Finset.sum_map] using hbound

/-- The natural occupations of a Slater state in any orbital basis pass all the tests. -/
theorem satisfiesKlyachko_slaterState {d : ℕ} {u : Matrix (Fin d) (Fin d) ℂ}
    (hu : u ∈ Matrix.unitaryGroup (Fin d) ℂ) (s : Finset (Fin d)) :
    SatisfiesKlyachko (show s.card ≤ d by simpa using s.card_le_univ) (fun i =>
      (rdm1_isHermitian (slaterState u s)).eigenvalues₀
        (Fin.cast (Fintype.card_fin d).symm i)) := by
  classical
  let n (i : Fin d) :=
    (rdm1_isHermitian (slaterState u s)).eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm i)
  have hn : Antitone n := fun _ _ h => (rdm1_isHermitian _).eigenvalues₀_antitone h
  obtain ⟨v, hv, hd⟩ := exists_sorted_natural_orbitals (slaterState u s)
  change rdm1 (modeRotOp v (slaterState u s)) = Matrix.diagonal (fun i => (n i : ℂ)) at hd
  have rot : slaterState (v * u) s = modeRotOp v (slaterState u s) := by
    simp only [slaterState, modeRotOp_mul hv, _root_.mul_apply_eq_comp]
  rw [← rot] at hd
  obtain ⟨_, hp, ht⟩ := rdm1_slater_proj ((Matrix.unitaryGroup _ ℂ).mul_mem hv hu) s
  rw [hd] at hp ht
  have binary (i : Fin d) : n i = 0 ∨ n i = 1 := by
    rw [Matrix.diagonal_mul_diagonal] at hp
    have H := congrArg (fun A : Matrix (Fin d) (Fin d) ℂ => (A i i).re) hp
    have hi : n i * n i = n i := by simpa [Complex.mul_re] using H
    rcases mul_eq_zero.mp (show n i * (n i - 1) = 0 by linear_combination hi) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  let occupied := Finset.univ.filter (fun i => n i = 1)
  have occ (i) : n i = if i ∈ occupied then 1 else 0 := by
    rcases binary i with h | h <;> simp [occupied, h]
  have hcard : occupied.card = s.card := by
    simp only [Matrix.trace_diagonal] at ht
    have ht' : ∑ i, n i = (s.card : ℝ) := by exact_mod_cast ht
    simpa only [occ, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one, Nat.cast_inj] using ht'
  have mem_iff (i : Fin d) : i ∈ occupied ↔ i.val < s.card := by
    constructor
    · intro hi
      have hsub : Finset.Iic i ⊆ occupied := by
        intro j hj
        have hji := hn (Finset.mem_Iic.mp hj)
        have hi' := (Finset.mem_filter.mp hi).2
        rcases binary j with h | h
        · linarith
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have h := Finset.card_le_card hsub
      rw [Fin.card_Iic, hcard] at h
      omega
    · contrapose!
      intro hi
      have hsub : occupied ⊆ Finset.Iio i := by
        intro j hj
        apply Finset.mem_Iio.mpr
        by_contra! h
        have H := hn h
        have hj' := (Finset.mem_filter.mp hj).2
        have hi' : n i ≠ 1 := by simpa [occupied] using hi
        rcases binary i with h | h
        · linarith
        · contradiction
      simpa only [Fin.card_Iio, hcard] using Finset.card_le_card hsub
  change SatisfiesKlyachko _ n
  have he : n = fun i => if i.val < s.card then 1 else 0 := by
    funext i
    simpa only [mem_iff] using occ i
  rw [he]
  exact satisfiesKlyachko_slater _

end QM.ManyBody.Klyachko
