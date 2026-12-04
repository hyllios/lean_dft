/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Algebra.MvPolynomial.SchubertVanishing
import QM.ManyBody.Klyachko.TwoFermionCriterion
import QM.ManyBody.Klyachko.TwoFermionMultiplicity

/-!
# Necessity of all Schubert tests for two fermions

## Main results

* `satisfiesKlyachko_of_two_fermions` proves necessity in every orbital dimension.
* `pureFermionCriterion_two_fermions` gives the full two-fermion criterion.
-/

namespace QM.ManyBody.Klyachko
open Equiv.Perm MvPolynomial

/-- Distinct integer labels with opposite signs on consecutive complete pairs. -/
private def label {d : ℕ} (i : Fin d) : ℤ :=
  if i.val % 2 = 0 then (i.val : ℤ) + 1 else -(i.val : ℤ)

private lemma injective_label (d : ℕ) : Function.Injective (label (d := d)) := by
  intro i j h
  apply Fin.ext
  unfold label at h
  split_ifs at h <;> omega

/-- For at least one subword, every determinant above the Schubert cutoff has
nonzero label sum. The integer labels can be chosen independently of the test. -/
private lemma exists_subword_nonzero {d N : ℕ} (hNd : N ≤ d)
    (o : Fin (d.choose N) ≃ DFT.Conf d N) (w : Equiv.Perm (Fin (d.choose N)))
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
    apply injective_label d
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

private def prefixSum {d : ℕ} (f : Fin d → ℝ) (m : ℕ) :=
  ∑ i ∈ orbitalPrefix d m, f i

private lemma prefixSum_succ {d : ℕ} (f : Fin d → ℝ) (i : Fin d) :
    prefixSum f (i.val + 1) = prefixSum f i.val + f i := by
  have he : orbitalPrefix d (i.val + 1) = insert i (orbitalPrefix d i.val) := by
    ext k; simp [orbitalPrefix, Fin.ext_iff]; omega
  unfold prefixSum
  rw [he, Finset.sum_insert (by simp [orbitalPrefix]), add_comm]

private lemma prefixSum_full {d : ℕ} (f : Fin d → ℝ) : prefixSum f d = ∑ i, f i := by
  simp [prefixSum, orbitalPrefix]

private lemma subword_weight {d : ℕ} (a : Fin d → ℝ) (ha : Antitone a)
    {l q : List (AdjacentPair d)} {v : Equiv.Perm (Fin d)}
    (hr : IsReducedWord l v) (hq : q.Sublist l) (m : ℕ) :
    prefixSum (a ∘ v.symm) m ≤ prefixSum (a ∘ (wordPermutation q).symm) m := by
  let b (u : Equiv.Perm (Fin d)) (k : Fin d) : ℝ := if (u k).val < m then 1 else 0
  have hs (u : Equiv.Perm (Fin d)) : ∑ i, b u i = (orbitalPrefix d m).card := by
    rw [← Equiv.sum_comp u.symm (b u)]
    simp [b, orbitalPrefix]
  have hw (u : Equiv.Perm (Fin d)) : ∑ i, a i * b u i = prefixSum (a ∘ u.symm) m := by
    rw [← Equiv.sum_comp u.symm (fun i => a i * b u i)]
    simp [b, prefixSum, orbitalPrefix, Finset.sum_filter, mul_ite]
  rw [← hw, ← hw]
  apply test_le_of_prefix ha ((hs _).trans (hs _).symm)
  intro j
  simpa only [b, Finset.sum_boole, Nat.cast_le] using
    (show (((Finset.Iic j).filter (fun k => (v k).val < m)).card : ℝ) ≤
      (((Finset.Iic j).filter (fun k => (wordPermutation q k).val < m)).card : ℝ) by
      exact_mod_cast subword_prefix_count hr hq j m)

private lemma paired_prefix_bound {d : ℕ} (hNd : 2 ≤ d) (a : Fin d → ℝ) (ha : Antitone a)
    (o : Fin (d.choose 2) ≃ DFT.Conf d 2) (hb : StrictAnti fun k => ∑ i ∈ (o k).val, a i)
    (v : Equiv.Perm (Fin d)) (w : Equiv.Perm (Fin (d.choose 2))) (vw sw)
    (hv : IsReducedWord vw v) (hw : IsReducedWord sw (w⁻¹ * Fin.revPerm))
    (hc : schubertCoefficient o vw sw ≠ 0) (m : ℕ) (hm : 2 * m ≤ d) :
    prefixSum (a ∘ v.symm) (2 * m) ≤ m * ∑ i ∈ (o (w.symm ⟨0, Nat.choose_pos hNd⟩)).val, a i := by
  obtain ⟨q, hq, hlabel⟩ := exists_subword_nonzero hNd o w vw sw hw hc
  apply (subword_weight a ha hv hq _).trans
  let u := wordPermutation q
  let cut := w.symm ⟨0, Nat.choose_pos hNd⟩
  let B := ∑ i ∈ (o cut).val, a i
  change prefixSum (a ∘ u.symm) (2 * m) ≤ m * B
  induction m with
  | zero => simp [prefixSum, orbitalPrefix]
  | succ m ih =>
    let i : Fin d := ⟨2 * m, by omega⟩
    let j : Fin d := ⟨2 * m + 1, by omega⟩
    have hij : u.symm i ≠ u.symm j := u.symm.injective.ne (by
      intro e; have H := congrArg Fin.val e; dsimp [i, j] at H; omega)
    let c : DFT.Conf d 2 := ⟨{u.symm i, u.symm j}, by simp [hij]⟩
    have hcut : cut ≤ o.symm c := le_of_not_gt (fun H => hlabel _ H (by
      rw [o.apply_symm_apply]
      simp [c, hij, u, i, j, label, Nat.add_mod]))
    have hpair := hb.antitone hcut
    change ∑ k ∈ (o (o.symm c)).val, a k ≤ B at hpair
    rw [o.apply_symm_apply] at hpair
    change ∑ k ∈ {u.symm i, u.symm j}, a k ≤ B at hpair
    rw [Finset.sum_pair hij] at hpair
    have h₁ := prefixSum_succ (a ∘ u.symm) i
    have h₂ := prefixSum_succ (a ∘ u.symm) j
    have H := ih (by omega)
    change prefixSum _ (2 * m + 1) = _ + a (u.symm i) at h₁
    change prefixSum _ (2 * m + 1 + 1) = _ + a (u.symm j) at h₂
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, h₂, h₁, Nat.cast_succ, add_mul, one_mul]
    linarith

/-- Summation by parts needs a prefix bound only where the positive occupation drops. -/
private lemma sum_mul_nonpos {d : ℕ} (f n : Fin d → ℝ) (hn : Antitone n)
    (hpos : ∀ i, 0 ≤ n i)
    (hcut : ∀ i, 0 < n i → (∀ j, i < j → n j < n i) → prefixSum f (i.val + 1) ≤ 0) :
    ∑ i, f i * n i ≤ 0 := by
  cases d with
  | zero => simp
  | succ d =>
    let g (i : Fin (d + 1)) := f i * n i
    have H (i : Fin (d + 1)) :
        prefixSum g (i.val + 1) ≤ n i * prefixSum f (i.val + 1) := by
      induction i using Fin.induction with
      | zero =>
        rw [prefixSum_succ g 0, prefixSum_succ f 0]
        simp [prefixSum, orbitalPrefix, g, mul_comm]
      | succ k ih =>
        let i := k.castSucc
        let j := k.succ
        have hle : n j ≤ n i := hn (Fin.castSucc_le_succ k)
        have hmul : n i * prefixSum f (i.val + 1) ≤ n j * prefixSum f (i.val + 1) := by
          rcases hle.eq_or_lt with he | hlt
          · rw [he]
          · apply mul_le_mul_of_nonpos_right hle
            apply hcut i ((hpos j).trans_lt hlt)
            intro l hl
            exact (hn (show j ≤ l by change k.val + 1 ≤ l.val; exact hl)).trans_lt hlt
        have ht := ih.trans hmul
        change prefixSum g (j.val + 1) ≤ n j * prefixSum f (j.val + 1)
        rw [prefixSum_succ, prefixSum_succ, mul_add]
        change prefixSum g (i.val + 1) + f j * n j ≤ _
        exact add_le_add ht (mul_comm _ _).le
    have Hlast := H (Fin.last d)
    have hfin : n (Fin.last d) * prefixSum f ((Fin.last d).val + 1) ≤ 0 := by
      rcases (hpos (Fin.last d)).eq_or_lt with he | hlt
      · rw [← he, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos hlt.le (hcut _ hlt
          (fun j hj => False.elim ((Fin.le_last j).not_gt hj)))
    exact (prefixSum_full g) ▸ Hlast.trans hfin

/-- A normalized pure two-fermion state satisfies every generalized Pauli test for
its ordered diagonal occupations, in every orbital dimension. -/
theorem satisfiesKlyachko_of_two_fermions {d : ℕ} (hNd : 2 ≤ d) {Ψ : Fock d}
    (hΨ : IsNState 2 Ψ) {n : Fin d → ℝ} (hd : rdm1 Ψ = Matrix.diagonal fun i => (n i : ℂ))
    (hn : Antitone n) : SatisfiesKlyachko hNd n := by
  obtain ⟨hbnd, htrace⟩ := occupations_of_diag (hd ▸ rdm1_posSemidef Ψ)
    (hd ▸ one_sub_rdm1_posSemidef hΨ.1) (hd ▸ trace_rdm1 hΨ)
  intro a ha o
  dsimp only
  intro hb v w _ vw sw hv hw hc
  let B := ∑ i ∈ (o (w.symm ⟨0, Nat.choose_pos hNd⟩)).val, a i
  let f (i : Fin d) := a (v.symm i) - B / 2
  have H := sum_mul_nonpos f n hn (fun i => (hbnd i).1) (by
    intro i hi hdrop
    have he : Finset.univ.filter (fun j => n i ≤ n j) = orbitalPrefix d (i.val + 1) := by
      ext k
      simp only [orbitalPrefix, Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
      exact ⟨fun h => le_of_not_gt (fun hk => (hdrop k hk).not_ge h), fun hk => hn hk⟩
    have hc' := card_orbitalPrefix (show i.val + 1 ≤ d from i.isLt)
    have hev := even_card_occupation_superlevel hΨ hd hi
    rw [he, hc'] at hev
    obtain ⟨m, hm⟩ := hev
    have hm' : 2 * m = i.val + 1 := by omega
    have hsum := paired_prefix_bound hNd a ha.antitone o hb v w vw sw hv hw hc m
      (by omega)
    rw [hm'] at hsum
    change prefixSum (a ∘ v.symm) _ ≤ (m : ℝ) * B at hsum
    have hM : ((i.val + 1 : ℕ) : ℝ) = 2 * m := by exact_mod_cast hm'.symm
    simp only [prefixSum, f, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc']
    unfold prefixSum at hsum
    simp only [Function.comp_apply] at hsum
    rw [hM]
    linarith)
  change ∑ i, a i * n (v i) ≤ B
  rw [← Equiv.sum_comp v.symm (fun i => a i * n (v i))]
  simp only [Equiv.apply_symm_apply]
  simp only [f, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, htrace, Nat.cast_ofNat] at H
  linarith

/-- Basis-independent necessity for the decreasing eigenvalues of the one-body density matrix. -/
theorem satisfiesKlyachko_natural_occupations_two_fermions {d : ℕ} (hNd : 2 ≤ d) {Ψ : Fock d}
    (hΨ : IsNState 2 Ψ) : SatisfiesKlyachko hNd (fun i =>
      (rdm1_isHermitian Ψ).eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm i)) := by
  obtain ⟨u, hu, hd⟩ := exists_sorted_natural_orbitals Ψ
  exact satisfiesKlyachko_of_two_fermions hNd (hΨ.modeRotOp hu) hd
    (fun _ _ hij => (rdm1_isHermitian Ψ).eigenvalues₀_antitone hij)

/-- The Altunbulak–Klyachko tests characterize normalized pure two-fermion spectra
for every orbital count, including spectra with zero or repeated occupations. -/
theorem pureFermionCriterion_two_fermions {d : ℕ} (hNd : 2 ≤ d) (n : Fin d → ℝ)
    (hn : Antitone n) (hpos : ∀ i, 0 ≤ n i) (hs : ∑ i, n i = 2) :
    (∃ Ψ : Fock d, IsNState 2 Ψ ∧ rdm1 Ψ = Matrix.diagonal fun i => (n i : ℂ)) ↔
      SatisfiesKlyachko hNd n :=
  ⟨fun ⟨_, hΨ, hd⟩ => satisfiesKlyachko_of_two_fermions hNd hΨ hd hn,
    exists_rdm1_of_klyachko_two_fermions hNd n hn hpos hs⟩

end QM.ManyBody.Klyachko
