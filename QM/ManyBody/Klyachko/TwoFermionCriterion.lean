/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Algebra.MvPolynomial.PairShuffle
import QM.ManyBody.Klyachko.FiniteTests
import QM.ManyBody.Klyachko.TwoFermions
import Mathlib.Combinatorics.Colex

/-!
# Klyachko sufficiency for two fermions in arbitrary dimension

The wall that assigns weight one to the first half of the orbitals selects the
odd-position inequality. Its first block contains precisely the determinants
supported on those orbitals.

## Main results

* `oddOccupationSum_le_of_satisfiesKlyachko` extracts the odd-position inequality.
* `exists_rdm1_of_klyachko_two_fermions` constructs a pure realization of the spectrum.
-/

namespace QM.ManyBody.Klyachko
open Equiv.Perm MvPolynomial

private lemma order_by_key {X : Type*} [Fintype X] {D : ℕ} (hD : Fintype.card X = D)
    (key : X → ℕ) (hinj : Function.Injective key) :
    ∃ o : Fin D ≃ X, StrictAnti (fun k => key (o k)) := by
  let : LinearOrder X := LinearOrder.lift' (fun s => OrderDual.toDual (key s)) hinj
  let e := Fintype.orderIsoFinOfCardEq X hD
  exact ⟨e.toEquiv, fun _ _ h => e.strictMono h⟩

/-- Refine natural orbital weights to a strict rational chamber by assigning distinct
binary digits to the orbitals, below the scale of a unit weight difference. -/
private lemma refine_weights {d N : ℕ} (a : Fin d → ℕ) (ha : Antitone a) :
    ∃ (o : Fin (d.choose N) ≃ QM.ManyBody.Conf d N) (u : Fin d → ℚ), StrictAnti u ∧
      StrictAnti (fun k => ∑ i ∈ (o k).val, u i) ∧
      Antitone (fun k => ∑ i ∈ (o k).val, a i) := by
  classical
  let e : Fin d ↪ ℕ := Fin.revPerm.toEmbedding.trans Fin.valEmbedding
  let b (i : Fin d) : ℕ := 2 ^ e i
  let code (s : QM.ManyBody.Conf d N) := ∑ i ∈ s.val, b i
  let rank (s : QM.ManyBody.Conf d N) := ∑ i ∈ s.val, a i
  let M := (∑ i, b i) + 1
  let key (s : QM.ManyBody.Conf d N) := M * rank s + code s
  have hb (s : QM.ManyBody.Conf d N) : code s < M :=
    Nat.lt_succ_of_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp))
  have hinj : Function.Injective code := by
    intro s t h
    apply Subtype.ext
    apply Finset.map_injective e
    apply Finset.geomSum_injective (n := 2) (by decide)
    simpa [Finset.sum_map, code, b] using h
  have hk : Function.Injective key := by
    intro s t h
    apply hinj
    have H := congrArg (· % M) h
    simpa [key, Nat.mul_add_mod, Nat.mod_eq_of_lt (hb _)] using H
  obtain ⟨o, ho⟩ := order_by_key (by rw [Fintype.card_finset_len, Fintype.card_fin]) key hk
  let u (i : Fin d) : ℚ := ((M * a i + b i : ℕ) : ℚ)
  have hu (s : QM.ManyBody.Conf d N) : ∑ i ∈ s.val, u i = (key s : ℚ) := by
    simp [u, key, rank, code, Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨o, u, ?_, ?_, ?_⟩
  · intro i j hij
    change ((M * a j + b j : ℕ) : ℚ) < ((M * a i + b i : ℕ) : ℚ)
    exact_mod_cast Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left M (ha hij.le))
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (show e j < e i from Fin.rev_lt_rev.mpr hij))
  · intro i j hij
    simp only [hu, Nat.cast_lt]
    exact ho hij
  · intro i j hij
    change rank (o j) ≤ rank (o i)
    by_contra! h
    have H := Nat.mul_le_mul_left M h
    have K := ho.antitone hij
    change M * rank (o j) + code (o j) ≤ M * rank (o i) + code (o i) at K
    rw [Nat.mul_succ] at H
    have := hb (o i)
    omega

private def prefixWeight (d p : ℕ) (i : Fin d) : ℕ := if i ∈ orbitalPrefix d p then 1 else 0

private lemma prefix_antitone (d p : ℕ) : Antitone (prefixWeight d p) := by
  intro i j hij
  simp only [prefixWeight, orbitalPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> omega

private lemma prefix_sum {d p : ℕ} (s : Finset (Fin d)) :
    ∑ i ∈ s, prefixWeight d p i = (s ∩ orbitalPrefix d p).card := by
  simp [prefixWeight]

private lemma prefix_block {d p : ℕ} (hp : p ≤ d) (cut : Fin (d.choose 2))
    (hcut : cut.val = p.choose 2) (o : Fin (d.choose 2) ≃ QM.ManyBody.Conf d 2)
    (ho : Antitone (fun k => ∑ i ∈ (o k).val, prefixWeight d p i)) :
    ((Finset.Iio cut).map (o.toEmbedding.trans (Function.Embedding.subtype _)) =
      (orbitalPrefix d p).powersetCard 2) ∧
    ∑ i ∈ (o cut).val, prefixWeight d p i ≤ 1 := by
  classical
  let A := orbitalPrefix d p
  let G := Finset.univ.filter (fun k => (o k).val ⊆ A)
  let emb := o.toEmbedding.trans (Function.Embedding.subtype _)
  have hm : G.map emb = A.powersetCard 2 := by
    ext s
    simp only [Finset.mem_map, G, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hk, (o k).property⟩
    · rintro ⟨hs, hc⟩
      let c : QM.ManyBody.Conf d 2 := ⟨s, hc⟩
      exact ⟨o.symm c, by simpa [c] using hs, by simp [emb, c]⟩
  have hcard : G.card = cut.val := by
    simpa [A, card_orbitalPrefix hp, hcut] using congrArg Finset.card hm
  have hgood (k) : k ∈ G ↔ 2 ≤ ∑ i ∈ (o k).val, prefixWeight d p i := by
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, prefix_sum]
    change (o k).val ⊆ A ↔ 2 ≤ ((o k).val ∩ A).card
    constructor
    · intro h
      rw [Finset.inter_eq_left.mpr h, (o k).property]
    · intro h
      have he := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₂ := A))
        (by rwa [(o k).property])
      exact he ▸ Finset.inter_subset_right
  have hinit : Finset.Iio cut = G := by
    ext k
    rw [Finset.mem_Iio]
    by_cases hk : k ∈ G
    · have hsub : Finset.Iic k ⊆ G := fun j hj =>
        (hgood j).mpr ((hgood k).mp hk |>.trans (ho (Finset.mem_Iic.mp hj)))
      have H := Finset.card_le_card hsub
      rw [Fin.card_Iic, hcard] at H
      exact iff_of_true (show k.val < cut.val by omega) hk
    · have hsub : G ⊆ Finset.Iio k := by
        intro j hj
        exact Finset.mem_Iio.mpr (lt_of_not_ge (fun h =>
          hk ((hgood k).mpr (((hgood j).mp hj).trans (ho h)))))
      have H := Finset.card_le_card hsub
      rw [Fin.card_Iio, hcard] at H
      exact iff_of_false (not_lt.mpr H) hk
  refine ⟨hinit ▸ hm, ?_⟩
  have h : cut ∉ G := by rw [← hinit]; simp
  exact Nat.le_of_lt_succ (lt_of_not_ge (fun H => h ((hgood cut).mpr H)))

private lemma shuffle_sum {d : ℕ} (p : ℕ) (hp : p = (d + 1) / 2) (n : Fin d → ℝ)
    (h : 2 * p ≤ d + 1) :
    ∑ i, (prefixWeight d p i : ℝ) * n (pairShuffle d p h i) = oddOccupationSum n := by
  classical
  simp only [prefixWeight, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_mem, Finset.univ_inter, oddOccupationSum]
  apply Finset.sum_bij (fun i _ => pairShuffle d p h i)
  · intro i hi
    have H : i.val < p := (Finset.mem_filter.mp hi).2
    simp [pairShuffle_val, H]
  · exact fun _ _ _ _ he => (pairShuffle d p h).injective he
  · intro j hj
    have H := (Finset.mem_filter.mp hj).2
    let i : Fin d := ⟨j.val / 2, by omega⟩
    have hi : i.val < p := by dsimp [i]; omega
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, Fin.ext ?_⟩
    rw [pairShuffle_val, ite_eq_left hi]
    dsimp [i]
    omega
  · intros; rfl

/-- The universal Schubert tests imply the odd-position bound for two fermions in every
orbital dimension, including odd dimensions. No ordering or trace hypothesis is needed here. -/
theorem oddOccupationSum_le_of_satisfiesKlyachko {d : ℕ} (hNd : 2 ≤ d) {n : Fin d → ℝ}
    (hn : SatisfiesKlyachko hNd n) : oddOccupationSum n ≤ 1 := by
  classical
  let p := (d + 1) / 2
  have hp : p < d := by dsimp [p]; omega
  have hpos : 0 < p := by dsimp [p]; omega
  have h : 2 * p ≤ d + 1 := by dsimp [p]; omega
  have hc : p.choose 2 < d.choose 2 := by
    refine lt_of_lt_of_le ?_ (Nat.choose_le_choose 2 (show p + 1 ≤ d from hp))
    rw [Nat.choose_succ_succ' p 1, Nat.choose_one_right]
    exact Nat.lt_add_of_pos_left hpos
  let cut : Fin (d.choose 2) := ⟨p.choose 2, hc⟩
  obtain ⟨o, u, hu, hou, hoa⟩ := refine_weights (N := 2) _ (prefix_antitone d p)
  obtain ⟨hblock, hrank⟩ := prefix_block hp.le cut rfl o hoa
  obtain ⟨sw, hsw, hpoly⟩ := exists_reducedWord_column cut
  let v := pairShuffle d p h
  have hlen : inversionCount v = inversionCount cut.cycleRange := by
    rw [inversionCount_pairShuffle, inversionCount_eq_sum_digit]
    simp only [inversionDigit_cycleRange, Finset.sum_boole, Nat.cast_id]
    have he : Finset.univ.filter (fun k => k < cut) = Finset.Iio cut := by ext; simp
    rw [he, Fin.card_Iio]
  have hprod : ∏ k ∈ Finset.Iio cut, (∑ i ∈ (o k).val, X i : MvPolynomial (Fin d) ℤ) =
      pairProduct d p := by
    rw [pairProduct, ← hblock, Finset.prod_map]
    rfl
  have hcoeff : schubertCoefficient o (pairShuffleWord d p h) sw ≠ 0 := by
    simp only [schubertCoefficient, hpoly, map_prod, bind₁_X_right]
    rw [hprod, foldr_pairShuffleWord]
    simp
  let a (i : Fin d) : ℚ := prefixWeight d p i
  have ha : Antitone a := fun _ _ hij => Nat.cast_le.mpr (prefix_antitone d p hij)
  have horder : Antitone (fun k => ∑ i ∈ (o k).val, a i) := by
    intro i j hij
    simpa only [a, ← Nat.cast_sum, Nat.cast_le] using (show
      (∑ k ∈ (o j).val, prefixWeight d p k : ℕ) ≤ ∑ k ∈ (o i).val, prefixWeight d p k from hoa hij)
  have H := test_le_on_chamber_wall hNd hn o u a hu hou ha horder v cut.cycleRange hlen
    _ sw (isReducedWord_pairShuffle h) hsw hcoeff
  let : NeZero (d.choose 2) := ⟨(Nat.choose_pos hNd).ne'⟩
  have hfirst : cut.cycleRange.symm ⟨0, Nat.choose_pos hNd⟩ = cut := Fin.cycleRange_symm_zero cut
  rw [hfirst] at H
  simp only [a, Rat.cast_natCast, v, shuffle_sum p rfl n h, ← Nat.cast_sum] at H
  exact H.trans (by exact_mod_cast hrank)

/-- Every ordered, nonnegative trace-two spectrum passing the generalized Pauli tests is
the diagonal one-body density matrix of a normalized pure two-fermion state. -/
theorem exists_rdm1_of_klyachko_two_fermions {d : ℕ} (hNd : 2 ≤ d) (n : Fin d → ℝ)
    (hn : Antitone n) (hpos : ∀ i, 0 ≤ n i) (hs : ∑ i, n i = 2)
    (hk : SatisfiesKlyachko hNd n) :
    ∃ Ψ : Fock d, IsNState 2 Ψ ∧ rdm1 Ψ = Matrix.diagonal (fun i => (n i : ℂ)) :=
  exists_rdm1_of_odd_occupation_sum n hn hpos hs (oddOccupationSum_le_of_satisfiesKlyachko hNd hk)

end QM.ManyBody.Klyachko
