/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Klyachko.Criterion

/-!
# Particle–hole duality for the Schubert tests

## Main results

* `satisfiesKlyachko_particleHole_iff` transfers all the tests between complementary fillings.
-/

namespace QM.ManyBody.Klyachko

open Equiv.Perm MvPolynomial

namespace ParticleHole

/-- The adjacent transposition on the reversed orbital alphabet. -/
def reflectPair {d : ℕ} (t : AdjacentPair d) : AdjacentPair d :=
  ⟨(t.val.2.rev, t.val.1.rev), by
    have := t.property
    have := t.val.2.isLt
    simp only [Fin.val_rev]
    omega⟩

private lemma reflect_swap {d : ℕ} (t : AdjacentPair d) (k : Fin d) :
    Equiv.swap (reflectPair t).val.1 (reflectPair t).val.2 k.rev =
      (Equiv.swap t.val.1 t.val.2 k).rev := by
  by_cases hi : k = t.val.1 <;> by_cases hj : k = t.val.2 <;>
    simp_all [reflectPair, Equiv.swap_apply_def]

/-- Reflecting every letter conjugates the product by orbital reversal. -/
lemma reflect_product {d : ℕ} (word : List (AdjacentPair d)) (k : Fin d) :
    (((word.map reflectPair).map fun t => Equiv.swap t.val.1 t.val.2).prod) k.rev =
      (((word.map fun t => Equiv.swap t.val.1 t.val.2).prod) k).rev := by
  induction word with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, reflect_swap]

private abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℤ

/-- Substitute the weight of the configuration missing the reflected orbital. -/
noncomputable def holeSubst (d : ℕ) : Poly d →ₐ[ℤ] Poly d :=
  bind₁ fun k => (∑ i : Fin d, X i) - X k.rev

private lemma reflect_difference {d : ℕ} (t : AdjacentPair d) (p : Poly d) :
    adjacentDividedDifference (reflectPair t) (holeSubst d p) =
      holeSubst d (adjacentDividedDifference t p) := by
  let r := reflectPair t
  let s := Equiv.swap t.val.1 t.val.2
  let u := Equiv.swap r.val.1 r.val.2
  have hsum : rename u (∑ i : Fin d, X i : Poly d) = ∑ i, X i := by
    simp only [map_sum, rename_X]
    exact Equiv.sum_comp u _
  have comm : (rename u).comp (holeSubst d) = (holeSubst d).comp (rename s) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, holeSubst, bind₁_X_right, rename_X, map_sub, hsum]
    rw [show u k.rev = (s k).rev from reflect_swap t k]
  have delta : holeSubst d (X t.val.1 - X t.val.2) = X r.val.1 - X r.val.2 := by
    simp only [map_sub, holeSubst, bind₁_X_right, r, reflectPair]
    ring
  have hne : r.val.1 ≠ r.val.2 := by
    intro h
    have := r.property
    rw [h] at this
    omega
  apply mul_right_cancel₀ (sub_ne_zero.mpr ((X_injective (R := ℤ)).ne hne))
  change adjacentDividedDifference r _ * _ = _
  rw [adjacentDividedDifference_mul_sub, ← delta, ← map_mul, adjacentDividedDifference_mul_sub,
    map_sub]
  exact congrArg (holeSubst d p - ·) (DFunLike.congr_fun comm p)

/-- The one-hole substitution intertwines divided differences in reversed variables. -/
lemma reflect_word {d : ℕ} (word : List (AdjacentPair d)) (p : Poly d) :
    (word.map reflectPair).foldr adjacentDividedDifference (holeSubst d p) =
      holeSubst d (word.foldr adjacentDividedDifference p) := by
  induction word with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, List.foldr_cons, ih, reflect_difference]

private def reflected {d : ℕ} (v : Equiv.Perm (Fin d)) : Equiv.Perm (Fin d) :=
  Fin.revPerm * v * Fin.revPerm

private lemma inversionCount_reflected {d : ℕ} (v : Equiv.Perm (Fin d)) :
    inversionCount (reflected v) = inversionCount v := by
  apply Finset.card_bij' (fun p _ => (p.2.rev, p.1.rev)) (fun p _ => (p.2.rev, p.1.rev))
  · rintro ⟨i,j⟩ _
    simp
  · rintro ⟨i,j⟩ _
    simp
  · rintro ⟨i,j⟩ h
    simpa [reflected, Equiv.Perm.mul_apply] using h
  · rintro ⟨i,j⟩ h
    simpa [reflected, Equiv.Perm.mul_apply] using h

private lemma reduced_reflected {d : ℕ} {v : Equiv.Perm (Fin d)} {word}
    (hv : IsReducedWord word v) : IsReducedWord (word.map reflectPair) (reflected v) := by
  refine ⟨?_, by simpa [inversionCount_reflected] using hv.2⟩
  apply Equiv.ext
  intro i
  simpa [hv.1, reflected, Equiv.Perm.mul_apply] using reflect_product word i.rev

private def dualSet {d : ℕ} (s : Finset (Fin d)) : Finset (Fin d) :=
  (s.map Fin.revPerm.toEmbedding)ᶜ

private lemma mem_dualSet {d : ℕ} (s : Finset (Fin d)) (k : Fin d) :
    k ∈ dualSet s ↔ k.rev ∉ s := by
  simp [dualSet, Finset.mem_map_equiv]

private def dualConfig {d N H : ℕ} (ht : N + H = d) : Conf d N ≃ Conf d H where
  toFun s := ⟨dualSet s.val, by simp [dualSet, Finset.card_compl, s.property]; omega⟩
  invFun s := ⟨dualSet s.val, by simp [dualSet, Finset.card_compl, s.property]; omega⟩
  left_inv s := by apply Subtype.ext; ext i; simp [mem_dualSet]
  right_inv s := by apply Subtype.ext; ext i; simp [mem_dualSet]

private lemma dualWeight {d : ℕ} {G : Type*} [AddCommGroup G] (s : Finset (Fin d)) (f : Fin d → G) :
    ∑ i ∈ dualSet s, f i = (∑ i, f i) - ∑ i ∈ s, f i.rev := by
  apply eq_sub_of_add_eq
  simpa [dualSet, Finset.sum_map] using Finset.sum_compl_add_sum (s.map Fin.revPerm.toEmbedding) f

private noncomputable abbrev total (d : ℕ) : Poly d := ∑ i, X i

-- A common shift of the orbital sums by a multiple of the symmetric linear form disappears
-- after divided differences followed by evaluation at the origin.
private lemma difference_congr {d : ℕ} {p q : Poly d} (h : total d ∣ p - q)
    (t : AdjacentPair d) :
    total d ∣ adjacentDividedDifference t p - adjacentDividedDifference t q := by
  obtain ⟨r, hr⟩ := h
  refine ⟨adjacentDividedDifference t r, ?_⟩
  have ht := t.property
  have hne : t.val.1 ≠ t.val.2 := by intro e; rw [e] at ht; omega
  apply mul_right_cancel₀ (sub_ne_zero.mpr ((X_injective (R := ℤ)).ne hne))
  rw [sub_mul, mul_assoc, adjacentDividedDifference_mul_sub, adjacentDividedDifference_mul_sub,
    adjacentDividedDifference_mul_sub, mul_sub, ← hr]
  have hs : rename (Equiv.swap t.val.1 t.val.2) (total d) = total d := by
    simp only [total, map_sum, rename_X]
    exact Equiv.sum_comp _ _
  have he := congrArg (rename (R := ℤ) (Equiv.swap t.val.1 t.val.2)) hr
  rw [map_sub, map_mul, hs] at he
  linear_combination -he

private lemma word_congr {d : ℕ} (l : List (AdjacentPair d)) {p q : Poly d}
    (h : total d ∣ p - q) :
    total d ∣ l.foldr adjacentDividedDifference p - l.foldr adjacentDividedDifference q := by
  induction l with
  | nil => exact h
  | cons t l ih => exact difference_congr ih t

private lemma dual_substitution {d N H D : ℕ} (ht : N + H = d) (o : Fin D ≃ Conf d N)
    (P : Poly D) :
    total d ∣ bind₁ (fun k => ∑ i ∈ ((dualConfig ht) (o k)).val, X i) P -
      holeSubst d (bind₁ (fun k => ∑ i ∈ (o k).val, X i) P) := by
  let I := Ideal.span ({total d} : Set (Poly d))
  let π := Ideal.Quotient.mk I
  have hz : π (total d) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  let f := bind₁ (R := ℤ) (fun k => ∑ i ∈ ((dualConfig ht) (o k)).val, X i)
  let g := (holeSubst d).comp (bind₁ fun k => ∑ i ∈ (o k).val, X i)
  have he : π.comp f.toRingHom = π.comp g.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [f, g, holeSubst]
    · intro k
      change π (f (X k)) = π (g (X k))
      simp only [f, g, AlgHom.comp_apply, bind₁_X_right, dualConfig, Equiv.coe_fn_mk,
        dualWeight, map_sum, holeSubst]
      change π (total d - ∑ i ∈ (o k).val, X i.rev) =
        ∑ i ∈ (o k).val, π (total d - X i.rev)
      simp only [map_sub, hz, zero_sub, map_sum, Finset.sum_neg_distrib]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (DFunLike.congr_fun he P))

private lemma dual_coefficient {d N H D : ℕ} (ht : N + H = d) (o : Fin D ≃ Conf d N)
    (vw sw) :
    schubertCoefficient (o.trans (dualConfig ht)) (vw.map reflectPair) sw =
      schubertCoefficient o vw sw := by
  let P := sw.foldr adjacentDividedDifference (∏ k : Fin D, X k ^ (D - 1 - k.val) : Poly D)
  obtain ⟨r, hr⟩ := word_congr (vw.map reflectPair) (dual_substitution ht o P)
  have he := congrArg (constantCoeff (σ := Fin d) (R := ℤ)) hr
  have hc : (constantCoeff (σ := Fin d) (R := ℤ)).comp (holeSubst d).toRingHom = constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [holeSubst]
    · intro i
      simp [holeSubst]
  rw [map_sub, map_mul, reflect_word] at he
  simp only [total, map_sum, constantCoeff_X, Finset.sum_const_zero, zero_mul,
    sub_eq_zero] at he
  exact he.trans (DFunLike.congr_fun hc _)

private lemma transfer_tests {d N H : ℕ} (ht : N + H = d) {n : Fin d → ℝ}
    (hn : SatisfiesKlyachko (show N ≤ d by omega) n) :
    SatisfiesKlyachko (show H ≤ d by omega) (fun i => 1 - n i.rev) := by
  have es : d.choose N = d.choose H := by
    have := Nat.choose_symm (show N ≤ d by omega)
    rwa [show d - N = H by omega, eq_comm] at this
  unfold SatisfiesKlyachko SatisfiesKlyachkoAt at hn ⊢
  dsimp only at hn ⊢
  generalize_proofs hp at hn
  generalize hm : d.choose N = D at hp hn
  have he : d.choose H = D := es.symm.trans hm
  generalize_proofs hp'
  revert hp'
  rw [he]
  intro hp' a ha o ho v w hlen vw sw hv hw hc
  let hsum : H + N = d := by omega
  let o' := o.trans (dualConfig hsum)
  let a' (i : Fin d) := -a i.rev
  have ha' : StrictAnti a' := fun _ _ h => neg_lt_neg (ha (Fin.rev_lt_rev.mpr h))
  have weights (k : Fin D) : ∑ i ∈ (o' k).val, a' i =
      (∑ i, a' i) + ∑ i ∈ (o k).val, a i := by
    change ∑ i ∈ dualSet _, a' i = _
    simp [dualWeight, a', sub_eq_add_neg, add_comm]
  have ho' : StrictAnti (fun k => ∑ i ∈ (o' k).val, a' i) := by
    intro i j hij
    simp only [weights, add_lt_add_iff_left]
    exact ho hij
  have bound := hn a' ha' o' ho' (reflected v) w ((inversionCount_reflected v).trans hlen)
    _ sw (reduced_reflected hv) hw (by rwa [dual_coefficient])
  rw [weights, ← Equiv.sum_comp Fin.revPerm (fun i => a' i * n (reflected v i))] at bound
  have tot : ∑ i, a' i = -(∑ i, a i) := by
    simp only [a', Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Equiv.sum_comp Fin.revPerm a)
  simp only [tot, reflected, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev, a',
    neg_mul, Finset.sum_neg_distrib] at bound
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  linarith

end ParticleHole

/-- Complementing the occupations and reversing their order preserves the complete system
of generalized Pauli tests at complementary fillings. -/
theorem satisfiesKlyachko_particleHole_iff {d N H : ℕ} (ht : N + H = d) (n : Fin d → ℝ) :
    SatisfiesKlyachko (show N ≤ d by omega) n ↔
      SatisfiesKlyachko (show H ≤ d by omega) (fun i => 1 - n i.rev) := by
  refine ⟨ParticleHole.transfer_tests ht, fun h => ?_⟩
  simpa using ParticleHole.transfer_tests (N := H) (H := N) (d := d) (by omega) h

end QM.ManyBody.Klyachko
