/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.QuadraticFermions
import QM.ManyBody.ParticleHole
import QM.Finite.Ensemble.SpectralCooling

/-!
# Reflection of the full spectrum of a quadratic Fock Hamiltonian

Particle–hole conjugation with a correction for the Jordan–Wigner signs
takes the transpose of a quadratic to its negative up to a scalar.

## Main results

* `reflection` pairs opposite levels with multiplicity.
* `mirror_spacing` equates the spacings at opposite ends.
* `upper_half` bounds all high excitations by half the width from below.
-/

namespace QM.ManyBody.QuadraticFermion

open Matrix QM.Finite.SpectralCooling
noncomputable section

variable {M : ℕ}
local notation "Op" => FockOp M
local notation "Field" => Fin M ⊕ Fin M

private def signs (M : ℕ) : FockOp M :=
  diagonal fun s => (-1 : ℂ) ^ ∑ i ∈ s, i.val

private lemma sign_sq (s : Finset (Fin M)) :
    (-1 : ℂ) ^ (∑ i ∈ s, i.val) * (-1) ^ (∑ i ∈ s, i.val) = 1 := by
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

private lemma involution : signs M * signs M = 1 := by
  rw [signs, diagonal_mul_diagonal]
  simp [sign_sq, diagonal_one]

private lemma sign_action (i : Fin M) (s : Finset (Fin M)) (hi : i ∉ s) (a : ℂ) :
    (-1 : ℂ) ^ (∑ j ∈ insert i s, j.val) * a * (-1) ^ (∑ j ∈ s, j.val) =
      (-1) ^ i.val * a := by
  rw [Finset.sum_insert hi, pow_add]
  linear_combination (-1 : ℂ) ^ i.val * a * sign_sq s

private lemma dress_cre (i : Fin M) :
    signs M * cre i * signs M = ((-1 : ℂ) ^ i.val) • cre i := by
  ext s t
  rw [signs, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul, cre]
  split
  · next h => rw [h.2]; exact sign_action i t h.1 _
  · simp

private lemma dress_ann (i : Fin M) :
    signs M * ann i * signs M = ((-1 : ℂ) ^ i.val) • ann i := by
  ext s t
  rw [signs, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul, ann_apply]
  split
  · next h =>
      rw [h.2, mul_comm, mul_comm _ (jwSign i s), ← mul_assoc]
      exact sign_action i s h.1 _
  · simp

private def turn (A : Op) := signs M * (ph * Aᵀ * ph) * signs M

private lemma turn_field (i : Field) : turn (doubledField i) = doubledField i := by
  have ht (j : Fin M) : (cre j)ᵀ = ann j := by
    ext s t
    rw [ann_apply, transpose_apply, cre]
  have hu (j : Fin M) : (ann j)ᵀ = cre j := by rw [← ht, transpose_transpose]
  cases i with
  | inl j =>
    rw [turn, doubledField, Sum.elim_inl, hu, ph_cre_ph, Matrix.mul_smul, Matrix.smul_mul,
      dress_ann, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  | inr j =>
    rw [turn, doubledField, Sum.elim_inr, ht, ph_ann_ph, Matrix.mul_smul, Matrix.smul_mul,
      dress_cre, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

private lemma turn_mul (A B : Op) : turn (A * B) = turn B * turn A := by
  unfold turn
  rw [transpose_mul, mul_assoc (signs M * _), ← mul_assoc (signs M) (signs M * _) (signs M),
    ← mul_assoc (signs M) (signs M), involution, Matrix.one_mul]
  simp only [mul_assoc, ← mul_assoc ph ph, ph_mul_ph, Matrix.one_mul]

private lemma scalar {A : Op} (h : QuadraticFermion A) :
    ∃ c : ℂ, turn A + A = c • (1 : Op) := by
  induction h with
  | one =>
    refine ⟨2, ?_⟩
    rw [turn, transpose_one, Matrix.mul_one, ph_mul_ph, Matrix.mul_one, involution, two_smul]
  | pair i j =>
    rw [turn_mul, turn_field, turn_field]
    cases j with
    | inl j =>
      cases i with
      | inl i => exact ⟨0, by rw [zero_smul]; exact ann_mul_ann_add _ _⟩
      | inr i =>
        refine ⟨if j = i then 1 else 0, ?_⟩
        simp only [doubledField, Sum.elim_inl, Sum.elim_inr, ann_mul_cre_add]
        split <;> simp
    | inr j =>
      cases i with
      | inl i =>
        refine ⟨if i = j then 1 else 0, ?_⟩
        rw [add_comm]
        simp only [doubledField, Sum.elim_inl, Sum.elim_inr, ann_mul_cre_add]
        split <;> simp
      | inr i => exact ⟨0, by rw [zero_smul]; exact cre_mul_cre_add _ _⟩
  | @add A B _ _ ha hb =>
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    refine ⟨a + b, ?_⟩
    have hu : turn (A + B) = turn A + turn B := by
      simp only [turn, transpose_add, Matrix.mul_add, Matrix.add_mul]
    rw [hu, add_smul, ← ha, ← hb]
    abel
  | @smul c A _ ha =>
    obtain ⟨a, ha⟩ := ha
    refine ⟨c * a, ?_⟩
    have hu : turn (c • A) = c • turn A := by
      simp only [turn, transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hu, ← smul_add, ha, smul_smul]

private lemma same_charpoly (A : Op) : (turn A).charpoly = A.charpoly := by
  rw [turn, charpoly_mul_comm, ← mul_assoc, involution, Matrix.one_mul,
    charpoly_mul_comm, ← mul_assoc, ph_mul_ph, Matrix.one_mul, charpoly_transpose]

variable {A : FockOp M}

private lemma turn_hermitian (ha : A.IsHermitian) : (turn A).IsHermitian := by
  have hd : (signs M)ᴴ = signs M := by
    ext i j
    by_cases h : i = j
    · subst j; simp [signs]
    · simp [signs, diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]
  unfold IsHermitian turn
  simp only [conjTranspose_mul, hd, ph_isHermitian.eq, ha.transpose.eq, mul_assoc]

private lemma cfc_turn (h : QuadraticFermion A) (ha : A.IsHermitian) :
    ∃ c : ℝ, turn A = cfc (fun x : ℝ => c - x) A := by
  obtain ⟨c, hc⟩ := scalar h
  have hs : (c • (1 : Op)).IsHermitian := hc ▸ (turn_hermitian ha).add ha
  have hr : (c.re : ℂ) = c := by
    apply Complex.conj_eq_iff_re.mp
    simpa using hs.apply ∅ ∅
  refine ⟨c.re, ?_⟩
  rw [cfc_sub, cfc_const _ _ ha.isSelfAdjoint, cfc_id' ℝ A ha.isSelfAdjoint,
    Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  change turn A = (c.re : ℂ) • (1 : Op) - A
  rw [hr, ← hc, add_sub_cancel_right]

local notation "Idx" => Fin (Fintype.card (Finset (Fin M)))

private lemma reverse_sum (h : QuadraticFermion A) (ha : A.IsHermitian) :
    ∃ c : ℝ, ∀ i : Idx, energy ha i + energy ha i.rev = c := by
  obtain ⟨c, hc⟩ := cfc_turn h ha
  have hu := turn_hermitian ha
  have hrev := decreasing_cfc ha (fun x => c - x) (fun _ _ h => sub_le_sub_left h _) hc hu
  have he : hu.eigenvalues₀ = ha.eigenvalues₀ := by
    rw [← List.ofFn_inj, ← hu.sort_roots_charpoly_eq_eigenvalues₀,
      ← ha.sort_roots_charpoly_eq_eigenvalues₀, same_charpoly]
  rw [he] at hrev
  refine ⟨c, fun i => ?_⟩
  simp only [energy, Fin.rev_rev]
  exact add_comm _ _ |>.trans (eq_sub_iff_add_eq.mp (congrFun hrev i))

/-- The sums of opposite energies are independent of the index. -/
theorem reflection (h : QuadraticFermion A) (ha : A.IsHermitian) (i : Idx) :
    energy ha i + energy ha i.rev = energy ha 0 + energy ha (Fin.rev 0) := by
  obtain ⟨c, hc⟩ := reverse_sum h ha
  rw [hc, hc]

theorem mirror_spacing (h : QuadraticFermion A) (ha : A.IsHermitian) (i j : Idx) :
    energy ha j - energy ha i = energy ha i.rev - energy ha j.rev := by
  linarith only [reflection h ha i, reflection h ha j]

theorem upper_half (h : QuadraticFermion A) (ha : A.IsHermitian)
    (i : Idx) (hi : i.rev ≤ i) :
    (energy ha (Fin.rev 0) - energy ha 0) / 2 ≤ energy ha i - energy ha 0 := by
  have he : energy ha i.rev ≤ energy ha i :=
    ha.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hi)
  linarith only [he, reflection h ha i]

end
end QM.ManyBody.QuadraticFermion
