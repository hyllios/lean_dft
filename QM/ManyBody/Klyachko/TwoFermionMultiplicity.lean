/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.NaturalOrbitals

/-!
# Even rank of positive spectral projections for a pure two-fermion state

## Main results

* `even_card_occupation_superlevel` follows from invertibility of the alternating
  amplitude matrix restricted to each positive spectral superlevel.
-/

namespace QM.ManyBody.Klyachko
open Matrix

private noncomputable def amplitude {d : ℕ} (Ψ : Fock d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => annOp j Ψ {i}

private lemma skew_amplitude {d : ℕ} (Ψ : Fock d) : (amplitude Ψ)ᵀ = -amplitude Ψ := by
  ext i j
  have H := congrArg (fun A : Fock d →L[ℂ] Fock d => A Ψ) (annOp_mul_annOp_add j i)
  change annOp j (annOp i Ψ) + annOp i (annOp j Ψ) = 0 at H
  have entry (k : Fin d) (Φ : Fock d) : annOp k Φ ∅ = Φ {k} := by
    change (ann k *ᵥ Φ.ofLp) ∅ = _
    simp [ann_mulVec, jwSign, below]
  have h := congrArg (fun Φ : Fock d => Φ ∅) H
  change annOp j (annOp i Ψ) ∅ + annOp i (annOp j Ψ) ∅ = 0 at h
  rw [entry, entry] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma gram_amplitude {d : ℕ} {Ψ : Fock d} (hΨ : IsNState 2 Ψ) :
    (amplitude Ψ)ᴴ * amplitude Ψ = rdm1 Ψ := by
  ext i j
  rw [rdm1, inner_creOp, PiLp.inner_apply, Matrix.mul_apply]
  let f (s : Finset (Fin d)) := star (annOp i Ψ s) * annOp j Ψ s
  change ∑ k, f {k} = _
  rw [← Finset.sum_image (f := f) (g := fun k : Fin d => ({k} : Finset _))
    (fun _ _ _ _ h => Finset.singleton_injective h)]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans ?_
  · intro s _ hs
    have hc : s.card ≠ 1 := by
      rintro hc
      obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hc
      exact hs (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have hz : annOp j Ψ s = 0 := annOp_apply_eq_zero
      (fun t ht => isNState_apply_eq_zero hΨ ht) j (by omega)
    simp [f, hz]
  · exact Finset.sum_congr rfl fun s _ => mul_comm _ _

/-- At every strictly positive threshold the number of occupations at or above the
threshold is even. This includes degenerate natural occupations and permits zero modes. -/
theorem even_card_occupation_superlevel {d : ℕ} {Ψ : Fock d} (hΨ : IsNState 2 Ψ)
    {n : Fin d → ℝ} (hd : rdm1 Ψ = diagonal fun i => (n i : ℂ)) {z : ℝ} (hz : 0 < z) :
    Even (Finset.univ.filter (fun i => z ≤ n i)).card := by
  classical
  let A := amplitude Ψ
  let D := diagonal fun i => (n i : ℂ)
  have hG : Aᴴ * A = D := (gram_amplitude hΨ).trans hd
  have hT : Aᵀ = -A := skew_amplitude Ψ
  have he (i j) : A j i = -A i j := congrFun (congrFun hT i) j
  have hR : A * Aᴴ = D := by
    ext i j
    calc
      _ = ∑ k, star (A k j) * A k i := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        change A i k * star (A j k) = _
        conv_lhs => rw [he k i, he k j]
        simp [mul_comm]
      _ = D j i := congrFun (congrFun hG j) i
      _ = D i j := by by_cases e : i = j <;> simp [D, e, Ne.symm]
  have hcomm : D * A = A * D := calc
    _ = (A * Aᴴ) * A := by rw [hR]
    _ = _ := by rw [Matrix.mul_assoc, hG]
  have hzero (i j : Fin d) (hne : n i ≠ n j) : A i j = 0 := by
    have H := congrFun (congrFun hcomm i) j
    simp only [D, diagonal_mul, mul_diagonal] at H
    exact (mul_eq_zero.mp (show ((n i : ℂ) - n j) * A i j = 0 by linear_combination H)).resolve_left
      (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))
  let S := Finset.univ.filter (fun i => z ≤ n i)
  let B := A.submatrix ((↑) : S → Fin d) ((↑) : S → Fin d)
  have hg : Bᴴ * B = diagonal (fun i : S => (n i : ℂ)) := by
    ext i j
    have H := congrFun (congrFun hG i.val) j.val
    simp only [Matrix.mul_apply, conjTranspose_apply] at H ⊢
    change ∑ k : S, star (A k i) * A k j = _
    rw [Finset.sum_coe_sort S (fun k : Fin d => star (A k i) * A k j)]
    rw [Finset.sum_subset (Finset.subset_univ S) (fun k _ hk => by
      have hk' : n k < z := lt_of_not_ge
        (fun H => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, H⟩))
      have hj := (Finset.mem_filter.mp j.property).2
      rw [hzero k j (ne_of_lt (hk'.trans_le hj)), mul_zero])]
    rw [H]
    by_cases h : i = j
    · subst j; simp [D]
    · have hne : i.val ≠ j.val := fun e => h (Subtype.ext e)
      simp [D, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ hne]
  have hdet : B.det ≠ 0 := by
    have H := congrArg Matrix.det hg
    rw [Matrix.det_mul, Matrix.det_diagonal] at H
    intro he
    rw [he, mul_zero] at H
    exact (Finset.prod_ne_zero_iff.mpr (fun (k : S) _ => Complex.ofReal_ne_zero.mpr
      (hz.trans_le (show z ≤ n (k : Fin d) from (Finset.mem_filter.mp k.property).2)).ne')) H.symm
  have hBT : Bᵀ = -B := by ext i j; exact he _ _
  have H := congrArg Matrix.det hBT
  rw [Matrix.det_transpose, Matrix.det_neg] at H
  by_contra hn
  have hodd : Odd (Fintype.card S) := by
    rw [Fintype.card_coe]; exact Nat.not_even_iff_odd.mp hn
  rw [hodd.neg_one_pow, neg_one_mul] at H
  exact hdet (by linear_combination H / 2)

end QM.ManyBody.Klyachko
