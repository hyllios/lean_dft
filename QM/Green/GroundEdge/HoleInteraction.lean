/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.GroundEdge.HoleTransform
import QM.ManyBody.Wavefunction.Brillouin

/-!
# Normal ordering the hole Hamiltonian

## Main results

* `HoleTransform.normal_order` separates the transposed pair interaction from the
  induced one-body term and scalar shift.
-/

namespace QM.Green.HoleTransform
open Matrix Complex QM.ManyBody
variable {M : ℕ}

private lemma cre_transpose (i : Fin M) : (cre i)ᵀ = ann i := by
  ext s t
  change cre i t s = star (cre i t s)
  by_cases hs : i ∉ s ∧ t = insert i s <;> simp [cre, hs, jwSign]

private lemma ann_transpose (i : Fin M) : (ann i)ᵀ = cre i := by
  rw [← cre_transpose, transpose_transpose]

private lemma sum_cross {R : Type*} [AddCommMonoid R] (f : Fin M → Fin M → Fin M → Fin M → R) :
    ∑ a, ∑ b, ∑ c, ∑ d, f c d a b = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  let g (p q : Fin M × Fin M) := f p.1 p.2 q.1 q.2
  simpa only [Fintype.sum_prod_type, g] using (Finset.sum_comm (f := fun p q => g q p)
    (s := Finset.univ) (t := Finset.univ))

lemma twoBody_transpose (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    twoBody Vᵀ = (twoBody V)ᵀ := by
  unfold twoBody
  simp only [transpose_smul, transpose_sum, transpose_mul, cre_transpose, ann_transpose,
    Matrix.transpose_apply, Matrix.mul_assoc]
  apply congrArg ((2⁻¹ : ℂ) • ·)
  exact sum_cross (fun a b c d => V (a,b) (c,d) • (cre c * (cre d * (ann b * ann a))))

/-- Scalars and one-body operators form a linear subspace of the Fock operators. -/
private noncomputable def lower : Submodule ℂ (FockOp M) where
  carrier := {A | ∃ (c : ℂ) (b : Matrix (Fin M) (Fin M) ℂ), A = c • 1 + oneBody b}
  zero_mem' := ⟨0, 0, by simp [oneBody]⟩
  add_mem' := by
    rintro A B ⟨c, b, rfl⟩ ⟨d, a, rfl⟩
    exact ⟨c + d, b + a, by rw [oneBody_add', add_smul]; abel⟩
  smul_mem' := by
    rintro r A ⟨c, b, rfl⟩
    exact ⟨r * c, r • b, by rw [smul_add, smul_smul, oneBody_smul']⟩

private lemma one_mem_lower : (1 : FockOp M) ∈ lower := ⟨1, 0, by simp [oneBody]⟩

private lemma hop_mem_lower (a b : Fin M) : cre a * ann b ∈ lower := by
  exact ⟨0, Matrix.single a b 1, by simp [oneBody_single]⟩

private lemma quartic_lower (a b c d : Fin M) :
    transform (cre a * cre b * ann d * ann c) - (cre a * cre b * ann d * ann c)ᵀ ∈ lower := by
  have move (i j k : Fin M) : ann i * ann j * cre k =
      (if j = k then ann i else 0) - (if i = k then ann j else 0) + cre k * ann i * ann j := by
    rw [Matrix.mul_assoc, ann_mul_cre_eq, mul_sub, ← Matrix.mul_assoc, ann_mul_cre_eq,
      sub_mul, Matrix.mul_assoc]
    split_ifs <;> simp <;> abel
  have quart : cre d * cre c * ann a * ann b = cre c * cre d * ann b * ann a := by
    rw [cre_mul_cre_eq d c, neg_mul, neg_mul, Matrix.mul_assoc (cre c * cre d),
      ann_mul_ann_eq a b, mul_neg, neg_neg, ← Matrix.mul_assoc]
  simp only [transform_mul, show ∀ i : Fin M, transform (cre i) = ann i from swap_cre,
    show ∀ i : Fin M, transform (ann i) = cre i from swap_ann, transpose_mul, cre_transpose,
    ann_transpose]
  have m (i j k l : Fin M) : cre l * ann i * ann j * cre k =
      cre l * (ann i * ann j * cre k) := by simp only [Matrix.mul_assoc]
  rw [move a b d, add_mul, sub_mul, m, move a b c, mul_add, mul_sub]
  simp only [ite_mul, mul_ite, mul_zero, zero_mul, ← Matrix.mul_assoc, quart]
  rw [add_sub_assoc, add_sub_cancel_right]
  apply lower.add_mem
  · apply lower.sub_mem <;> split_ifs <;>
      first | exact lower.zero_mem | (rw [ann_mul_cre_eq]; apply lower.sub_mem; split_ifs <;>
        first | exact lower.zero_mem | exact one_mem_lower); exact hop_mem_lower ..
  · apply lower.sub_mem <;> split_ifs <;> first | exact lower.zero_mem | exact hop_mem_lower ..

private lemma lower_difference (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    transform (twoBody V) - (twoBody V)ᵀ ∈ lower := by
  simp only [twoBody, map_smul, map_sum, transpose_smul, transpose_sum, ← smul_sub,
    ← Finset.sum_sub_distrib]
  apply lower.smul_mem
  iterate 4 (apply Submodule.sum_mem; intro _ _)
  exact lower.smul_mem _ (quartic_lower ..)

lemma transform_oneBody (h : Matrix (Fin M) (Fin M) ℂ) :
    transform (oneBody h) = h.trace • 1 - oneBody hᵀ := by
  simp only [oneBody, map_sum, map_smul, transform_mul, show ∀ i : Fin M,
    transform (cre i) = ann i from swap_cre, show ∀ i : Fin M,
    transform (ann i) = cre i from swap_ann, ann_mul_cre_eq, smul_sub, Finset.sum_sub_distrib]
  apply congrArg₂ (fun x y : FockOp M => x - y)
  · simp [← Finset.sum_smul, smul_ite, trace]
  · rw [Finset.sum_comm]; rfl

/-- Normal ordering the hole interaction induces a real scalar and a Hermitian one-body term.
The remaining pair interaction is the transpose of the electron pair interaction. -/
theorem normal_order {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
    (hV : (twoBody V).IsHermitian) :
    ∃ (c : ℝ) (b : Matrix (Fin M) (Fin M) ℂ), b.IsHermitian ∧
      transform (twoBody V) = (c : ℂ) • 1 + oneBody b + twoBody Vᵀ := by
  let X := transform (twoBody V) - (twoBody V)ᵀ
  have hX : X.IsHermitian := (transform_hermitian hV).sub hV.transpose
  obtain ⟨c, b, hb⟩ := lower_difference V
  change X = c • 1 + oneBody b at hb
  have hb' := congrArg Matrix.conjTranspose hb
  rw [hX.eq, conjTranspose_add, conjTranspose_smul, conjTranspose_one, conjTranspose_oneBody] at hb'
  let a := (2⁻¹ : ℂ) • (b + bᴴ)
  have ha : a.IsHermitian := by simp [a, IsHermitian, conjTranspose_add, add_comm]
  refine ⟨c.re, a, ha, ?_⟩
  rw [twoBody_transpose, ← sub_eq_iff_eq_add]
  change X = _
  calc X = (2⁻¹ : ℂ) • (X + X) := by
         rw [← two_smul ℂ, smul_smul, inv_mul_cancel_of_invertible, one_smul]
       _ = (c.re : ℂ) • 1 + oneBody a := by
         conv_lhs => enter [2]; lhs; rw [hb]
         conv_lhs => enter [2]; rhs; rw [hb']
         rw [show c • (1 : FockOp M) + oneBody b + (star c • 1 + oneBody bᴴ) =
             (c + star c) • 1 + (oneBody b + oneBody bᴴ) by rw [add_smul]; abel,
           smul_add, smul_smul, ← oneBody_add', ← oneBody_smul']
         rw [Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat,
           ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]

end QM.Green.HoleTransform
