/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.Matrix.HermitianCFC
import QM.ManyBody.Lattice.HubbardSector
import QM.ManyBody.Lattice.SpinExchange

/-!
# Spin-space reflection positivity for the attractive Hubbard model

This module proves the matrix-space core of Lieb's theorem 1 (E. H. Lieb, PRL 62, 1201 (1989)) on
the balanced sector `upDnSector M n n`:

1. For Hermitian `W`, the functional-calculus absolute value `|W| = cfc (|·|) W` satisfies
   `|W|² = W²` and `Re Tr(W L W L) ≤ Re Tr(|W| L |W| L)` for every Hermitian `L`. For `U_x < 0`
   at every site, `|W|` is therefore again a ground matrix of `liebOp t U n` (`liebOp_abs_eq`).
2. For any positive semidefinite ground matrix `R`, `ker R` is invariant under every occupation
   projector `L_x` and under `K = hopMatC t n`. By `spinExchange_induction` on the connected graph
   `G`, either `R = 0` or `R.PosDef` (`liebOp_posDef_or_zero`).
3. Consequently every nonzero Hermitian ground matrix is positive or negative definite, and the
   entire complex ground space of `liebOp t U n` is one-dimensional and spanned by a positive
   definite matrix `W₀` (`liebOp_exists_posDef_unique`).

## Main definitions

* `QM.ManyBody.absMat W`: matrix absolute value `cfc (|·|) W`.

## Main results

* `trace_mul_herm_mul_le_abs`: `Re Tr(W L W L) ≤ Re Tr(|W| L |W| L)` for Hermitian `W, L`.
* `liebOp_abs_eq`: spin-space reflection positivity (`|W|` is a ground matrix for `U_x < 0`).
* `liebOp_posDef_or_zero`: Perron–Frobenius dichotomy for positive semidefinite ground matrices.
* `liebOp_exists_posDef_unique`: existence and uniqueness of a positive definite ground matrix.
-/

namespace QM.ManyBody

open Matrix Finset QM.Finite
open scoped ComplexOrder Pointwise

variable {M : ℕ}

/-! ### Reflection positivity: `W ↦ |W|` -/

/-- Matrix absolute value via continuous functional calculus: `|W| = cfc (|·|) W`. -/
noncomputable def absMat {C : Type*} [Fintype C] [DecidableEq C] (W : Matrix C C ℂ) :
    Matrix C C ℂ :=
  cfc (fun x : ℝ => |x|) W

private lemma absMat_eq_sum {C : Type*} [Fintype C] [DecidableEq C] {W : Matrix C C ℂ}
    (hW : W.IsHermitian) :
    absMat W = ∑ i, ((|hW.eigenvalues i| : ℝ) : ℂ) • proj (hW.eigenvectorBasis i) :=
  hW.cfc_eq_sum hW.eigenvectorBasis (mulVec_eigenvectorBasis' hW) (fun x => |x|)

private lemma self_eq_sum {C : Type*} [Fintype C] [DecidableEq C] {W : Matrix C C ℂ}
    (hW : W.IsHermitian) :
    W = ∑ i, ((hW.eigenvalues i : ℝ) : ℂ) • proj (hW.eigenvectorBasis i) := by
  have h := hW.cfc_eq_sum hW.eigenvectorBasis (mulVec_eigenvectorBasis' hW) id
  rwa [cfc_id ℝ W hW.isSelfAdjoint] at h

private lemma proj_mul_proj {C : Type*} [Fintype C] [DecidableEq C]
    (b : OrthonormalBasis C ℂ (EuclideanSpace ℂ C)) (i j : C) :
    proj (b i) * proj (b j) = if i = j then proj (b i) else 0 := by
  ext α β
  simp only [proj, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
  have hsum : (∑ γ, WithLp.ofLp (b i) α * star (WithLp.ofLp (b i) γ) *
      (WithLp.ofLp (b j) γ * star (WithLp.ofLp (b j) β))) =
      WithLp.ofLp (b i) α * star (WithLp.ofLp (b j) β) *
        inner ℂ (b i) (b j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [Pi.star_apply]
    ring
  rw [hsum, orthonormal_iff_ite.mp b.orthonormal i j]
  split_ifs with h
  · subst h; simp [vecMulVec_apply]
  · simp

lemma absMat_isHermitian {C : Type*} [Fintype C] [DecidableEq C] (W : Matrix C C ℂ) :
    (absMat W).IsHermitian :=
  cfc_predicate _ W

lemma absMat_posSemidef {C : Type*} [Fintype C] [DecidableEq C] {W : Matrix C C ℂ}
    (hW : W.IsHermitian) : (absMat W).PosSemidef := by
  rw [absMat_eq_sum hW]
  refine posSemidef_sum _ fun i _ => ?_
  refine (posSemidef_vecMulVec_self_star (WithLp.ofLp (hW.eigenvectorBasis i))).smul ?_
  exact_mod_cast abs_nonneg (hW.eigenvalues i)

lemma absMat_add_posSemidef {C : Type*} [Fintype C] [DecidableEq C] {W : Matrix C C ℂ}
    (hW : W.IsHermitian) : (absMat W + W).PosSemidef := by
  set b := hW.eigenvectorBasis
  set lam := hW.eigenvalues
  have h1 : absMat W = ∑ i, ((|lam i| : ℝ) : ℂ) • proj (b i) := absMat_eq_sum hW
  have h2 : W = ∑ i, ((lam i : ℝ) : ℂ) • proj (b i) := self_eq_sum hW
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine posSemidef_sum _ fun i _ => ?_
  rw [← add_smul, ← Complex.ofReal_add]
  refine (posSemidef_vecMulVec_self_star (WithLp.ofLp (b i))).smul ?_
  exact_mod_cast (by linarith [neg_abs_le (lam i)] : (0 : ℝ) ≤ |lam i| + lam i)

lemma absMat_sub_posSemidef {C : Type*} [Fintype C] [DecidableEq C] {W : Matrix C C ℂ}
    (hW : W.IsHermitian) : (absMat W - W).PosSemidef := by
  set b := hW.eigenvectorBasis
  set lam := hW.eigenvalues
  have h1 : absMat W = ∑ i, ((|lam i| : ℝ) : ℂ) • proj (b i) := absMat_eq_sum hW
  have h2 : W = ∑ i, ((lam i : ℝ) : ℂ) • proj (b i) := self_eq_sum hW
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine posSemidef_sum _ fun i _ => ?_
  rw [← sub_smul, ← Complex.ofReal_sub]
  refine (posSemidef_vecMulVec_self_star (WithLp.ofLp (b i))).smul ?_
  exact_mod_cast sub_nonneg.mpr (le_abs_self (lam i))

lemma absMat_mul_absMat {C : Type*} [Fintype C] [DecidableEq C] {W : Matrix C C ℂ}
    (hW : W.IsHermitian) : absMat W * absMat W = W * W := by
  set b := hW.eigenvectorBasis
  set lam := hW.eigenvalues
  have h1 : absMat W = ∑ i, ((|lam i| : ℝ) : ℂ) • proj (b i) := absMat_eq_sum hW
  have h2 : W = ∑ i, ((lam i : ℝ) : ℂ) • proj (b i) := self_eq_sum hW
  have hmul : ∀ a : C → ℝ,
      (∑ i, (a i : ℂ) • proj (b i)) * (∑ j, (a j : ℂ) • proj (b j)) =
      ∑ i, ((a i * a i : ℝ) : ℂ) • proj (b i) := by
    intro a
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single i]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, proj_mul_proj, ite_eq_left rfl,
        Complex.ofReal_mul]
    · intro j _ hji
      rw [Matrix.smul_mul, Matrix.mul_smul, proj_mul_proj, ite_eq_right (Ne.symm hji),
        smul_zero, smul_zero]
    · simp
  rw [h1, h2, hmul, hmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_mul_abs_self]

lemma absMat_commute {C : Type*} [Fintype C] [DecidableEq C] {W : Matrix C C ℂ}
    (hW : W.IsHermitian) : Commute (absMat W) W := by
  have h := cfc_commute_cfc (fun x : ℝ => |x|) id W
  rwa [cfc_id ℝ W hW.isSelfAdjoint] at h

private lemma trace_proj_mul_herm_mul {C : Type*} [Fintype C]
    {L : Matrix C C ℂ} (hL : L.IsHermitian) (u v : EuclideanSpace ℂ C) :
    (proj u * L * proj v * L).trace = (Complex.normSq (star u.ofLp ⬝ᵥ (L *ᵥ v.ofLp)) : ℂ) := by
  have hstep : proj u * L * proj v =
      (star u.ofLp ⬝ᵥ (L *ᵥ v.ofLp)) • vecMulVec u.ofLp (star v.ofLp) := by
    ext α β
    simp only [proj, Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
  rw [hstep, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have htr : (vecMulVec u.ofLp (star v.ofLp) * L).trace = star v.ofLp ⬝ᵥ (L *ᵥ u.ofLp) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply,
      dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have hconj : star v.ofLp ⬝ᵥ (L *ᵥ u.ofLp) = star (star u.ofLp ⬝ᵥ (L *ᵥ v.ofLp)) := by
    symm
    calc star (star u.ofLp ⬝ᵥ (L *ᵥ v.ofLp))
        = star (L *ᵥ v.ofLp) ⬝ᵥ u.ofLp := (star_dotProduct (L *ᵥ v.ofLp) u.ofLp).symm
      _ = (star v.ofLp ᵥ* Lᴴ) ⬝ᵥ u.ofLp := by rw [star_mulVec]
      _ = star v.ofLp ⬝ᵥ (Lᴴ *ᵥ u.ofLp) := (dotProduct_mulVec _ _ _).symm
      _ = star v.ofLp ⬝ᵥ (L *ᵥ u.ofLp) := by rw [hL.eq]
  rw [htr, hconj, Complex.star_def, Complex.mul_conj]

/-- **Trace inequality for `|W|`**: for Hermitian `W` and `L`,
`Re Tr(W L W L) ≤ Re Tr(|W| L |W| L)`. -/
lemma trace_mul_herm_mul_le_abs {C : Type*} [Fintype C] [DecidableEq C]
    {W L : Matrix C C ℂ} (hW : W.IsHermitian) (hL : L.IsHermitian) :
    (W * L * W * L).trace.re ≤ (absMat W * L * absMat W * L).trace.re := by
  set b := hW.eigenvectorBasis
  set lam := hW.eigenvalues
  have h1 : absMat W = ∑ i, ((|lam i| : ℝ) : ℂ) • proj (b i) := absMat_eq_sum hW
  have h2 : W = ∑ i, ((lam i : ℝ) : ℂ) • proj (b i) := self_eq_sum hW
  have hexp : ∀ a : C → ℝ,
      ((∑ i, (a i : ℂ) • proj (b i)) * L * (∑ j, (a j : ℂ) • proj (b j)) * L).trace.re =
      ∑ i, ∑ j, a i * a j * Complex.normSq (star (b i).ofLp ⬝ᵥ (L *ᵥ (b j).ofLp)) := by
    intro a
    have hmul : (∑ i, (a i : ℂ) • proj (b i)) * L * (∑ j, (a j : ℂ) • proj (b j)) * L =
        ∑ i, ∑ j, ((a i : ℂ) * (a j : ℂ)) • (proj (b i) * L * proj (b j) * L) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
        smul_smul]
    rw [hmul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul, trace_proj_mul_herm_mul hL]
    rw [show ((a i : ℂ) * (a j : ℂ)) *
        (Complex.normSq (star (b i).ofLp ⬝ᵥ (L *ᵥ (b j).ofLp)) : ℂ) =
        (((a i * a j * Complex.normSq (star (b i).ofLp ⬝ᵥ (L *ᵥ (b j).ofLp))) : ℝ) : ℂ) by
      push_cast; ring]
    exact Complex.ofReal_re _
  rw [h1, h2, hexp, hexp]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
  rw [← abs_mul]
  exact le_abs_self _

/-- For Hermitian `A`, the energy quadratic form is `2 Tr(K A²) + Σ_x U_x Tr(A L_x A L_x)`. -/
private lemma trace_liebOp_hermitian (t : Matrix (Fin M) (Fin M) ℝ)
    (U : Fin M → ℝ) {n : ℕ} {A : Matrix (Conf M n) (Conf M n) ℂ} (hA : A.IsHermitian) :
    (Aᴴ * liebOp t U n A).trace =
      (2 : ℂ) * (hopMatC t n * (A * A)).trace +
        ∑ x, (U x : ℂ) * (A * occMat n x * A * occMat n x).trace := by
  rw [hA.eq, liebOp, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add]
  have h1 : (A * (hopMatC t n * A)).trace = (hopMatC t n * (A * A)).trace := by
    rw [Matrix.trace_mul_comm A (hopMatC t n * A), mul_assoc]
  have h2 : (A * (A * hopMatC t n)).trace = (hopMatC t n * (A * A)).trace := by
    rw [← mul_assoc, Matrix.trace_mul_comm (A * A) (hopMatC t n)]
  rw [h1, h2, Finset.mul_sum, Matrix.trace_sum]
  have h3 : ∑ x, (A * ((U x : ℂ) • (occMat n x * A * occMat n x))).trace =
      ∑ x, (U x : ℂ) * (A * occMat n x * A * occMat n x).trace := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, ← mul_assoc]
  rw [h3]
  ring

/-- **Spin-space reflection positivity**: for `U_x < 0` and Hermitian ground state `W`, `|W|` is
again a ground state of `liebOp`. -/
theorem liebOp_abs_eq {t : Matrix (Fin M) (Fin M) ℝ}
    {U : Fin M → ℝ} (hU : ∀ x, U x < 0) {n : ℕ} {E : ℝ}
    (hbound : ∀ W : Matrix (Conf M n) (Conf M n) ℂ,
      E * (Wᴴ * W).trace.re ≤ (Wᴴ * liebOp t U n W).trace.re)
    (hvar : ∀ W : Matrix (Conf M n) (Conf M n) ℂ,
      (Wᴴ * liebOp t U n W).trace.re = E * (Wᴴ * W).trace.re →
      liebOp t U n W = (E : ℂ) • W)
    {W : Matrix (Conf M n) (Conf M n) ℂ} (hW : W.IsHermitian)
    (hEig : liebOp t U n W = (E : ℂ) • W) :
    liebOp t U n (absMat W) = (E : ℂ) • absMat W := by
  apply hvar
  apply le_antisymm _ (hbound (absMat W))
  have hnorm : ((absMat W)ᴴ * absMat W).trace = (Wᴴ * W).trace := by
    rw [(absMat_isHermitian W).eq, hW.eq, absMat_mul_absMat hW]
  have hEeq : (Wᴴ * liebOp t U n W).trace.re = E * (Wᴴ * W).trace.re := by
    rw [hEig, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [hnorm, ← hEeq, trace_liebOp_hermitian t U (absMat_isHermitian W),
    trace_liebOp_hermitian t U hW, absMat_mul_absMat hW]
  simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  refine add_le_add (le_refl _) (Finset.sum_le_sum fun x _ => ?_)
  exact mul_le_mul_of_nonpos_left
    (trace_mul_herm_mul_le_abs hW (occMat_isHermitian n x)) (hU x).le

/-! ### Perron–Frobenius for positive semidefinite ground states -/

private lemma occProd_eq_single {n : ℕ} (α : Conf M n) (v : Conf M n → ℂ) :
    (fun β : Conf M n => (∏ x ∈ α.1, (occF x β : ℂ)) * v β) = v α • Pi.single α 1 := by
  funext β
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hβα : β = α
  · subst hβα
    have hone : ∏ x ∈ β.1, (occF x β : ℂ) = 1 :=
      Finset.prod_eq_one fun x hx => by simp [occF, hx]
    simp [hone]
  · have hnot : ¬ α.1 ⊆ β.1 := fun hsub =>
      hβα (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [α.2, β.2])).symm)
    obtain ⟨x, hxα, hxβ⟩ := Finset.not_subset.mp hnot
    have hzero : ∏ z ∈ α.1, (occF z β : ℂ) = 0 :=
      Finset.prod_eq_zero hxα (by simp [occF, hxβ])
    simp [hzero, Pi.single_eq_of_ne hβα]

/-- **Perron–Frobenius**: on a connected graph with `U_x < 0` everywhere, every positive
semidefinite ground matrix of `liebOp` is either `0` or positive definite. -/
theorem liebOp_posDef_or_zero {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    {G : SimpleGraph (Fin M)} (hG : G.Connected) (hGt : ∀ x y, G.Adj x y → t x y ≠ 0)
    {U : Fin M → ℝ} (hU : ∀ x, U x < 0) {n : ℕ} {E : ℝ}
    {R : Matrix (Conf M n) (Conf M n) ℂ} (hR : R.PosSemidef)
    (hEig : liebOp t U n R = (E : ℂ) • R) :
    R = 0 ∨ R.PosDef := by
  by_cases hpd : R.PosDef
  · exact Or.inr hpd
  left
  have hker_step : ∀ v : Conf M n → ℂ, R *ᵥ v = 0 →
      (∀ x, R *ᵥ (occMat n x *ᵥ v) = 0) ∧ R *ᵥ (hopMatC t n *ᵥ v) = 0 := by
    intro v hv
    have hEqv : liebOp t U n R *ᵥ v = 0 := by
      rw [hEig, Matrix.smul_mulVec, hv, smul_zero]
    have hdot : star v ⬝ᵥ (liebOp t U n R *ᵥ v) = 0 := by rw [hEqv, dotProduct_zero]
    have h1 : (hopMatC t n * R) *ᵥ v = 0 := by rw [← Matrix.mulVec_mulVec, hv, mulVec_zero]
    have h2 : star v ⬝ᵥ ((R * hopMatC t n) *ᵥ v) = 0 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hvec : star v ᵥ* R = 0 := by
        have h := congrArg star hv
        rw [star_mulVec, hR.isHermitian.eq, star_zero] at h
        exact h
      rw [hvec, zero_dotProduct]
    have hsum0 : ∑ x, (U x : ℂ) *
        (star (occMat n x *ᵥ v) ⬝ᵥ (R *ᵥ (occMat n x *ᵥ v))) = 0 := by
      rw [liebOp, Matrix.add_mulVec, Matrix.add_mulVec, h1, zero_add, dotProduct_add, h2,
        zero_add, Matrix.sum_mulVec, dotProduct_sum] at hdot
      rw [← hdot]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      refine congrArg ((U x : ℂ) * ·) ?_
      calc star (occMat n x *ᵥ v) ⬝ᵥ (R *ᵥ (occMat n x *ᵥ v))
          = (star v ᵥ* (occMat n x)ᴴ) ⬝ᵥ (R *ᵥ (occMat n x *ᵥ v)) := by rw [star_mulVec]
        _ = star v ⬝ᵥ ((occMat n x)ᴴ *ᵥ (R *ᵥ (occMat n x *ᵥ v))) :=
              (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star v ⬝ᵥ ((occMat n x * R * occMat n x) *ᵥ v) := by
              rw [(occMat_isHermitian n x).eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hre0 : ∑ x, U x * (star (occMat n x *ᵥ v) ⬝ᵥ (R *ᵥ (occMat n x *ᵥ v))).re = 0 := by
      rw [← Complex.zero_re, ← hsum0, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hnonpos : ∀ x ∈ (univ : Finset (Fin M)),
        U x * (star (occMat n x *ᵥ v) ⬝ᵥ (R *ᵥ (occMat n x *ᵥ v))).re ≤ 0 := fun x _ =>
      mul_nonpos_of_nonpos_of_nonneg (hU x).le (hR.re_dotProduct_nonneg _)
    have hL : ∀ x : Fin M, R *ᵥ (occMat n x *ᵥ v) = 0 := by
      intro x
      have hx := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hre0 x (mem_univ x)
      have hre_x : (star (occMat n x *ᵥ v) ⬝ᵥ (R *ᵥ (occMat n x *ᵥ v))).re = 0 :=
        (mul_eq_zero.mp hx).resolve_left (hU x).ne
      have him_x : (star (occMat n x *ᵥ v) ⬝ᵥ (R *ᵥ (occMat n x *ᵥ v))).im = 0 := by
        have hconj : star (star (occMat n x *ᵥ v) ⬝ᵥ (R *ᵥ (occMat n x *ᵥ v))) =
            star (occMat n x *ᵥ v) ⬝ᵥ (R *ᵥ (occMat n x *ᵥ v)) := by
          calc star (star (occMat n x *ᵥ v) ⬝ᵥ (R *ᵥ (occMat n x *ᵥ v)))
              = star (R *ᵥ (occMat n x *ᵥ v)) ⬝ᵥ (occMat n x *ᵥ v) :=
                  (star_dotProduct (R *ᵥ (occMat n x *ᵥ v)) (occMat n x *ᵥ v)).symm
            _ = (star (occMat n x *ᵥ v) ᵥ* Rᴴ) ⬝ᵥ (occMat n x *ᵥ v) := by
                  rw [star_mulVec]
            _ = star (occMat n x *ᵥ v) ⬝ᵥ (Rᴴ *ᵥ (occMat n x *ᵥ v)) :=
                  (dotProduct_mulVec _ _ _).symm
            _ = star (occMat n x *ᵥ v) ⬝ᵥ (R *ᵥ (occMat n x *ᵥ v)) := by
                  rw [hR.isHermitian.eq]
        have him := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at him
        linarith
      exact hR.dotProduct_mulVec_zero_iff.mp (Complex.ext hre_x him_x)
    have hK : R *ᵥ (hopMatC t n *ᵥ v) = 0 := by
      rw [liebOp, Matrix.add_mulVec, Matrix.add_mulVec, h1, zero_add, Matrix.sum_mulVec] at hEqv
      have hint0 : ∑ x, ((U x : ℂ) • (occMat n x * R * occMat n x)) *ᵥ v = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hL x, mulVec_zero,
          smul_zero]
      rw [hint0, add_zero, ← Matrix.mulVec_mulVec] at hEqv
      exact hEqv
    exact ⟨hL, hK⟩
  have hker_prod : ∀ (s : Finset (Fin M)) (v : Conf M n → ℂ),
      R *ᵥ v = 0 → R *ᵥ (fun β => (∏ x ∈ s, (occF x β : ℂ)) * v β) = 0 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro v hv; simpa using hv
    | cons a s ha ih =>
      intro v hv
      have hstep : (fun β : Conf M n => (∏ x ∈ s.cons a ha, (occF x β : ℂ)) * v β) =
          occMat n a *ᵥ (fun β : Conf M n => (∏ x ∈ s, (occF x β : ℂ)) * v β) := by
        funext β
        rw [occMat, Matrix.mulVec_diagonal, Finset.prod_cons, mul_assoc]
      rw [hstep]
      exact (hker_step _ (ih v hv)).1 a
  have hker_coord : ∀ (v : Conf M n → ℂ) (α : Conf M n),
      R *ᵥ v = 0 → v α ≠ 0 → R *ᵥ Pi.single α 1 = 0 := by
    intro v α hv hvα
    have h := hker_prod α.1 v hv
    rw [occProd_eq_single α v, Matrix.mulVec_smul] at h
    exact (smul_eq_zero.mp h).resolve_left hvα
  obtain ⟨v, hv0, hv⟩ : ∃ v : Conf M n → ℂ, v ≠ 0 ∧ R *ᵥ v = 0 := by
    have hninj : ¬ Function.Injective R.mulVec := by
      rwa [hR.posDef_iff_mulVec_injective] at hpd
    rw [Function.Injective] at hninj
    push Not at hninj
    obtain ⟨v₁, v₂, hmv, hne⟩ := hninj
    refine ⟨v₁ - v₂, sub_ne_zero.mpr hne, ?_⟩
    rw [Matrix.mulVec_sub, hmv, sub_self]
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : Conf M n, v α₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv0 (funext hall)
  have hP0 : R *ᵥ Pi.single α₀ 1 = 0 := hker_coord v α₀ hv hα₀
  let toSec : Conf M n → SpinSector (Fin M) n := fun α => ⟨α.1, α.2⟩
  let ofSec : SpinSector (Fin M) n → Conf M n := fun s => ⟨s.1, s.2⟩
  have hAll : ∀ s : SpinSector (Fin M) n, R *ᵥ Pi.single (ofSec s) 1 = 0 := by
    refine spinExchange_induction G hG (fun s => R *ᵥ Pi.single (ofSec s) 1 = 0) (toSec α₀) hP0 ?_
    intro x y hxy s hs
    set α := ofSec s
    set β := ofSec (Equiv.swap x y • s)
    by_cases hβα : β = α
    · rwa [hβα]
    · have hKv : R *ᵥ (hopMatC t n *ᵥ Pi.single α 1) = 0 := (hker_step _ hs).2
      have hswap : β.1 = Equiv.swap x y • α.1 := Set.powersetCard.coe_smul
      have hKβα : (hopMatC t n *ᵥ Pi.single α 1) β ≠ 0 := by
        simp only [Matrix.mulVec_single, Pi.smul_apply, col_apply, MulOpposite.smul_eq_mul_unop,
          MulOpposite.unop_op, mul_one]
        exact hopMatC_swap_ne_zero ht (hGt x y hxy) α β hswap hβα
      exact hker_coord _ β hKv hKβα
  refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
  have hw : w = ∑ α : Conf M n, w α • Pi.single α 1 := by
    funext α; simp [Finset.sum_apply, Pi.single_apply]
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec, hw, Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [Matrix.mulVec_smul, hAll (toSec α), smul_zero]

/-! ### Uniqueness and positivity of the `(n, n)` ground state -/

/-- Every nonzero Hermitian ground matrix of `liebOp` is positive definite or negative definite. -/
theorem liebOp_hermitian_posDef_or_neg {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    {G : SimpleGraph (Fin M)} (hG : G.Connected) (hGt : ∀ x y, G.Adj x y → t x y ≠ 0)
    {U : Fin M → ℝ} (hU : ∀ x, U x < 0) {n : ℕ} (hn : n ≤ M) {E : ℝ}
    (hbound : ∀ W : Matrix (Conf M n) (Conf M n) ℂ,
      E * (Wᴴ * W).trace.re ≤ (Wᴴ * liebOp t U n W).trace.re)
    (hvar : ∀ W : Matrix (Conf M n) (Conf M n) ℂ,
      (Wᴴ * liebOp t U n W).trace.re = E * (Wᴴ * W).trace.re →
      liebOp t U n W = (E : ℂ) • W)
    {W : Matrix (Conf M n) (Conf M n) ℂ} (hW : W.IsHermitian)
    (hEig : liebOp t U n W = (E : ℂ) • W) (hW0 : W ≠ 0) :
    W.PosDef ∨ (-W).PosDef := by
  have : Nonempty (Conf M n) := by
    obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin M)))
      (by simpa using hn)
    exact ⟨⟨s, hs⟩⟩
  have hAbsEig := liebOp_abs_eq hU hbound hvar hW hEig
  have hAddEig : liebOp t U n (absMat W + W) = (E : ℂ) • (absMat W + W) := by
    rw [liebOp_add, hAbsEig, hEig, smul_add]
  have hSubEig : liebOp t U n (absMat W - W) = (E : ℂ) • (absMat W - W) := by
    rw [liebOp_sub, hAbsEig, hEig, smul_sub]
  have hAdd := liebOp_posDef_or_zero ht hG hGt hU (absMat_add_posSemidef hW) hAddEig
  have hSub := liebOp_posDef_or_zero ht hG hGt hU (absMat_sub_posSemidef hW) hSubEig
  rcases hSub with hSub0 | hSubPD
  · left
    have heq : W = absMat W := (sub_eq_zero.mp hSub0).symm
    rcases liebOp_posDef_or_zero ht hG hGt hU (absMat_posSemidef hW) hAbsEig with h0 | hpd
    · exact absurd (heq.trans h0) hW0
    · rwa [heq]
  · rcases hAdd with hAdd0 | hAddPD
    · right
      have heq : -W = absMat W := (eq_neg_of_add_eq_zero_left hAdd0).symm
      rcases liebOp_posDef_or_zero ht hG hGt hU (absMat_posSemidef hW) hAbsEig with h0 | hpd
      · exact absurd (neg_eq_zero.mp (heq.trans h0)) hW0
      · rwa [heq]
    · exfalso
      have hprod : (absMat W + W) * (absMat W - W) = 0 := by
        rw [add_mul, mul_sub, mul_sub, absMat_mul_absMat hW, (absMat_commute hW).eq]
        abel
      obtain ⟨α⟩ := ‹Nonempty (Conf M n)›
      have hene : (Pi.single α (1 : ℂ) : Conf M n → ℂ) ≠ 0 := by
        intro h; have := congrFun h α; simp at this
      have h1 : (absMat W - W) *ᵥ Pi.single α 1 ≠ 0 := fun h =>
        hene (hSubPD.mulVec_injective (by rw [h, mulVec_zero]))
      have h2 : (absMat W + W) *ᵥ ((absMat W - W) *ᵥ Pi.single α 1) ≠ 0 := fun h =>
        h1 (hAddPD.mulVec_injective (by rw [h, mulVec_zero]))
      rw [Matrix.mulVec_mulVec, hprod, Matrix.zero_mulVec] at h2
      exact h2 rfl

/-- **Existence and uniqueness of the positive definite ground matrix** of `liebOp`. -/
theorem liebOp_exists_posDef_unique {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    {G : SimpleGraph (Fin M)} (hG : G.Connected) (hGt : ∀ x y, G.Adj x y → t x y ≠ 0)
    {U : Fin M → ℝ} (hU : ∀ x, U x < 0) {n : ℕ} (hn : n ≤ M) {E : ℝ}
    (hbound : ∀ W : Matrix (Conf M n) (Conf M n) ℂ,
      E * (Wᴴ * W).trace.re ≤ (Wᴴ * liebOp t U n W).trace.re)
    (hvar : ∀ W : Matrix (Conf M n) (Conf M n) ℂ,
      (Wᴴ * liebOp t U n W).trace.re = E * (Wᴴ * W).trace.re →
      liebOp t U n W = (E : ℂ) • W)
    (hex : ∃ W : Matrix (Conf M n) (Conf M n) ℂ, W ≠ 0 ∧ liebOp t U n W = (E : ℂ) • W) :
    ∃ W₀ : Matrix (Conf M n) (Conf M n) ℂ, W₀.PosDef ∧ liebOp t U n W₀ = (E : ℂ) • W₀ ∧
      ∀ W, liebOp t U n W = (E : ℂ) • W → ∃ c : ℂ, W = c • W₀ := by
  have : Nonempty (Conf M n) := by
    obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin M)))
      (by simpa using hn)
    exact ⟨⟨s, hs⟩⟩
  have hdecomp : ∀ W : Matrix (Conf M n) (Conf M n) ℂ, liebOp t U n W = (E : ℂ) • W →
      ∃ A B : Matrix (Conf M n) (Conf M n) ℂ,
        A.IsHermitian ∧ B.IsHermitian ∧
        liebOp t U n A = (E : ℂ) • A ∧ liebOp t U n B = (E : ℂ) • B ∧
        W = A + Complex.I • B := by
    intro W hW
    have hW' : liebOp t U n Wᴴ = (E : ℂ) • Wᴴ := by
      rw [liebOp_conjTranspose ht, hW, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    let A := (2⁻¹ : ℂ) • (W + Wᴴ)
    let B := (-(2⁻¹ : ℂ) * Complex.I) • (W - Wᴴ)
    refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Matrix.IsHermitian, A, conjTranspose_smul, conjTranspose_add,
        conjTranspose_conjTranspose]
      rw [add_comm]; simp
    · simp only [Matrix.IsHermitian, B, conjTranspose_smul, conjTranspose_sub,
        conjTranspose_conjTranspose, star_mul', star_neg, Complex.star_def, Complex.conj_I]
      have h2 : (starRingEnd ℂ) (2⁻¹ : ℂ) = 2⁻¹ := by
        rw [map_inv₀, map_ofNat]
      rw [h2, ← neg_sub W Wᴴ, smul_neg, ← neg_smul]
      refine congrArg (· • (W - Wᴴ)) ?_
      ring
    · simp only [A, liebOp_smul, liebOp_add, hW, hW', smul_add, smul_comm (2⁻¹ : ℂ) (E : ℂ)]
    · simp only [B, liebOp_smul, liebOp_sub, hW, hW', smul_sub,
        smul_comm (-(2⁻¹ : ℂ) * Complex.I) (E : ℂ)]
    · ext α β
      simp only [A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hI : Complex.I * (-(2⁻¹ : ℂ) * Complex.I * (W α β - Wᴴ α β)) =
          (2⁻¹ : ℂ) * (W α β - Wᴴ α β) := by
        linear_combination -(2⁻¹ : ℂ) * (W α β - Wᴴ α β) * Complex.I_mul_I
      rw [hI]
      ring
  obtain ⟨W_init, hW_init0, hW_initE⟩ := hex
  obtain ⟨A, B, hA, hB, hAE, hBE, hAB⟩ := hdecomp W_init hW_initE
  have hH_ex : ∃ H : Matrix (Conf M n) (Conf M n) ℂ,
      H.IsHermitian ∧ H ≠ 0 ∧ liebOp t U n H = (E : ℂ) • H := by
    by_cases hA0 : A = 0
    · refine ⟨B, hB, ?_, hBE⟩
      intro hB0; exact hW_init0 (by simp [hAB, hA0, hB0])
    · exact ⟨A, hA, hA0, hAE⟩
  obtain ⟨H, hH, hH0, hHE⟩ := hH_ex
  obtain ⟨W₀, hW₀PD, hW₀E⟩ : ∃ W₀ : Matrix (Conf M n) (Conf M n) ℂ,
      W₀.PosDef ∧ liebOp t U n W₀ = (E : ℂ) • W₀ := by
    rcases liebOp_hermitian_posDef_or_neg ht hG hGt hU hn hbound hvar hH hHE hH0 with h | h
    · exact ⟨H, h, hHE⟩
    · refine ⟨-H, h, ?_⟩
      rw [show -H = (-1 : ℂ) • H by simp, liebOp_smul, hHE, smul_comm]
  obtain ⟨α⟩ := ‹Nonempty (Conf M n)›
  have hdiag_pos : 0 < (W₀ α α).re := (Complex.pos_iff.mp (hW₀PD.diag_pos (i := α))).1
  have hHerm_uniq : ∀ X : Matrix (Conf M n) (Conf M n) ℂ,
      X.IsHermitian → liebOp t U n X = (E : ℂ) • X → ∃ r : ℝ, X = (r : ℂ) • W₀ := by
    intro X hX hXE
    let r : ℝ := (X α α).re / (W₀ α α).re
    refine ⟨r, ?_⟩
    set D := X - (r : ℂ) • W₀
    have hD : D.IsHermitian := by
      have hr : ((r : ℂ) • W₀).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_smul, hW₀PD.isHermitian.eq, Complex.star_def,
          Complex.conj_ofReal]
      exact hX.sub hr
    have hDE : liebOp t U n D = (E : ℂ) • D := by
      rw [liebOp_sub, liebOp_smul, hXE, hW₀E, smul_comm, smul_sub]
    have hDα : (D α α).re = 0 := by
      simp only [D, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, r]
      rw [div_mul_cancel₀ _ hdiag_pos.ne', sub_self]
    have hD0 : D = 0 := by
      by_contra hDne
      rcases liebOp_hermitian_posDef_or_neg ht hG hGt hU hn hbound hvar hD hDE hDne with
        hpd | hnd
      · have hpos : 0 < (D α α).re := (Complex.pos_iff.mp (hpd.diag_pos (i := α))).1
        linarith
      · have hpos : 0 < ((-D) α α).re := (Complex.pos_iff.mp (hnd.diag_pos (i := α))).1
        simp only [Matrix.neg_apply, Complex.neg_re] at hpos
        linarith
    exact sub_eq_zero.mp hD0
  refine ⟨W₀, hW₀PD, hW₀E, fun W hW => ?_⟩
  obtain ⟨A', B', hA', hB', hA'E, hB'E, hWAB⟩ := hdecomp W hW
  obtain ⟨r₁, rfl⟩ := hHerm_uniq A' hA' hA'E
  obtain ⟨r₂, rfl⟩ := hHerm_uniq B' hB' hB'E
  refine ⟨(r₁ : ℂ) + Complex.I * (r₂ : ℂ), ?_⟩
  rw [hWAB, add_smul, mul_smul]

end QM.ManyBody
