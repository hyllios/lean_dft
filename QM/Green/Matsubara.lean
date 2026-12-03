/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.Matsubara
import QM.Green.GibbsState

/-!
# Matsubara values of the retarded Green's function

## Main results

* `matsubaraTransform_eq_greenState` identifies the positive fermionic frequencies of the
  grand-canonical Matsubara transform with values of the retarded function at μ + iω.
-/

namespace QM.Green

open QM.ManyBody Matrix Complex

variable {M : ℕ}

private lemma dot_ann_cre (φ ψ : Fock M) (i j : Fin M) :
    (star φ.ofLp ⬝ᵥ (ann i *ᵥ ψ.ofLp)) * (star ψ.ofLp ⬝ᵥ (cre j *ᵥ φ.ofLp)) =
      inner ℂ φ (annOp i ψ) * star (inner ℂ φ (annOp j ψ)) := by
  have hm (O : FockOp M) (u v : Fock M) : star u.ofLp ⬝ᵥ (O *ᵥ v.ofLp) =
      inner ℂ u (toFockCLM O v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [hm, hm]
  change inner ℂ φ (annOp i ψ) * inner ℂ ψ (creOp j φ) = _
  rw [inner_creOp]
  exact congrArg (inner ℂ φ (annOp i ψ) * ·) (inner_conj_symm _ _).symm

/-- At each positive fermionic frequency, the grand-canonical Matsubara transform
equals the retarded Green's function of the Gibbs state at μ + iω. -/
theorem matsubaraTransform_eq_greenState {H : FockOp M} (hH : H.IsHermitian)
    (hc : IsNumConserving H) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (n : ℕ) (i j : Fin M) :
    matsubaraTransform (H - (μ : ℂ) • numTot) β (-1) (ann i) (cre j) (fermionFreq β n) =
      greenState H (gibbs (H - (μ : ℂ) • numTot) β) (I * fermionFreq β n + μ) i j := by
  let b := numBasis hH
  let E := numBasisEnergy hH
  have hb (s : Finset (Fin M)) := (numBasis_eigen hH hc s).1
  have hN (s : Finset (Fin M)) := (numBasis_eigen hH hc s).2
  have hK : (H - (μ : ℂ) • numTot).IsHermitian :=
    hH.sub (IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) numTot_isHermitian)
  have hω : 0 < fermionFreq β n := by unfold fermionFreq; push_cast; positivity
  have hz : 0 < (I * fermionFreq β n + (μ : ℂ)).im := by simpa using hω
  rw [matsubaraTransform_eq_sum hK b (E := fun s => E s - μ * s.card)
    (fun s => mulVec_sub_numTot (hb s) (hN s) μ) hβ (cexp_fermionFreq hβ.ne' _) hω.ne',
    greenState_gibbs b hH hb hN β μ hz, greenEns_eq_pairs hH b hb _ hz, Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [dot_ann_cre]
  let w := gibbsWeight β μ E Finset.card
  change ((w k : ℂ) - -1 * (w l : ℂ)) * pairWeight b k l i j /
      (I * fermionFreq β n - (↑(E l - μ * l.card) - ↑(E k - μ * k.card))) =
    (I * fermionFreq β n + μ - ↑(E l - E k))⁻¹ *
      (↑(w k + w l) * pairWeight b k l i j)
  by_cases hn : l.card = k.card + 1
  · have hd : I * fermionFreq β n - (↑(E l - μ * l.card) - ↑(E k - μ * k.card)) =
        I * fermionFreq β n + μ - ↑(E l - E k) := by
      rw [hn]
      push_cast
      ring
    rw [hd, neg_one_mul, sub_neg_eq_add, ofReal_add, div_eq_mul_inv, mul_comm]
  · have hz' : pairWeight b k l i j = 0 := by
      rw [pairWeight_eq_zero_of_num hN hn]; rfl
    simp [hz']

end QM.Green
