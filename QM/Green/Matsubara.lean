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
* `tendsto_matsubaraGreen_fermion_jump` verifies the equal-time jump `G_ij(0) - G_ij(0⁻) = -δ_ij`
  from the canonical anticommutation relations.
* `matsubaraTransform_oneMode_free` evaluates the single free fermionic mode propagator
  `G(iω_n) = (iω_n - (ε - μ))⁻¹` for every `n : ℤ`.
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

/-- Sanity check: for fermionic creation and annihilation operators (`ζ = -1`), the equal-time jump
at `τ = 0` is `G_ij(0) - G_ij(0⁻) = -⟨{c_i, c_j†}⟩ = -δ_ij`. -/
theorem tendsto_matsubaraGreen_fermion_jump {K : FockOp M} (hK : K.IsHermitian) (β : ℝ)
    (i j : Fin M) :
    Filter.Tendsto
      (fun τ => matsubaraGreen K β (-1) (ann i) (cre j) 0 -
        matsubaraGreen K β (-1) (ann i) (cre j) τ)
      (nhdsWithin 0 (Set.Iio 0)) (nhds (-(if i = j then (1 : ℂ) else 0))) := by
  have h := tendsto_matsubaraGreen_jump hK β (-1) (ann i) (cre j)
  have hlim : -(trace (gibbs K β * (ann i * cre j)) -
      (-1 : ℂ) * trace (gibbs K β * (cre j * ann i))) = -(if i = j then (1 : ℂ) else 0) := by
    rw [neg_one_mul, sub_neg_eq_add, ← trace_add, ← Matrix.mul_add, ann_mul_cre_add]
    split_ifs <;> simp [trace_gibbs hK β]
  rwa [hlim] at h

/-- Sanity check (single free fermionic mode): for `K = ε c†c - μ N̂`, the fermionic Matsubara
Green's function is `G(iω_n) = (iω_n - (ε - μ))⁻¹` for every `n : ℤ`. -/
theorem matsubaraTransform_oneMode_free {β : ℝ} (hβ : 0 < β) (ε μ : ℝ) (n : ℤ) :
    matsubaraTransform ((ε : ℂ) • num (0 : Fin 1) - (μ : ℂ) • numTot) β (-1)
        (ann 0) (cre 0) (fermionFreq β n) =
      (I * fermionFreq β n - ((ε - μ : ℝ) : ℂ))⁻¹ := by
  set K : FockOp 1 := (ε : ℂ) • num (0 : Fin 1) - (μ : ℂ) • numTot
  have hKeq : K = ((ε - μ : ℝ) : ℂ) • num (0 : Fin 1) := by
    simp only [K, numTot, Fin.sum_univ_one, Complex.ofReal_sub, sub_smul]
  have hK : K.IsHermitian := by
    rw [hKeq]
    have hcoeff : IsSelfAdjoint ((ε - μ : ℝ) : ℂ) := by
      rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
    exact IsSelfAdjoint.smul hcoeff (num_isHermitian 0)
  let b : OrthonormalBasis (Finset (Fin 1)) ℂ (Fock 1) :=
    EuclideanSpace.basisFun (Finset (Fin 1)) ℂ
  let E : Finset (Fin 1) → ℝ := fun s => if (0 : Fin 1) ∈ s then ε - μ else 0
  have hb_ofLp : ∀ s : Finset (Fin 1), WithLp.ofLp (b s) = Pi.single s (1 : ℂ) := by
    intro s
    funext t
    simp [b, Pi.single_apply, eq_comm]
  have hb : ∀ s, K *ᵥ WithLp.ofLp (b s) = (E s : ℂ) • WithLp.ofLp (b s) := by
    intro s
    rw [hKeq, smul_mulVec, hb_ofLp, num_mulVec_single, smul_smul]
    congr 1
    simp only [E]
    split_ifs <;> simp
  rw [matsubaraTransform_eq_sum hK b hb hβ (cexp_fermionFreq hβ.ne' n)
    (fermionFreq_ne_zero hβ.ne' n) (ann 0) (cre 0)]
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 1) ∈ s
    · right
      ext x
      have hx : x = 0 := Fin.eq_zero x
      subst hx
      simp [h0]
    · left
      ext x
      have hx : x = 0 := Fin.eq_zero x
      subst hx
      simp [h0]
  have hne01 : (∅ : Finset (Fin 1)) ≠ {0} := by decide
  have hann : ∀ s : Finset (Fin 1),
      ann (0 : Fin 1) *ᵥ Pi.single s (1 : ℂ) =
        if (0 : Fin 1) ∈ s then Pi.single ∅ 1 else 0 := by
    intro s
    rw [ann_mulVec_single]
    split_ifs with hs
    · have hs' : s = {0} := by
        ext x; have hx := Fin.eq_zero x; subst hx; simp [hs]
      subst hs'
      have hbelow : below (0 : Fin 1) ∅ = 0 := by decide
      simp [jwSign, hbelow]
    · rfl
  have hcre : ∀ s : Finset (Fin 1),
      cre (0 : Fin 1) *ᵥ Pi.single s (1 : ℂ) =
        if (0 : Fin 1) ∉ s then Pi.single {0} 1 else 0 := by
    intro s
    rw [cre_mulVec_single]
    by_cases hs : (0 : Fin 1) ∈ s
    · simp [hs]
    · have hs' : s = ∅ := by
        ext x; have hx := Fin.eq_zero x; subst hx; simp [hs]
      subst hs'
      have hbelow : below (0 : Fin 1) ∅ = 0 := by decide
      simp [jwSign, hbelow]
  have hdot : ∀ s t : Finset (Fin 1),
      star (Pi.single s (1 : ℂ)) ⬝ᵥ Pi.single t (1 : ℂ) = if s = t then 1 else 0 := by
    intro s t
    rw [dotProduct_single]
    simp [Pi.single_apply, eq_comm]
  simp_rw [hb_ofLp, hann, hcre]
  rw [huniv]
  simp only [Finset.sum_pair hne01, Finset.notMem_empty, Finset.mem_singleton, not_true_eq_false,
    ite_false, ite_true, not_false_eq_true, dotProduct_zero, mul_zero, zero_mul, zero_div,
    add_zero, zero_add, hdot, E, Complex.ofReal_zero, sub_zero, neg_one_mul, sub_neg_eq_add]
  have hZ : (Real.exp 0 + Real.exp (-β * (ε - μ)) : ℝ) ≠ 0 := by positivity
  have hsum1 :
      ((Real.exp 0 / (Real.exp 0 + Real.exp (-β * (ε - μ))) : ℝ) : ℂ) +
        ((Real.exp (-β * (ε - μ)) / (Real.exp 0 + Real.exp (-β * (ε - μ))) : ℝ) : ℂ) =
        1 := by
    rw [← Complex.ofReal_add, ← add_div, div_self hZ, Complex.ofReal_one]
  rw [hsum1, one_mul, one_mul, one_div]

end QM.Green
