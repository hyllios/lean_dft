/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Scope.Degeneracy
import DFT.Scope.Representability

/-!
# Four sites with complex hopping

The columns of `frame` are orthogonal with squared norm four. The Gaussian-integer
Hamiltonian is minus their outer-product sum. The squared moduli of its entries
give an invertible map from four ensemble weights to site densities.

## Main results

* `fourSites_field_phase` gives field uniqueness and excludes real ensembles at the center.
* `fourSites_open` gives a full-dimensional neighbourhood in the unit-sum hyperplane.
-/

namespace DFT.Lattice.Degeneracy

open Matrix Set Complex DFT.Scope
open scoped ComplexOrder
noncomputable section

private def frame : Matrix (Fin 4) (Fin 2) ℂ := !![1, 1; 1, I; 1, -1 - I; 1, 0]
private def K : Matrix (Fin 4) (Fin 4) ℂ := frame * frameᴴ

/-- Site occupations and the integer-scaled projector Hamiltonian for one particle. -/
def fourSites : Scope ℂ (Fin 4) (Fin 4) where
  H0 := -K
  B i := diagonal (Pi.single i 1)
  isHermitian_H0 := (posSemidef_self_mul_conjTranspose frame).isHermitian.neg
  isHermitian_B i := isHermitian_diagonal_of_self_adjoint _ (by ext j; simp [Pi.single_apply])

private lemma ham_four : fourSites.ham 0 = -K := by simp [Scope.ham, fourSites]

private lemma gram : frameᴴ * frame = (4 : ℂ) • 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [frame, mul_apply, conjTranspose_apply, Fin.sum_univ_four, Matrix.one_apply,
      Complex.mul_re, Complex.mul_im]

private lemma square_K : K * K = (4 : ℂ) • K := by
  change frame * frameᴴ * (frame * frameᴴ) = _
  rw [← Matrix.mul_assoc, Matrix.mul_assoc frame frameᴴ frame, gram, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul]
  rfl

private lemma lower_four : (fourSites.ham 0 - ((-4 : ℝ) : ℂ) • 1).PosSemidef := by
  let L : Matrix (Fin 4) (Fin 4) ℂ := (4 : ℂ) • 1 - K
  have herm : Lᴴ = L := by
    dsimp only [L]; rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
      show Kᴴ = K from (posSemidef_self_mul_conjTranspose frame).isHermitian.eq]; norm_num
  have sqL : Lᴴ * L = (4 : ℂ) • L := by
    rw [herm]
    simp only [L, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, square_K, smul_sub]
    abel
  have hp : (0 : ℂ) ≤ (1 / 4) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat (n := 4), ← Complex.ofReal_div]
    exact Complex.zero_le_real.mpr (by norm_num)
  have h := (posSemidef_conjTranspose_mul_self L).smul hp
  rw [sqL, smul_smul, show (1 / 4 : ℂ) * 4 = 1 by norm_num, one_smul] at h
  convert h using 1
  simp [ham_four, L, sub_eq_add_neg, add_comm]

private abbrev center : Fin 4 → ℝ := ![1 / 4, 1 / 4, 3 / 8, 1 / 8]

private def weights (ρ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(3 * ρ 0 - ρ 1 - 2 * ρ 3) / 8, (-ρ 0 + 3 * ρ 1 - 2 * ρ 3) / 8,
    (ρ 2 - ρ 3) / 8, (-2 * ρ 0 - 2 * ρ 1 - ρ 2 + 13 * ρ 3) / 8]

private lemma site_dens (Γ : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :
    fourSites.dens Γ i = (Γ i i).re := by
  simp [fourSites, Scope.dens, trv, trace, diag, mul_diagonal, Pi.single_apply]

private lemma site_pure (ψ : Fin 4 → ℂ) (i : Fin 4) :
    fourSites.densPure ψ i = (ψ i).re ^ 2 + (ψ i).im ^ 2 := by
  rw [← fourSites.dens_pure, site_dens]
  simp [vecMulVec_apply, Complex.mul_re, sq]

private abbrev absSq : Matrix (Fin 4) (Fin 4) ℝ :=
  !![4, 2, 1, 1; 2, 4, 1, 1; 1, 1, 9, 1; 1, 1, 1, 1]

private lemma entry_norm (i j : Fin 4) : (K i j).re ^ 2 + (K i j).im ^ 2 = absSq i j := by
  unfold K
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [frame, absSq,
    conjTranspose_apply, Complex.mul_re, Complex.mul_im]

private lemma four_mix (ρ : Fin 4 → ℝ) (hs : ∑ i, ρ i = 1) (hp : ∀ i, 0 < weights ρ i) :
    ∃ Γ, fourSites.IsEnsGS 0 Γ ∧ fourSites.dens Γ = ρ ∧ fourSites.E 0 = -4 := by
  let D := diagonal (fun i => (weights ρ i : ℂ))
  let Γ := K * D * Kᴴ
  have hD : D.PosSemidef := PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (hp i).le
  have hΓ := hD.mul_mul_conjTranspose_same K
  have hdiag (i : Fin 4) : (Γ i i).re = ρ i := by
    change (((K * D) * Kᴴ) i i).re = _
    rw [Matrix.mul_apply, Complex.re_sum]
    simp only [D, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, star_def, Complex.conj_re, Complex.conj_im]
    calc
      _ = ∑ j, absSq i j * weights ρ j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← entry_norm]
        ring
      _ = _ := by fin_cases i <;> simp [Fin.sum_univ_four, absSq, weights] <;> ring
  have ht : Γ.trace = 1 := by
    apply Complex.ext
    · simpa only [trace, diag_apply, Complex.re_sum, hdiag, Complex.one_re] using hs
    · have h := hΓ.isHermitian.apply
      simp only [trace, diag_apply, Complex.im_sum, Complex.one_im]
      apply Finset.sum_eq_zero
      intro i _
      have hi := congrArg Complex.im (h i i)
      change -(Γ i i).im = (Γ i i).im at hi
      linarith
  have he : fourSites.ham 0 * Γ = ((-4 : ℝ) : ℂ) • Γ := by
    dsimp only [Γ]
    rw [ham_four, Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, square_K,
      Matrix.smul_mul, Matrix.smul_mul]
    simp only [Complex.ofReal_neg, Complex.ofReal_ofNat, neg_smul]
  obtain ⟨hE, hgs⟩ := fourSites.isEnsGS_of_matrix_certificate lower_four ⟨hΓ, ht⟩ he
  exact ⟨Γ, hgs, funext fun i => (site_dens _ i).trans (hdiag i), hE⟩

private lemma four_center_excluded : ¬ fourSites.IsPureVRep center := by
  obtain ⟨Γ, hg, hd, hE⟩ := four_mix center (by norm_num [center, Fin.sum_univ_four])
    (fun i => by fin_cases i <;> norm_num [weights, center])
  rintro ⟨w, ψ, hψ, he⟩
  have hv := (fourSites.isGS_of_same_ensemble_density hg hψ (he.trans hd.symm)).mulVec_eq
  rw [ham_four, hE, neg_mulVec] at hv
  change -(K *ᵥ ψ) = (((-4 : ℝ) : ℂ)) • ψ at hv
  have hv' : K *ᵥ ψ = (4:ℂ) • ψ := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_ofNat, neg_smul, neg_inj] using hv
  let c := (1 / 4 : ℂ) • (frameᴴ *ᵥ ψ)
  have hc : frame *ᵥ c = ψ := by
    rw [show frame *ᵥ c = (1 / 4 : ℂ) • (K *ᵥ ψ) by simp only [c, K, mulVec_smul, mulVec_mulVec],
      hv', smul_smul]
    norm_num
  have obs (i : Fin 4) := (site_pure ψ i).symm.trans (congrFun he i)
  rw [← hc] at obs
  have h0 := obs 0
  have h1 := obs 1
  have h2 := obs 2
  have h3 := obs 3
  simp [frame, mulVec, dotProduct, Fin.sum_univ_two, center, Complex.mul_re, Complex.mul_im]
    at h0 h1 h2 h3
  let a := (c 0).re
  let b := (c 0).im
  let x := (c 1).re
  let y := (c 1).im
  have ha : a ^ 2 + b ^ 2 = 1 / 8 := by simpa [a, b] using h3
  have hx : x ^ 2 + y ^ 2 = 1 / 8 := by dsimp [x, y]; linarith only [h0, h1, h2, h3]
  have hd₁ : a * x + b * y = 0 := by dsimp [a, b, x, y] at *; linarith only [h0, ha, hx]
  have hd₂ : a * y - b * x = 0 := by dsimp [a, b, x, y] at *; linarith only [h1, ha, hx]
  have identity : (a * x + b * y) ^ 2 + (a * y - b * x) ^ 2 =
      (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by ring
  rw [hd₁, hd₂, ha, hx] at identity
  norm_num at identity

/-- The excluded open set is full-dimensional relative to the unit-sum hyperplane. -/
theorem fourSites_open :
    ∃ ε > 0, ∀ ρ : Fin 4 → ℝ, ∑ i, ρ i = 1 → ‖ρ - ![1 / 4, 1 / 4, 3 / 8, 1 / 8]‖ < ε →
      fourSites.IsEnsVRep ρ ∧ ¬ fourSites.IsPureVRep ρ := by
  obtain ⟨δ, hδ, hex⟩ := fourSites.exists_ball_not_isPureVRep (v := 0) four_center_excluded
  have ho : IsOpen (⋂ i : Fin 4, {ρ | 0 < weights ρ i}) := by
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt continuous_const
    fin_cases i <;> simp [weights] <;> fun_prop
  obtain ⟨η, hη, hb⟩ := Metric.isOpen_iff.mp ho center (Set.mem_iInter.mpr fun i => by
    fin_cases i <;> norm_num [weights, center])
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  intro ρ hs hr
  have hm := hb (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact (lt_min_iff.mp hr).2))
  obtain ⟨Γ, hg, hd, -⟩ := four_mix ρ hs (Set.mem_iInter.mp hm)
  exact ⟨⟨0, Γ, hg, hd⟩, hex ρ ⟨Γ, hg, hd⟩ (lt_min_iff.mp hr).1⟩

/-- The measured density fixes the field even though no real ensemble can realize it. -/
theorem fourSites_field_phase {v : Fin 4 → ℝ} {Γ : Matrix (Fin 4) (Fin 4) ℂ}
    (hg : fourSites.IsEnsGS v Γ) (hd : fourSites.dens Γ = ![1/4,1/4,3/8,1/8]) :
    (∃ k, ∀ i, v i = k) ∧ ∃ i j, (Γ i j).im ≠ 0 := by
  obtain ⟨Δ,hΔ,hρ,hE⟩ := four_mix center (by norm_num [center, Fin.sum_univ_four])
    (fun i => by fin_cases i <;> norm_num [weights, center])
  have hg0 := (fourSites.weak_hk_ens hg hΔ (hd.trans hρ.symm)).1
  have he := IsEnsGS.ham_mul fourSites hg0
  change fourSites.ham 0 * Γ = (fourSites.E 0 : ℂ) • Γ at he
  have diagΓ (i : Fin 4) : (Γ i i).re = center i :=
    (site_dens Γ i).symm.trans (congrFun hd i)
  constructor
  · have hh := IsEnsGS.ham_mul fourSites hg
    change fourSites.ham v * Γ = (fourSites.E v : ℂ) • Γ at hh
    have hu : fourSites.ham v = fourSites.ham 0 + diagonal (fun i => (v i : ℂ)) := by
      rw [Scope.ham, Scope.ham, show fourSites.pot 0 = 0 by simp [Scope.pot], add_zero]
      congr 1
      ext i j
      simp [Scope.pot, fourSites, Matrix.sum_apply, diagonal_apply, Pi.single_apply]
    rw [hu, Matrix.add_mul, he] at hh
    refine ⟨fourSites.E v - fourSites.E 0, fun i => ?_⟩
    have hi := congrArg Complex.re (congrFun (congrFun hh i) i)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, diagΓ] at hi
    have hp : center i ≠ 0 := by fin_cases i <;> norm_num [center]
    apply mul_right_cancel₀ hp
    linarith
  · by_contra! hr
    rw [ham_four, hE, Matrix.neg_mul] at he
    have hk : K * Γ = (4:ℂ) • Γ := by
      simpa only [Complex.ofReal_neg, Complex.ofReal_ofNat, neg_smul, neg_inj] using he
    let C := (1/4 : ℂ) • (frameᴴ * Γ)
    have hc : frame * C = Γ := by
      dsimp only [C]
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← show K = frame * frameᴴ from rfl, hk, smul_smul]
      norm_num
    have hcst (j : Fin 4) : (Γ 0 j).re = (Γ 3 j).re := by
      have h := hr 1 j
      have h' := hr 3 j
      rw [← hc] at h h' ⊢
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, frame, Complex.mul_re, Complex.mul_im] at h h' ⊢
      linarith
    have hsym := congrArg Complex.re (hg.1.1.isHermitian.apply 0 3)
    change (star (Γ 3 0)).re = (Γ 0 3).re at hsym
    simp at hsym
    have ha := diagΓ 0
    have hb := diagΓ 3
    norm_num [center] at ha hb
    linarith [hcst 0, hcst 3]

end
end DFT.Lattice.Degeneracy
