/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.Occupation
import ForMathlib.Analysis.Fourier.TorusSobolevRealExp

/-!
# Uniform H² bound on the nonlinear density

## Main results

* `density_bound` controls the entire density of the perturbed finite system
  in the target Sobolev norm, independently of the shape and size of the cutoff.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

variable {S : Finset (Mom D)} {V : Fn D}

private lemma embed_inj {ι : Type} [Fintype ι] (hD : D ≤ 3) (f : ι → Mom D)
    (hf : Function.Injective f) : ∑ i, (w (f i) ^ 2)⁻¹ ≤ embed D := by
  have h := embed_sum hD
  have hu := (h.comp_injective hf).tsum_le_tsum_of_inj f hf
    (fun p _ ↦ by positivity) (fun _ ↦ le_rfl) h
  rw [tsum_fintype] at hu
  exact hu

private lemma transfer (p r : Mom D) :
    w (p - r) / (w p * w r) ≤ 2 / w p + 2 / w r := by
  have := w_pos p
  have := w_pos r
  field_simp
  unfold w
  linarith [kSq_sub_le p r]

private lemma square_sum {ι : Type} [Fintype ι] (hD : D ≤ 3) (q : Mom D)
    (P R : ι → Mom D) (hp : Function.Injective P) (hr : Function.Injective R)
    (he : ∀ i, P i - R i = q) (z : ι → ℂ) :
    w q ^ 2 * ‖∑ i, z i‖ ^ 2 ≤ 16 * embed D *
      ∑ i, (w (P i) * w (R i) * ‖z i‖) ^ 2 := by
  let a := fun i ↦ w q / (w (P i) * w (R i))
  let b := fun i ↦ w (P i) * w (R i) * ‖z i‖
  have ha : ∑ i, a i ^ 2 ≤ 16 * embed D := by
    have aux (i : ι) : a i ^ 2 ≤ 8 * (w (P i) ^ 2)⁻¹ + 8 * (w (R i) ^ 2)⁻¹ := by
      have := w_pos (P i)
      have := w_pos (R i)
      have := w_pos q
      have h := transfer (P i) (R i)
      rw [he i] at h
      refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
      rw [← inv_pow, ← inv_pow, div_eq_mul_inv, div_eq_mul_inv]
      nlinarith [sq_nonneg ((w (P i))⁻¹ - (w (R i))⁻¹)]
    refine (Finset.sum_le_sum (fun i _ ↦ aux i)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith [embed_inj hD P hp, embed_inj hD R hr]
  have hmul (i : ι) : a i * b i = w q * ‖z i‖ := by
    unfold a b
    rw [← mul_assoc, div_mul_cancel₀ _ (mul_pos (w_pos _) (w_pos _)).ne']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simp_rw [hmul] at hcs
  rw [← Finset.mul_sum, mul_pow] at hcs
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
    (sq_nonneg _)).trans (hcs.trans (mul_le_mul_of_nonneg_right ha (by positivity)))

/-- Density at unit coupling, including the uniform background. -/
def density (β c g : ℝ) (S : Finset (Mom D)) (V : Fn D) : Fn D :=
  fun q ↦ cutoffDensity β c g V q S 1

private def weightedMass (β : ℝ) (h : (operator c g S V).IsHermitian) (p : S) :=
  w p.val ^ 2 * mass β h p

private def pairTerm (f : S → ℝ) (q : Mom D) (a : S × S) :=
  if a.1.val - a.2.val = q then f a.1 * f a.2 else 0

private lemma density_mode (hD : D ≤ 3) (hb : 0 < β) (h : (operator c g S V).IsHermitian)
    (hp : ∀ j, 0 < h.eigenvalues j) (q : Mom D) :
    w q ^ 2 * ‖density β c g S V q‖ ^ 2 ≤
      16 * embed D * ∑ a : S × S, pairTerm (weightedMass β h) q a := by
  let P := fun i : pairs q S ↦ (⟨i.val, (Finset.mem_filter.mp i.property).1⟩ : S)
  let R := fun i : pairs q S ↦ (⟨i.val-q, (Finset.mem_filter.mp i.property).2⟩ : S)
  have he (i) : (P i).val - (R i).val = q := sub_sub_cancel _ _
  have hx : Function.Injective (fun i ↦ (P i).val) := fun _ _ h ↦ Subtype.ext h
  have hy : Function.Injective (fun i ↦ (R i).val) :=
    fun _ _ h ↦ Subtype.ext (sub_left_inj.mp h)
  refine (square_sum hD q _ _ hx hy he (fun i ↦ population β c g S V (P i) (R i))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_pos (by norm_num) (embed_pos hD)).le
  have hn (p : S) : 0 ≤ weightedMass β h p := mul_nonneg (sq_nonneg _) (mass_nonneg hb h hp p)
  refine Finset.sum_le_sum_of_injOn (fun i ↦ (P i, R i))
    (fun i _ j _ e ↦ hx (congrArg (fun a : S × S ↦ a.1.val) e)) (Finset.subset_univ _)
    (fun i _ ↦ ?_) (fun a _ _ ↦ ite_nonneg (mul_nonneg (hn _) (hn _)) le_rfl)
  simp only [pairTerm, he i, ↓reduceIte, weightedMass, mul_pow]
  rw [mul_mul_mul_comm (w _ ^ 2) (mass _ _ _)]
  exact mul_le_mul_of_nonneg_left (occupation_bound hb h hp _ _) (by positivity)


private lemma pairSum (f : S → ℝ) (hf : ∀ i, 0 ≤ f i) (Q : Finset (Mom D)) :
    ∑ q ∈ Q, ∑ a : S × S, pairTerm f q a ≤ (∑ p, f p) ^ 2 := by
  rw [Finset.sum_comm, sq, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_le_sum fun a _ ↦ ?_
  simp only [pairTerm, Finset.sum_ite_eq]
  split
  · exact le_rfl
  · exact mul_nonneg (hf _) (hf _)

/-- Uniform bound on the squared H² norm of the thermal depletion. -/
def densityConstant (D : ℕ) (β c g : ℝ) :=
  16 * embed D * (traceFactor β c g * embed D) ^ 2

theorem density_bound (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hs : Small c g V) (hr : IsReal V) (S : Finset (Mom D)) :
    MemHsB 2 (density β c g S V) ∧
      normHsBSq 2 (density β c g S V) ≤ densityConstant D β c g := by
  let h := operator_hermitian c g S hr
  have hp (j) : 0 < h.eigenvalues j :=
    (half_pos hg).trans_le (uniform_gap hD hc hg hs h j)
  have hn (p : S) : 0 ≤ weightedMass β h p := mul_nonneg (sq_nonneg _) (mass_nonneg hb h hp p)
  let f := fun q ↦ w q ^ 2 * ‖density β c g S V q‖ ^ 2
  have hsum (Q : Finset (Mom D)) : ∑ q ∈ Q, f q ≤ densityConstant D β c g := by
    refine (Finset.sum_le_sum (fun q _ ↦ density_mode hD hb h hp q)).trans ?_
    rw [← Finset.mul_sum]
    have hg' : ∑ p, weightedMass β h p ≤ traceFactor β c g * embed D :=
      mass_bound hD hb hc hg hs h
    have hu := pow_le_pow_left₀ (Finset.sum_nonneg fun p _ ↦ hn p) hg' 2
    have hx : 0 ≤ 16 * embed D := mul_nonneg (by norm_num) (embed_pos hD).le
    unfold densityConstant
    exact mul_le_mul_of_nonneg_left ((pairSum _ hn Q).trans hu) hx
  have hpos : 0 ≤ f := fun q ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hm : Summable f := summable_of_sum_le hpos hsum
  simp only [MemHsB, normHsBSq, Real.rpow_two]
  exact ⟨hm, hm.tsum_le_of_sum_le hsum⟩

/-- A common ball of real perturbations works at every cutoff. -/
theorem nonlinear_bounds (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧ ∀ V : Fn D, MemL2 V → IsReal V →
      normL2Sq V ≤ ε ^ 2 → ∀ S : Finset (Mom D),
      (∀ h : (operator c g S V).IsHermitian, ∀ i, g / 2 ≤ h.eigenvalues i) ∧
      MemHsB 2 (density β c g S V) ∧ normHsBSq 2 (density β c g S V) ≤ C ^ 2 := by
  have he := embed_pos hD
  have hm : 0 < min c g := lt_min hc hg
  have ht : 0 < densityConstant D β c g := by unfold densityConstant traceFactor; positivity
  refine ⟨min c g / 4 / √(embed D), by positivity,
    √(densityConstant D β c g), by positivity, fun V hv hr hsmall S ↦ ?_⟩
  rw [div_pow, Real.sq_sqrt he.le, le_div_iff₀ he] at hsmall
  rw [Real.sq_sqrt ht.le]
  exact ⟨fun h ↦ uniform_gap hD hc hg ⟨hv, hsmall⟩ h,
    density_bound hD hb hc hg ⟨hv, hsmall⟩ hr S⟩

end DFT.Continuum.Torus.Bose.Box
