/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.MinMaxEigen

/-!
# First-order perturbation of a simple bound ground energy

## Main results

* `exists_ground_form_gap` deduces a gap from simplicity outside the essential spectrum.
* `ground_form_perturbation` controls the error of using the unperturbed ground state as a trial
  vector by the square of a relative form bound.
-/

open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.Essential

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {A : H →ₗ.[ℂ] H} {e : ℝ}

/-- Raising the ground line by one would leave an eigenvector at the old energy
if the orthogonal complement had no positive gap. -/
theorem exists_ground_form_gap [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hA : IsSelfAdjoint A) (u : A.domain) (hu : ‖(u : H)‖ = 1)
    (hl : ∀ v : A.domain, e * ‖(v : H)‖ ^ 2 ≤ (inner ℂ (v : H) (A v)).re)
    (hout : e ∉ essSpectrum hA)
    (hs : ∀ v : A.domain, A v = (e : ℂ) • (v : H) → ∃ c : ℂ, (v : H) = c • (u : H)) :
    ∃ δ > 0, ∀ v : A.domain, inner ℂ (u : H) (v : H) = 0 →
      δ * ‖(v : H)‖ ^ 2 ≤ (inner ℂ (v : H) (A v)).re - e * ‖(v : H)‖ ^ 2 := by
  let B := A.shiftOne (u : H) 1
  have hB := A.isSelfAdjoint_shiftOne (u : H) 1 hA
  have out : e ∉ essSpectrum hB := by rwa [A.essSpectrum_shiftOne _ _ hA]
  have form (v : B.domain) : (inner ℂ (v : H) (B v)).re =
      (inner ℂ (v : H) (A v)).re + ‖inner ℂ (u : H) (v : H)‖ ^ 2 := by
    unfold B
    erw [shiftOne_apply, Complex.ofReal_one, one_smul, inner_add_right, Complex.add_re,
      inner_smul_right, ← inner_conj_symm (v : H) (u : H), Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    rfl
  by_cases h : ∃ δ > 0, ∀ v : B.domain, ‖(v : H)‖ = 1 → e + δ ≤ (inner ℂ (v : H) (B v)).re
  · obtain ⟨δ, hd, h⟩ := h
    refine ⟨δ, hd, fun v hv => ?_⟩
    have hh := mul_norm_sq_le_of_unit h v
    erw [form, hv, norm_zero] at hh
    linarith
  push Not at h
  have low (v : B.domain) : e * ‖(v : H)‖ ^ 2 ≤ (inner ℂ (v : H) (B v)).re := by
    rw [form]
    exact (hl v).trans (le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨v, hn, he⟩ := QM.Schrodinger.HVZ.exists_eigenvector_of_bottom_notMem_essSpectrum
    hB low h out
  have hv := form v
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, hn] at hv
  norm_num at hv
  have h0 : inner ℂ (u : H) (v : H) = 0 := by
    have hh := hl v
    rw [hn] at hh
    apply norm_eq_zero.mp
    nlinarith
  erw [shiftOne_apply, h0, zero_smul, smul_zero, add_zero] at he
  obtain ⟨c, hc⟩ := hs v he
  rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hu] at h0
  simp at h0
  simp [hc, h0] at hn

private lemma scale_form (D : A.domain →ₗ[ℂ] H) (u : A.domain) (a : ℂ) :
    (inner ℂ ((a • u : A.domain) : H) (D (a • u))).re =
      ‖a‖ ^ 2 * (inner ℂ (u : H) (D u)).re := by
  rw [Submodule.coe_smul, _root_.map_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc, mul_comm _ a, Complex.mul_conj, Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]

private lemma interpolate_form (D : A.domain →ₗ[ℂ] H) (y w : A.domain) (s : ℝ) :
    let p (x : A.domain) := (inner ℂ (x : H) (D x)).re
    p (y + (s : ℂ) • w) = (1 - s) * p y + s * p (y + w) + (s ^ 2 - s) * p w := by
  simp only [Submodule.coe_add, Submodule.coe_smul, _root_.map_add, _root_.map_smul, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.add_re,
    Complex.re_ofReal_mul]
  ring

private lemma split_form (hA : A.IsSymmetric) (u : A.domain) (hu : ‖(u : H)‖ = 1)
    (he : A u = (e : ℂ) • (u : H)) (y : A.domain) (hy : inner ℂ (u : H) (y : H) = 0)
    (a : ℂ) :
    let q (x : A.domain) := (inner ℂ (x : H) (A x)).re - e * ‖(x : H)‖ ^ 2
    ‖((y + a • u : A.domain) : H)‖ ^ 2 = ‖(y : H)‖ ^ 2 + ‖a‖ ^ 2 ∧ q (y + a • u) = q y := by
  have hn : ‖((y + a • u : A.domain) : H)‖ ^ 2 = ‖(y : H)‖ ^ 2 + ‖a‖ ^ 2 := by
    rw [Submodule.coe_add, Submodule.coe_smul, sq, sq, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ),
      norm_smul, hu, mul_one]
    rw [inner_smul_right, inner_eq_zero_symm.mp hy, mul_zero]
  refine ⟨hn, ?_⟩
  have h0 : inner ℂ (u : H) (A y) = 0 := by rw [← hA u y, he, inner_smul_left, hy, mul_zero]
  have hw := scale_form (A := A) A.toFun u a
  change (inner ℂ ((a • u : A.domain) : H) (A (a • u))).re =
    ‖a‖ ^ 2 * (inner ℂ (u : H) (A u)).re at hw
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, hu] at hw
  norm_num at hw
  dsimp only
  rw [hn, Submodule.coe_add, map_add, inner_add_left, inner_add_right, inner_add_right,
    LinearPMap.map_smul, Submodule.coe_smul, he, inner_smul_right, inner_smul_right,
    inner_eq_zero_symm.mp hy, inner_smul_left, h0]
  rw [LinearPMap.map_smul, he] at hw
  simp only [mul_zero, add_zero, zero_add, Complex.add_re, hw]
  ring

private lemma perturbation_bound {q t b d δ p r z P : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (ht : 0 ≤ t) (hb : 0 ≤ b) (hbt : t + b = 1) (hg : δ * t ≤ q)
    (hp : p ≤ d) (hr : r ≤ d * (q + t)) :
    let L := 4 * (1 + δ⁻¹)
    let s := L * d
    s ≤ 1 → -(d * (q + (t + s ^ 2 * b))) ≤ z →
    z = (1 - s) * r + s * P + (s ^ 2 - s) * (b * p) →
    p - 2 * L * d ^ 2 ≤ q + P := by
  intro L s hs hz he
  have hs0 : 0 < s := by unfold s L; positivity
  have hq := (mul_nonneg hδ.le ht).trans hg
  have h1 : t ≤ δ⁻¹ * q := (le_inv_mul_iff₀ hδ).mpr hg
  have h2 : 4 * (d * (q + t)) ≤ s * q := by
    unfold s L
    linarith only [mul_le_mul_of_nonneg_left h1 hd.le]
  have h3 : (1 - s) * r ≤ d * (q + t) :=
    (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hs)).trans
      (mul_le_of_le_one_left (by positivity) (by linarith))
  have h4 : s * t * p ≤ d * (q + t) := by
    apply (mul_le_mul_of_nonneg_left hp (mul_nonneg hs0.le ht)).trans
    rw [mul_comm _ d]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left ht hs).trans
      (le_add_of_nonneg_left hq)) hd.le
  have h5 := mul_le_mul_of_nonneg_left hp (mul_nonneg (sq_nonneg s) hb)
  have h6 := mul_le_mul_of_nonneg_left (show b ≤ 1 by linarith) (show 0 ≤ s ^ 2 * d by positivity)
  apply le_of_mul_le_mul_left _ hs0
  rw [mul_sub, show s * (2 * L * d ^ 2) = 2 * s ^ 2 * d by unfold s; ring]
  linarith only [he, hz, h2, h3, h4, h5, h6, congrArg (fun x => s * p * x) hbt,
    mul_nonneg hd.le (add_nonneg hq ht)]

/-- For a perturbation bounded by `d` times the shifted form, the unperturbed
ground vector gives the perturbed energy up to a quadratic error. -/
theorem ground_form_perturbation (hA : A.IsSymmetric) (u : A.domain) (hu : ‖(u : H)‖ = 1)
    (he : A u = (e : ℂ) • (u : H)) {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ y : A.domain, inner ℂ (u : H) (y : H) = 0 →
      δ * ‖(y : H)‖ ^ 2 ≤ (inner ℂ (y : H) (A y)).re - e * ‖(y : H)‖ ^ 2)
    (D : A.domain →ₗ[ℂ] H) {d : ℝ} (hd : 0 < d) (hs : 4 * (1 + δ⁻¹) * d ≤ 1)
    (hp : ∀ x : A.domain, |(inner ℂ (x : H) (D x)).re| ≤
      d * ((inner ℂ (x : H) (A x)).re - e * ‖(x : H)‖ ^ 2 + ‖(x : H)‖ ^ 2))
    (v : A.domain) (hv : ‖(v : H)‖ = 1) :
    (inner ℂ (u : H) (D u)).re - 2 * (4 * (1 + δ⁻¹)) * d ^ 2 ≤
      (inner ℂ (v : H) (A v)).re - e + (inner ℂ (v : H) (D v)).re := by
  let a := inner ℂ (u : H) (v : H)
  let y := v - a • u
  let s := 4 * (1 + δ⁻¹) * d
  have hy : inner ℂ (u : H) (y : H) = 0 := by
    change inner ℂ (u : H) ((v : H) - a • (u : H)) = 0
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
    simp [a]
  have dec : y + a • u = v := sub_add_cancel _ _
  have split := split_form hA u hu he y hy
  dsimp only at split
  obtain ⟨hb, hq⟩ := split a
  rw [dec, hv, one_pow] at hb
  rw [dec, hv, one_pow, mul_one] at hq
  have hpu := (le_abs_self _).trans (hp u)
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, hu] at hpu
  norm_num at hpu
  rw [hq]
  refine perturbation_bound hd hδ (sq_nonneg _) (sq_nonneg _) hb.symm (hg y hy)
    hpu ((le_abs_self _).trans (hp y)) hs (z :=
      (inner ℂ ((y + (s : ℂ) • (a • u) : A.domain) : H) (D (y + (s : ℂ) • (a • u)))).re) ?_ ?_
  · rw [smul_smul]
    have hz := (abs_le.mp (hp (y + ((s : ℂ) * a) • u))).1
    obtain ⟨hn, hq'⟩ := split ((s : ℂ) * a)
    rw [hq', hn, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hz
    exact hz
  · have hi := interpolate_form (A := A) D y (a • u) s
    dsimp only at hi
    rw [dec, scale_form (A := A)] at hi
    exact hi

end LinearPMap
