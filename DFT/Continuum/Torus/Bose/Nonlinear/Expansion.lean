/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.Limit
import DFT.Continuum.Torus.Bose.BoxInverse

/-!
# Quadratic expansion of the continuum density

## Main results

* `uniform_reference` identifies the constant background in Fourier space.
* `continuum_expansion` controls the H² remainder by the squared L² norm
  of the perturbation, with the full static response as linear term.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

open Matrix
open scoped Matrix.Norms.L2Operator

variable {V : Fn D}

lemma small_zero (D : ℕ) (c g : ℝ) : Small c g (0 : Fn D) := by
  simp [Small, MemL2, normL2Sq, sq_nonneg]

private lemma reference_entry (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) (S : Finset (Mom D)) :
    population β c g S 0 = diagonal fun p : S ↦ (depletion β (energy c g p.val) : ℂ) := by
  rw [population_eq]
  have hz : localMatrix S 0 = 0 := rfl
  apply invert
  rw [operator, hz, add_zero, ← diagonal_smul, Matrix.exp_diagonal,
    ← diagonal_one, diagonal_sub, diagonal_mul_diagonal]
  congr 1
  funext p
  have hp := depletion_den_pos hb (energy_pos hc hg p.val)
  have he : NormedSpace.exp ((β : ℂ) • (fun p : S ↦ (energy c g p.val : ℂ))) p =
      (Real.exp (β * energy c g p.val) : ℂ) := by
    simp [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  rw [he]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    depletion, mul_inv_cancel₀ hp.ne']

private lemma reference_sum (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) (S : Finset (Mom D))
    (q : Mom D) :
    density β c g S 0 q =
      if q = 0 then (↑(∑ p ∈ S, depletion β (energy c g p)) : ℂ) else 0 := by
  let P := fun i : pairs q S ↦ (⟨i.val, (Finset.mem_filter.mp i.property).1⟩ : S)
  let R := fun i : pairs q S ↦ (⟨i.val-q, (Finset.mem_filter.mp i.property).2⟩ : S)
  change (∑ i : pairs q S, population β c g S 0 (P i) (R i)) = _
  rw [reference_entry hb hc hg]
  by_cases h : q = 0
  · rw [ite_eq_left h, Complex.ofReal_sum]
    have he (i) : P i = R i := Subtype.ext (by simp [P, R, h])
    simp_rw [← he, diagonal_apply_eq]
    change (∑ i : pairs q S, (depletion β (energy c g i.val) : ℂ)) = _
    rw [Finset.sum_coe_sort (pairs q S) (fun p ↦ (depletion β (energy c g p) : ℂ))]
    simp [pairs, h]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun i _ ↦ diagonal_apply_ne _ ?_
    intro hpr
    have he : i.val = i.val - q := congrArg (fun p : S ↦ p.val) hpr
    exact h (by simpa using (sub_eq_self.mp he.symm))

theorem uniform_reference (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (q : Mom D) :
    continuum β c g 0 q = if q = 0 then (uniformDensity D β c g : ℂ) else 0 := by
  refine tendsto_nhds_unique (mode_limit hD hb hc hg (small_zero D c g)
    (by intro p; simp) q) ?_
  simp_rw [reference_sum hb hc hg]
  split
  · exact (Complex.continuous_ofReal.tendsto _).comp (occupation_sum hD hb hc hg).hasSum
  · exact tendsto_const_nhds

/-- Depletion after removing the constant and linear terms. -/
def error (β c g : ℝ) (V : Fn D) : Fn D :=
  continuum β c g V - continuum β c g 0 - response β c g V

lemma remainder_limit (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hs : Small c g V) (hr : IsReal V) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (q : Mom D) :
    Tendsto (fun S ↦ remainder β c g S V t q) atTop (𝓝 (error β c g (along V t) q)) := by
  have h1 := mode_limit hD hb hc hg (along_small hs ht hu) (along_real hr t) q
  have h0 := mode_limit hD hb hc hg (small_zero D c g) (by intro p; simp) q
  have hz (S : Finset (Mom D)) : density β c g S 0 q = cutoffDensity β c g V q S 0 := by
    simpa [show along V 0 = 0 by ext; simp [along]] using density_along β c g V q S 0
  simp_rw [density_along] at h1
  simp_rw [hz] at h0
  have he : response β c g (along V t) q = (t : ℂ) * (-(susceptibility β c g q : ℂ) * V q) := by
    simp only [response, scale, Complex.ofReal_neg, along]
    ring
  simp only [error, Pi.sub_apply, he]
  exact (h1.sub h0).sub ((cutoff_limit hD hb hc hg V q).const_mul _)


lemma along_expansion (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hs : Small c g V) (hr : IsReal V) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    MemHsB 2 (error β c g (along V t)) ∧
      normHsBSq 2 (error β c g (along V t)) ≤ t ^ 4 * densityConstant D β c g := by
  exact limit_bound (remainder_bound hD hb hc hg hs hr ht hu)
    (remainder_limit hD hb hc hg hs hr ht hu)

private lemma rescale {r : ℝ} (hr : 0 < r) (hv : MemL2 V) (hre : IsReal V)
    (hs : normL2Sq V ≤ r ^ 2) :
    ∃ (W : Fn D) (t : ℝ), MemL2 W ∧ IsReal W ∧ normL2Sq W ≤ r ^ 2 ∧
      0 ≤ t ∧ t ≤ 1 ∧ V = along W t ∧ t ^ 2 = normL2Sq V / r ^ 2 := by
  let t := √(normL2Sq V) / r
  have ht : 0 ≤ t := by unfold t; positivity
  have he : t ^ 2 = normL2Sq V / r ^ 2 := by
    unfold t
    rw [div_pow, Real.sq_sqrt (nx_normL2Sq_nonneg _)]
  have hu : t ≤ 1 := (div_le_one hr).mpr ((Real.sqrt_le_iff).mpr ⟨hr.le,hs⟩)
  rcases ht.eq_or_lt with hz | hp
  · have hm : normL2Sq V = 0 := by
      rw [← hz, zero_pow (by decide : 2 ≠ 0), eq_comm, div_eq_zero_iff] at he
      exact he.resolve_right (by positivity)
    refine ⟨V, t, hv, hre, hs, ht, hu, ?_, he⟩
    funext p
    have h := hv.le_tsum p (fun i _ ↦ sq_nonneg _)
    change ‖V p‖ ^ 2 ≤ normL2Sq V at h
    have hz' : V p = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (V p)])
    simp [along, hz']
  · let W := along V (↑(t⁻¹ : ℝ))
    have hw (p : Mom D) : ‖W p‖ ^ 2 = t⁻¹ ^ 2 * ‖V p‖ ^ 2 := by
      simp [W, along, mul_pow, Real.norm_eq_abs]
    refine ⟨W, t, ?_, along_real hre _, ?_, ht, hu, ?_, he⟩
    · unfold MemL2
      simp_rw [hw]
      exact hv.mul_left _
    · have hq : normL2Sq W = t⁻¹ ^ 2 * normL2Sq V := by
        simp only [normL2Sq, hw, tsum_mul_left]
      rw [hq, inv_pow, inv_mul_le_iff₀ (by positivity), he, div_mul_cancel₀ _ (by positivity)]
    · funext p
      simp only [W, along, Complex.ofReal_inv, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'), one_mul]

/-- At the uniform field, the continuum density admits the same response
as the limit of finite derivatives, with a quadratic error in H². -/
theorem continuum_expansion (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ K : ℝ, 0 < K ∧ ∀ V : Fn D, MemL2 V → IsReal V →
      normL2Sq V ≤ ε ^ 2 → MemHsB 2 (continuum β c g V) ∧
        MemHsB 2 (error β c g V) ∧ normHsBSq 2 (error β c g V) ≤ (K * normL2Sq V) ^ 2 := by
  have he := embed_pos hD
  have hm : 0 < min c g := lt_min hc hg
  have ht : 0 < densityConstant D β c g := by unfold densityConstant traceFactor; positivity
  let r := min c g / 4 / √(embed D)
  have hr : 0 < r := by unfold r; positivity
  have aux {W : Fn D} (hw : MemL2 W) (hs : normL2Sq W ≤ r ^ 2) : Small c g W := by
    unfold r at hs
    rw [div_pow, Real.sq_sqrt he.le, le_div_iff₀ he] at hs
    exact ⟨hw,hs⟩
  refine ⟨r, hr, √(densityConstant D β c g) / r ^ 2, by positivity, fun V hv hre hs ↦
    ⟨(continuum_bound hD hb hc hg (aux hv hs) hre).1, ?_⟩⟩
  obtain ⟨W,t,hw,hre',hw',hlo,hhi,hv',ht'⟩ := rescale hr hv hre hs
  have h := along_expansion hD hb hc hg (aux hw hw') hre' hlo hhi
  rw [← hv'] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht', mul_pow (√_ / _), div_pow (√_),
    Real.sq_sqrt ht.le]
  ring

end DFT.Continuum.Torus.Bose.Box
