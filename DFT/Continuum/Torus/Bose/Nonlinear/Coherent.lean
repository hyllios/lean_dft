/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.WeakProduct
import DFT.Continuum.Torus.Bose.Nonlinear.Space

/-!
# The weak coherent equation for an L² perturbation

## Main results

* `weak_source_mem` constructs the H⁻¹ source of any H¹ amplitude.
* `weak_source_injective` proves uniqueness of the amplitude at small perturbations.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

variable {V Φ Ψ : Fn D}

private lemma sum_mem {s : ℝ} (hΦ : MemHsB s Φ) (hΨ : MemHsB s Ψ) :
    MemHsB s (Φ+Ψ) := by
  refine ((hΦ.add hΨ).mul_left 2).of_nonneg_of_le
    (fun p ↦ mul_nonneg (Real.rpow_nonneg (bracket_pos p).le s) (sq_nonneg _)) fun p ↦ ?_
  rw [Pi.add_apply, ← mul_add, mul_left_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (bracket_pos p).le s)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖Φ p‖ - ‖Ψ p‖)]

/-- Weak coherent source in Fourier components, including the spatial potential. -/
def weakSource (c g : ℝ) (V Φ : Fn D) : Fn D := source c g Φ + keConv Φ V

lemma weak_source_mem (hD : D ≤ 3) (hc : 0 < c) (hg : 0 < g) (hv : MemL2 V)
    (hΦ : MemHsB 1 Φ) : MemHsB (-1) (weakSource c g V Φ) :=
  sum_mem (source_mem hc hg hΦ) (product_bound hD hv hΦ).1

private lemma free_lower (hc : 0 < c) (hg : 0 < g) (hΦ : MemHsB 1 Φ) :
    min c g ^ 2 * normHsBSq 1 Φ ≤ normHsBSq (-1) (source c g Φ) := by
  unfold normHsBSq
  rw [← tsum_mul_left]
  refine (hΦ.mul_left _).tsum_le_tsum (fun p ↦ ?_) (source_mem hc hg hΦ)
  have hw := bracket_pos p
  have hm := lt_min hc hg
  have he : min c g * (1 + kSq p) ≤ energy c g p := by
    unfold energy
    rw [mul_add, mul_one]
    exact add_le_add (min_le_right _ _) (mul_le_mul_of_nonneg_right
      (min_le_left _ _) (kSq_nonneg _))
  simp only [source, scale, Real.rpow_neg_one, Real.rpow_one, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [le_inv_mul_iff₀ hw]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2)
    (sq_nonneg ‖Φ p‖))
  exact le_of_eq (by ring)

private lemma zero_only (hD : D ≤ 3) (hc : 0 < c) (hg : 0 < g) (hs : Small c g V)
    (hΦ : MemHsB 1 Φ) (he : weakSource c g V Φ = 0) : Φ = 0 := by
  have hh : source c g Φ = -keConv Φ V := eq_neg_of_add_eq_zero_left he
  have hf := free_lower hc hg hΦ
  rw [hh] at hf
  have ht : normHsBSq (-1) (-keConv Φ V) = normHsBSq (-1) (keConv Φ V) := by
    simp [normHsBSq]
  rw [ht] at hf
  have hk := (hf.trans (product_bound hD hs.1 hΦ).2).trans
    (mul_le_mul_of_nonneg_right hs.2 (normHsBSq_nonneg _))
  have hm := lt_min hc hg
  have hn : normHsBSq 1 Φ ≤ 0 := by
    by_contra! h
    exact (not_lt.mpr hk) (mul_lt_mul_of_pos_right (by nlinarith) h)
  funext p
  have hp := (hΦ.le_tsum p (fun q _ ↦ mul_nonneg
    (Real.rpow_nonneg (bracket_pos q).le _) (sq_nonneg _))).trans hn
  have ha := Real.rpow_pos_of_pos (bracket_pos p) (1 : ℝ)
  change Φ p = 0
  by_contra h
  exact (not_lt.mpr hp) (mul_pos ha (pow_pos (norm_pos_iff.mpr h) _))

theorem weak_source_injective (hD : D ≤ 3) (hc : 0 < c) (hg : 0 < g) (hs : Small c g V)
    (hΦ : MemHsB 1 Φ) (hΨ : MemHsB 1 Ψ) (he : weakSource c g V Φ = weakSource c g V Ψ) :
    Φ = Ψ := by
  have hm : MemHsB 1 (Φ-Ψ) := by
    rw [sub_eq_add_neg]
    exact sum_mem hΦ (by simpa [MemHsB] using hΨ)
  apply sub_eq_zero.mp
  apply zero_only hD hc hg hs hm
  have hconv : keConv (Φ-Ψ) V = keConv Φ V - keConv Ψ V := by
    funext p
    simp only [keConv, Pi.sub_apply, sub_mul]
    exact (product_summable hs.1 hΦ p).tsum_sub (product_summable hs.1 hΨ p)
  unfold weakSource source at he ⊢
  rw [hconv, scale_sub]
  rw [sub_add_sub_comm, he, sub_self]

end DFT.Continuum.Torus.Bose.Box
