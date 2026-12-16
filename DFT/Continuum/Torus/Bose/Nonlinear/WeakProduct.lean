/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.Graph
import ForMathlib.Analysis.Fourier.TorusConvolution
import ForMathlib.Analysis.Fourier.TorusSobolevRealExp

/-!
# A weak multiplication bound in the box

## Main results

* `product_bound` estimates the H⁻¹ norm of VΦ for L² potentials
  and H¹ amplitudes in dimensions up to three.
* `product_summable` justifies each coefficient of the convolution.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

open scoped ComplexConjugate

variable {V Φ : Fn D}

lemma minus_one (f : Fn D) :
    MemHsB (-1) f ↔ Summable (fun p ↦ (w p)⁻¹ * ‖f p‖ ^ 2) := by
  simp only [MemHsB, w, Real.rpow_neg_one]

lemma minus_norm (f : Fn D) :
    normHsBSq (-1) f = ∑' p, (w p)⁻¹ * ‖f p‖ ^ 2 := by
  simp only [normHsBSq, w, Real.rpow_neg_one]

private def shifted (V : Fn D) (p : Mom D) : Fn D := fun q ↦ V (p-q)

private lemma shifted_mem (hv : MemL2 V) (p : Mom D) : MemHsB (-1) (shifted V p) := by
  rw [minus_one]
  refine (du_summable_sub hv p).of_nonneg_of_le (fun q ↦ ?_) fun q ↦ ?_
  · have := w_pos q
    positivity
  · exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (one_le_bracket q))

private lemma weighted_sum (hD : D ≤ 3) (hv : MemL2 V) :
    let b := fun p ↦ (w p)⁻¹ * normHsBSq (-1) (shifted V p)
    Summable b ∧ ∑' p, b p ≤ normL2Sq V * embed D := by
  intro b
  let v := fun p ↦ ‖V p‖ ^ 2
  let f := fun p : Mom D ↦ (w p ^ 2)⁻¹
  let M := fun p ↦ (f p * normL2Sq V + ∑' q, v (p-q) * f q) / 2
  obtain ⟨h0,h1,h2⟩ := du_conv_sum (fun p ↦ sq_nonneg ‖V p‖)
    (fun p ↦ by have := w_pos p; positivity) hv (embed_sum hD)
  have he (p : Mom D) : b p ≤ M p := by
    have hu := (du_summable_sub hv p).mul_left (f p)
    have hw := ((minus_one _).mp (shifted_mem hv p)).mul_left (w p)⁻¹
    have hx : M p = ∑' q, (f p * v (p-q) + v (p-q) * f q) / 2 := by
      unfold M
      rw [tsum_div_const, hu.tsum_add (h0 p), tsum_mul_left, du_tsum_sub (fun k ↦ ‖V k‖ ^ 2) p]
      rfl
    rw [hx]
    unfold b
    rw [minus_norm, ← tsum_mul_left]
    refine hw.tsum_le_tsum (fun q ↦ ?_) ((hu.add (h0 p)).div_const 2)
    change (w p)⁻¹ * ((w q)⁻¹ * v (p-q)) ≤ _
    unfold f
    rw [← inv_pow, ← inv_pow]
    have hn : 0 ≤ v (p-q) := sq_nonneg _
    nlinarith [mul_nonneg hn (sq_nonneg ((w p)⁻¹ - (w q)⁻¹))]
  have hm := (((embed_sum hD).mul_right (normL2Sq V)).add h1).div_const 2
  have hp (p : Mom D) : 0 ≤ b p :=
    mul_nonneg (inv_nonneg.mpr (w_pos p).le) (normHsBSq_nonneg _)
  have hb := hm.of_nonneg_of_le hp he
  refine ⟨hb,(hb.tsum_le_tsum he hm).trans_eq ?_⟩
  rw [tsum_div_const, ((embed_sum hD).mul_right (normL2Sq V)).tsum_add h1, tsum_mul_right, h2]
  unfold normL2Sq embed
  ring

private lemma pairing (hv : MemL2 V) (hΦ : MemHsB 1 Φ) (p : Mom D) :
    (Summable fun q ↦ ‖Φ q * V (p-q)‖) ∧
    ‖keConv Φ V p‖ ^ 2 ≤ normHsBSq 1 Φ * normHsBSq (-1) (shifted V p) := by
  have hc : MemHsB 1 (fun q ↦ conj (Φ q)) := by simpa [MemHsB] using hΦ
  simpa only [starRingEnd_self_apply, shifted, keConv, normHsBSq, Complex.norm_conj] using
    memHsB_pairing hc (shifted_mem hv p)

lemma product_summable (hv : MemL2 V) (hΦ : MemHsB 1 Φ) (p : Mom D) :
    Summable fun q ↦ Φ q * V (p-q) :=
  (pairing hv hΦ p).1.of_norm

theorem product_bound (hD : D ≤ 3) (hv : MemL2 V) (hΦ : MemHsB 1 Φ) :
    MemHsB (-1) (keConv Φ V) ∧
    normHsBSq (-1) (keConv Φ V) ≤ normL2Sq V * embed D * normHsBSq 1 Φ := by
  obtain ⟨hm,hk⟩ := weighted_sum hD hv
  have he (p : Mom D) : (w p)⁻¹ * ‖keConv Φ V p‖ ^ 2 ≤
      ((w p)⁻¹ * normHsBSq (-1) (shifted V p)) * normHsBSq 1 Φ := by
    rw [mul_assoc, mul_comm (normHsBSq _ _)]
    exact mul_le_mul_of_nonneg_left (pairing hv hΦ p).2 (inv_nonneg.mpr (w_pos p).le)
  have h := hm.mul_right (normHsBSq 1 Φ)
  have hs := h.of_nonneg_of_le (fun p ↦ mul_nonneg (inv_nonneg.mpr (w_pos p).le) (sq_nonneg _)) he
  rw [minus_one, minus_norm]
  refine ⟨hs,(hs.tsum_le_tsum he h).trans ?_⟩
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hk (normHsBSq_nonneg _)

end DFT.Continuum.Torus.Bose.Box
