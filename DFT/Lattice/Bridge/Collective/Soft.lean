/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Gibbs
import DFT.Lattice.Bridge.Collective.Limits
import QM.Finite.Ensemble.Response

/-!
# Collective order in the presence of a positive energy cost

Compare the perturbed Gibbs state with the free tower at half the source.
Only the mean cost in that explicit trial state enters the estimate.

## Main results

* `soft_bound` bounds the deficit in the normalized pair expectation.
* `soft_limit` gives saturation when temperature and mean cost are small
  compared with the total energy scale of the source.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix Real Filter Topology QM.Finite
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

variable {L : ℕ} {D : Small L} {β h : ℝ}

/-- Normalized response in the eigenbasis of the collective source. -/
def induced (D : Small L) (β h : ℝ) : ℝ :=
  (gibbs (D + ham L h) β * levels L).trace.re / (2*L)

/-- Mean perturbation energy in the unperturbed state at half the field. -/
def expense (D : Small L) (β h : ℝ) : ℝ :=
  (gibbs (ham L (h/2)) β * D).trace.re

private lemma paid {ρ : Small L} (hr : ρ.PosSemidef) (hd : D.PosSemidef) :
    0 ≤ (ρ * D).trace.re := by
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hd.nonneg
  rw [hA,star_eq_conjTranspose,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hr.mul_mul_conjTranspose_same A).trace_nonneg).1

private lemma ceiling (hL : 0 < L) (hd : D.PosSemidef) (β h : ℝ) :
    induced D β h ≤ 1/2 := by
  have hk := hd.isHermitian.add (ham_herm L h)
  have ht := congrArg Complex.re (trace_gibbs hk β)
  simp only [trace,diag_apply,Complex.re_sum,Complex.one_re] at ht
  unfold induced
  rw [div_le_iff₀ (by positivity : 0 < 2*(L:ℝ)), levels,trace,Complex.re_sum]
  calc
    _ ≤ ∑ i : Level L, (gibbs (D + ham L h) β i i).re * L := by
      apply Finset.sum_le_sum
      intro i _
      simp only [diag_apply,Matrix.mul_diagonal,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,sub_zero]
      have hi := (gibbs_posDef hk β).posSemidef.diag_nonneg (i := i)
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
        (Complex.nonneg_iff.mp hi).1
    _ = _ := by rw [← Finset.sum_mul,ht]; ring

private lemma compare_half (hL : 0 < L) (hd : D.PosSemidef) (hb : 0 < β) (h : ℝ) :
    L*h*(order L β (h/2) - induced D β h) ≤ expense D β h := by
  have hk := hd.isHermitian.add (ham_herm L h)
  have hp := gibbs_response_le hk (ham_herm L (h/2)) hb
  have hs : D + ham L h - ham L (h/2) = D - ((h/2 : ℝ) : ℂ) • levels L := by
    unfold ham
    rw [show -(h : ℂ) = -↑(h/2 : ℝ) + -↑(h/2 : ℝ) by push_cast; ring,add_smul,neg_smul]
    abel
  rw [hs] at hp
  simp only [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,
    Complex.sub_re,Complex.re_ofReal_mul] at hp
  have hr := readout hL β (h/2)
  rw [source_trace] at hr
  rw [← hr,induced,expense]
  have hc := paid (gibbs_posDef hk β).posSemidef hd
  field_simp
  linarith

theorem soft_bound (hL : 0 < L) (hd : D.PosSemidef) (hb : 0 < β) (hh : 0 < h) :
    0 ≤ 1/2 - induced D β h ∧
    1/2 - induced D β h ≤ (1/β + expense D β h) / (L*h) := by
  refine ⟨sub_nonneg.mpr (ceiling hL hd β h), ?_⟩
  have he : β*h ≤ exp (2*β*(h/2)) - 1 := by linarith [add_one_le_exp (2*β*(h/2))]
  have hh' := (bound hL hb (half_pos hh)).2.trans
    (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg L)))
  have ht : L*h*(1/2 - order L β (h/2)) ≤ 1/β := by
    rw [le_div_iff₀ hb]
    rw [le_div_iff₀ (by positivity)] at hh'
    linarith
  rw [le_div_iff₀ (by positivity)]
  linarith [compare_half hL hd hb h]

theorem soft_limit {D : ∀ L, Small L} {β h : ℕ → ℝ}
    (hd : ∀ L, (D L).PosSemidef) (hb : ∀ L, 0 < β L) (hh : ∀ L, 0 < h L)
    (hc : Tendsto (fun L => (1/β L + expense (D L) (β L) (h L)) / (L*h L))
      atTop (𝓝 0)) :
    Tendsto (fun L => induced (D L) (β L) (h L)) atTop (𝓝 (1/2)) := by
  have he : Tendsto (fun L => 1/2 - induced (D L) (β L) (h L)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
      ((eventually_gt_atTop 0).mono fun L hl => (soft_bound hl (hd L) (hb L) (hh L)).1)
      ((eventually_gt_atTop 0).mono fun L hl => (soft_bound hl (hd L) (hb L) (hh L)).2)
  simpa only [sub_sub_cancel,sub_zero] using he.const_sub (1/2 : ℝ)

end

end DFT.Lattice.Bridge.Collective
