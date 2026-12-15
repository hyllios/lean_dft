/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Recovery.Localized

/-! # Antisymmetry across the empty strip -/

open MeasureTheory QM.ManyBody.CoordinateScaling
open Set Filter Finset
open scoped Topology

namespace DFT.Continuum.General.Scaling.Recovery
noncomputable section

variable {d : ℕ} {ρ φ : Site d → ℝ}

namespace Localized
variable (L : Localized φ)

private def clamp (t : ℝ) := min 1 (max (-1) t)

private lemma odd_clamp (t : ℝ) : clamp (-t) = -clamp t := by
  simp only [clamp, min_def, max_def]
  split_ifs <;> linarith

/-- A real wavefunction, embedded into the complex Hilbert space. -/
def psi (z : Config d 2) : ℂ :=
  ↑(L.amp (z 0) (z 1) * clamp ((L.a.f (z 0) - L.a.f (z 1)) * (2 * L.r)⁻¹))

lemma psi_sq (z : Config d 2) : ‖L.psi z‖ ^ 2 = L.amp (z 0) (z 1) ^ 2 := by
  rw [psi, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  by_cases hs : |L.a.f (z 0) - L.a.f (z 1)| ≤ 2 * L.r
  · simp [L.amp_zero hs]
  have hp := mul_pos two_pos L.pos
  have he : 1 < |(L.a.f (z 0) - L.a.f (z 1)) * (2 * L.r)⁻¹| := by
    rw [abs_mul, abs_inv, abs_of_pos hp, ← div_eq_mul_inv, one_lt_div hp]
    exact lt_of_not_ge hs
  rcases lt_abs.mp he with h | h
  · rw [clamp, min_eq_left (le_max_of_le_right h.le)]
    ring
  rw [clamp, max_eq_left (by linarith), min_eq_right (by norm_num)]
  ring

lemma lip_psi (hl : LocallyLipschitz φ) : LocallyLipschitz L.psi := by
  have hf (k : Fin 2) : LocallyLipschitz fun z : Config d 2 ↦ L.a.f (z k) :=
    L.a.f.lipschitzWith.locallyLipschitz.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Site d)
        k).lipschitzWith.locallyLipschitz
  have h : LocallyLipschitz clamp :=
    (LipschitzWith.const 1).locallyLipschitz.min
      ((LipschitzWith.const (-1)).locallyLipschitz.max LipschitzWith.id.locallyLipschitz)
  exact Complex.ofRealCLM.lipschitzWith.locallyLipschitz.comp
    (lipMul (L.lip_amp hl) (h.comp (lipMul ((hf 0).sub (hf 1))
      (LipschitzWith.const (2 * L.r)⁻¹).locallyLipschitz)))

lemma compact_psi (hk : HasCompactSupport φ) : HasCompactSupport L.psi := by
  refine HasCompactSupport.intro (isCompact_univ_pi (fun _ : Fin 2 ↦ hk.isCompact)) ?_
  intro z hz
  have hout : φ (z 0) = 0 ∨ φ (z 1) = 0 := by
    by_contra! h
    apply hz
    rw [Set.mem_univ_pi]
    intro i
    fin_cases i
    · exact subset_tsupport _ h.1
    exact subset_tsupport _ h.2
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rcases hout with h | h <;> simp [psi_sq, amp_sq, block, Tiles.b, h]

lemma psi_swap {z w : Config d 2} (h : w 0 = z 1) (g : w 1 = z 0) :
    L.psi w = -L.psi z := by
  rw [psi, psi, h, g, amp_symm, ← neg_sub (L.a.f (z 0)), neg_mul, odd_clamp]
  simp

lemma anti (σ : Equiv.Perm (Fin 2)) (z : Config d 2) :
    L.psi (reindex σ z) = (Equiv.Perm.sign σ : ℤ) • L.psi z := by
  have he : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1 := by decide
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 ↦ Site d) σ z
  rcases he σ with rfl | rfl
  · have hh : reindex (1 : Equiv.Perm (Fin 2)) z = z := funext fun i ↦ h i
    simp [hh]
  simp only [Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), Units.val_neg,
    Units.val_one, neg_smul, one_smul]
  exact L.psi_swap (by simpa [reindex] using h 1) (by simpa [reindex] using h 0)


lemma interaction (hl : LocallyLipschitz φ) (hk : HasCompactSupport φ) :
    Integrable (fun z ↦ repulsion z * ‖L.psi z‖ ^ 2) ∧
    (∫ z, repulsion z * ‖L.psi z‖ ^ 2) ≤ bill L.C L.B := by
  let G (i j : L.t.I) (z : Config d 2) := L.C i j * L.term i j z
  have hi (i j) : Integrable (G i j) :=
    (L.term_integral hl.continuous hk i j).1.const_mul _
  have hn : ∀ᵐ z ∂volume, 0 ≤ repulsion z * ‖L.psi z‖ ^ 2 :=
    ae_of_all _ fun z ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sq_nonneg _)
  have he : ∀ᵐ z ∂volume, repulsion z * ‖L.psi z‖ ^ 2 ≤ ∑ i, ∑ j, G i j z := by
    filter_upwards with z
    rw [psi_sq, amp_sq, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    by_cases h : L.block i j (z 0) (z 1) = 0
    · simp [G, term, h]
    exact mul_le_mul_of_nonneg_right (L.block_safe h).2 (sq_nonneg _)
  have hg := integrable_finsetSum univ fun i _ ↦ integrable_finsetSum univ fun j _ ↦ hi i j
  have hr : Measurable (repulsion (d := d)) := by
    change Measurable fun z : Config d 2 ↦ (radius (z 0 - z 1))⁻¹
    have h : Continuous (fun z : Config d 2 ↦ z 0 - z 1) := by fun_prop
    exact (lipRadius.continuous.comp h).measurable.inv
  have hf := hg.mono_nonneg
    (hr.mul ((L.lip_psi hl).continuous.norm.pow 2).measurable).aestronglyMeasurable hn he
  refine ⟨hf, (integral_mono_ae hf hg he).trans_eq ?_⟩
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j)]
  unfold bill
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ hi i j)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [show (∫ z, G i j z) = L.C i j * ∫ z, L.term i j z from integral_const_mul _ _,
    (L.term_integral hl.continuous hk i j).2]

end Localized

end
end DFT.Continuum.General.Scaling.Recovery
