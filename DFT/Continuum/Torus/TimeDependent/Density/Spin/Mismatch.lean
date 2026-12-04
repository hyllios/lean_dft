/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Damped.EnergyIdentity
import DFT.Continuum.Torus.TimeDependent.Density.Spin.DampingForm
import ForMathlib.Analysis.ODE.ZeroIntegralEnergy

/-!
# Damped mismatch for a spin-summed density

## Main results

* `spin_density_mismatch_zero` derives the zero mismatch from the spin density
  force equation and the two Lions–Magenes identities. Statement pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter MeasureTheory Topology
open scoped ComplexConjugate Interval

variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

/-- The density and its velocity vanish from compatible zero traces when their
acceleration satisfies the damped force equation of a general finite spinor. -/
theorem spin_density_mismatch_zero (hD : D ≤ 3) {T : ℝ} (hT : 0 ≤ T)
    (x : ℝ → (Fin N → σ) → Wf N D) (hx : ∀ t ∈ Icc 0 T, ∀ ξ, MemH12 (x t ξ))
    (h g V : ℝ → Fn D) (hV : BddHs 2 V T) (hhigh : BddHs 3 h T)
    {Bh Bg A : ℝ} (hb : ∀ t ∈ Icc 0 T,
      (MemHs 2 (h t) ∧ normHsSq 2 (h t) ≤ Bh) ∧
      (MemHs 1 (g t) ∧ normHsSq 1 (g t) ≤ Bg) ∧
      Summable (fun m => ‖spinSummedDensity (x t) m‖) ∧ (∑' m, ‖spinSummedDensity (x t) m‖) ≤ A)
    (hh0 : h 0 = 0) (hg0 : g 0 = 0) :
    let F := fun t q => -bilap (h t) q - 2 * kAct (h t) (V t) q -
      2 * kAct (spinSummedDensity (x t)) (g t) q
    (∀ q, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => h s q) (g t q) (Icc 0 T) t) →
    (∀ q, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => g s q) (F t q) (Icc 0 T) t) →
    ∀ t ∈ Icc 0 T, h t = 0 ∧ g t = 0 := by
  intro F hd hd'
  obtain ⟨H, hH⟩ := hhigh
  obtain ⟨BV, hBV⟩ := hV
  obtain ⟨Cf, hCf, hacc⟩ := damped_acceleration_bound hD
  have hf t (ht : t ∈ Icc 0 T) : MemHsB (-1) (F t) ∧
      normHsBSq (-1) (F t) ≤ 3 * H + Cf * Bh * BV + 12 * A ^ 2 * Bg := by
    obtain ⟨hm, he⟩ := hacc (h t) (g t) (spinSummedDensity (x t)) (V t) (hH t ht).1
      (hb t ht).2.1.1 (hb t ht).2.2.1.of_norm (hBV t ht).1
    have hn := nx_normHsSq_nonneg 2 (h t)
    have hn' := nx_normHsSq_nonneg 2 (V t)
    have hn'' := nx_normHsSq_nonneg 1 (g t)
    have hA : 0 ≤ ∑' q, ‖spinSummedDensity (x t) q‖ := tsum_nonneg fun _ => norm_nonneg _
    refine ⟨hm, he.trans ?_⟩
    exact add_le_add (add_le_add (by gcongr; exact (hH t ht).2)
      (mul_le_mul (mul_le_mul_of_nonneg_left (hb t ht).1.2 hCf) (hBV t ht).2 hn'
        (mul_nonneg hCf (hn.trans (hb t ht).1.2))))
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA (hb t ht).2.2.2 2) (by norm_num))
        (hb t ht).2.1.2 hn'' (by positivity))
  let a t q := (1 + kSq q ^ 2) * (2 * (conj (h t q) * g t q).re)
  let b t q := 2 * (conj (g t q) * F t q).re
  let P t := (∑' q, a t q) + ∑' q, b t q
  let E t := normHsSq 2 (h t) + normL2Sq (g t)
  obtain ⟨hS, hai, hbi, hinc⟩ := damped_lions_magenes_energy hT h g F hH
    (fun t ht => (hb t ht).2.1) hf hd hd'
  have hEi t (ht : t ∈ Icc 0 T) : E t = ∫ s in (0 : ℝ)..t, P s := by
    obtain ⟨hh, hg⟩ := hinc t ht
    rw [hh0] at hh
    rw [hg0] at hg
    simp only [normHsSq, normL2Sq, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, tsum_zero, sub_zero] at hh hg
    have hs : uIcc (0 : ℝ) t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl ht.2
    exact (congrArg₂ (· + ·) hh hg).trans
      (intervalIntegral.integral_add (hai.mono_set hs) (hbi.mono_set hs)).symm
  obtain ⟨CK, hCK, hk⟩ := du_kAct_bound_H2 hD
  have hp t (ht : t ∈ Icc 0 T) : P t ≤ (3 + 2 * (CK * max BV 0)) * E t := by
    obtain ⟨hh, hg, hr⟩ := hb t ht
    have hz : MemH12 (0 : Wf N D) := by simp [MemH12]
    have hr₀ : Summable fun m => ‖density (0 : Wf N D) m‖ := by simp [density, rhoBil]
    have hs := du_energy_step hD hCK hk hz hh.1 hg.1 (hBV t ht).1 hr₀ le_rfl hh.2 hg.2
      (le_max_right BV 0) ((hBV t ht).2.trans (le_max_left _ _))
    let d (m : Mom D) := (conj (g t m) * kAct (spinSummedDensity (x t)) (g t) m).re
    obtain ⟨hds, hpos⟩ := spin_damping_form hD (x t) (hx t ht) hg.1
    have hm q : a t q + b t q = du_rate (0 : Wf N D) (h t) (g t) (V t) q - 4 * d q := by
      have hmode := du_mode_identity (kSq q ^ 2) (h t q) (g t q)
        (kAct (h t) (V t) q) (kAct (spinSummedDensity (x t)) (g t) q)
      have hzK : kAct (density (0 : Wf N D)) (g t) q = 0 := by
        simp [kAct, density, rhoBil]
      simp only [a, b, F, bilap, du_rate, d, hzK, mul_zero, Complex.zero_re, sub_zero]
      conv_lhs => rw [mul_comm (conj (h t q)) (g t q), mul_comm (conj (g t q)) (_ - _)]
      exact hmode
    dsimp only [P, E]
    rw [← (hS t ht).1.tsum_add (hS t ht).2, tsum_congr hm,
      hs.1.of_norm.tsum_sub (hds.mul_left 4), tsum_mul_left]
    exact (sub_le_self _ (mul_nonneg (by norm_num) hpos)).trans
      (hs.2.2.trans_eq (congrArg (_ * ·) (hh.1.tsum_add hg.1.summable_sq)))
  have hEz := ForMathlib.integral_energy_zero hT (hai.add hbi) hEi
    (fun t _ => add_nonneg (nx_normHsSq_nonneg 2 (h t)) (tsum_nonneg fun _ => sq_nonneg _)) hp
  intro t ht
  have hz := hEz t ht
  change normHsSq 2 (h t) + normL2Sq (g t) = 0 at hz
  have hn : 0 ≤ normL2Sq (g t) := tsum_nonneg fun _ => sq_nonneg _
  have hn' := nx_normHsSq_nonneg 2 (h t)
  constructor
  · funext q
    have hu := norm_sq_le_normHsSq (hb t ht).1.1 q
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (show ‖h t q‖ ^ 2 = 0 by nlinarith))
  · funext q
    have hu : ‖g t q‖ ^ 2 ≤ normL2Sq (g t) :=
      (hb t ht).2.1.1.summable_sq.le_tsum q (fun _ _ => sq_nonneg _)
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (show ‖g t q‖ ^ 2 = 0 by nlinarith))

end DFT.Continuum.Torus.TimeDependent.Density
