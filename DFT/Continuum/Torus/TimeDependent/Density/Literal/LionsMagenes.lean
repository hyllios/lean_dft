/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.ODE.ZeroIntegralEnergy
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Damped.EnergyIdentity
import DFT.Continuum.Torus.TimeDependent.Density.Literal.Section3

/-!
# The Lions–Magenes energy proof of Lemma 3.10

## Main results

* `paper_lemma_3_10_lions_magenes` identifies the density and potential of a nonlinear
  solution from the two dual energy identities and an integral Grönwall inequality.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter MeasureTheory Topology
open scoped ComplexConjugate Interval

variable {D N : ℕ} [NeZero N] {Vee : Fn D} {fermionic : Bool} {Ψ₀ : Wf N D}
  {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

private theorem mismatch_zero (hD : D ≤ 3) (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c)
    {τ : ℝ} (hτ : τ ∈ Ioc 0 T) (Ψ : ℝ → Wf N D) (V : ℝ → Fn D)
    (hcl : InClass Ψ τ) (hVb : BddHs 2 V τ) :
    let h := fun t => density (Ψ t) - ρ t
    let g := fun t => -divCurrent (Ψ t) - ρ' t
    let F := fun t q => -bilap (h t) q - 2 * kAct (h t) (V t) q - 2 * kAct (density (Ψ t)) (g t) q
    (∀ q, ∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun s => h s q) (g t q) (Icc 0 τ) t) →
    (∀ q, ∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun s => g s q) (F t q) (Icc 0 τ) t) →
    h 0 = 0 → g 0 = 0 → ∀ t ∈ Icc 0 τ, h t = 0 ∧ g t = 0 := by
  intro h g F hd hd' hh0 hg0
  obtain ⟨B, hB⟩ := hcl.2.1
  obtain ⟨BV, hBV⟩ := hVb
  obtain ⟨Bh, Bg, A, hb⟩ := hdata.du_uniform_bounds hD hτ hB
  obtain ⟨Cd, hCd, hdens⟩ := density_H3_bound (N := N) hD
  obtain ⟨R, hR⟩ := hdata.mem_D.1.bdd
  let H := 2 * (Cd * B ^ 2) + 4 * R
  have hH t (ht : t ∈ Icc 0 τ) : MemHs 3 (h t) ∧ normHsSq 3 (h t) ≤ H := by
    have hx := hdens (Ψ t) (hB t ht).1
    have hr := hR t ⟨ht.1, ht.2.trans hτ.2⟩
    have hr3 : MemHs 3 (ρ t) := memHs_mono (by norm_num) hr.1
    refine ⟨hx.1.sub hr3, (du_normHsSq_sub_le hx.1 hr3).trans ?_⟩
    have hrb := du_normHsSq_le_of_le (s := 3) (by norm_num) hr.1
    have hxb := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (du_normH12Sq_nonneg _) (hB t ht).2 2) hCd
    dsimp only [H]
    linarith [hx.2, hr.2]
  obtain ⟨Cf, hCf, hacc⟩ := damped_acceleration_bound hD
  have hf t (ht : t ∈ Icc 0 τ) : MemHsB (-1) (F t) ∧
      normHsBSq (-1) (F t) ≤ 3 * H + Cf * Bh * BV + 12 * A ^ 2 * Bg := by
    obtain ⟨hm, he⟩ := hacc (h t) (g t) (density (Ψ t)) (V t) (hH t ht).1
      (hb t ht).2.1.1 (hb t ht).2.2.1.of_norm (hBV t ht).1
    have hn := nx_normHsSq_nonneg 2 (h t)
    have hn' := nx_normHsSq_nonneg 2 (V t)
    have hn'' := nx_normHsSq_nonneg 1 (g t)
    have hA : 0 ≤ ∑' q, ‖density (Ψ t) q‖ := tsum_nonneg fun _ => norm_nonneg _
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
  obtain ⟨hS, hai, hbi, hinc⟩ := damped_lions_magenes_energy hτ.1.le h g F hH
    (fun t ht => (hb t ht).2.1) hf hd hd'
  have hEi t (ht : t ∈ Icc 0 τ) : E t = ∫ s in (0 : ℝ)..t, P s := by
    obtain ⟨hh, hg⟩ := hinc t ht
    rw [hh0] at hh
    rw [hg0] at hg
    simp only [normHsSq, normL2Sq, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, tsum_zero, sub_zero] at hh hg
    have hs : uIcc (0 : ℝ) t ⊆ uIcc 0 τ := by
      rw [uIcc_of_le ht.1, uIcc_of_le hτ.1.le]
      exact Icc_subset_Icc le_rfl ht.2
    exact (congrArg₂ (· + ·) hh hg).trans
      (intervalIntegral.integral_add (hai.mono_set hs) (hbi.mono_set hs)).symm
  obtain ⟨CK, hCK, hk⟩ := du_kAct_bound_H2 hD
  have hp t (ht : t ∈ Icc 0 τ) : P t ≤ (3 + 2 * (CK * max BV 0)) * E t := by
    obtain ⟨hh, hg, hr⟩ := hb t ht
    have hs := du_energy_step hD hCK hk (hB t ht).1 hh.1 hg.1 (hBV t ht).1 hr.1 hr.2 hh.2 hg.2
      (le_max_right BV 0) ((hBV t ht).2.trans (le_max_left _ _))
    have hm q : a t q + b t q = du_rate (Ψ t) (h t) (g t) (V t) q := by
      simp only [a, b, F, bilap, du_rate]
      conv_lhs => rw [mul_comm (conj (h t q)) (g t q), mul_comm (conj (g t q)) (_ - _)]
      exact du_mode_identity _ _ _ _ _
    dsimp only [P, E]
    rw [← (hS t ht).1.tsum_add (hS t ht).2, tsum_congr hm]
    exact hs.2.2.trans_eq (congrArg (_ * ·) (hh.1.tsum_add hg.1.summable_sq))
  have hEz := ForMathlib.integral_energy_zero hτ.1.le (hai.add hbi) hEi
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

/-- Lemma 3.10 by the density and velocity Lions–Magenes identities. -/
theorem paper_lemma_3_10_lions_magenes (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {T' : ℝ} (hT' : T' ∈ Ioc 0 T)
    {Ψ : ℝ → Wf N D} {V : ℝ → Fn D} (hΨ : InClass Ψ T')
    (hV : ∀ t ∈ Icc 0 T', IsVPsi Vee ρ ρ'' t (Ψ t) (V t))
    (hsol : IsSolution Vee (nlsPot V ρ' Ψ) Ψ₀ T' Ψ) :
    (∀ t ∈ Icc 0 T', density (Ψ t) = ρ t) ∧ (∀ t ∈ Icc 0 T', nlsPot V ρ' Ψ t = V t) ∧
      IsSolution Vee V Ψ₀ T' Ψ := by
  have hnls := paper_aux_isNLS hD hVee hdata hT' hΨ hV hsol
  have hW := nlsPot_real_memHs hD hdata hT' hnls
  obtain ⟨B, hB⟩ := hΨ.2.1
  have hacc (m : Mom D) (t : ℝ) (ht : t ∈ Icc 0 T') :
      HasDerivWithinAt (fun u => -divCurrent (Ψ u) m - ρ' u m)
        (-bilap (density (Ψ t) - ρ t) m - 2 * kAct (density (Ψ t) - ρ t) (V t) m
          - 2 * kAct (density (Ψ t)) (-divCurrent (Ψ t) - ρ' t) m) (Icc 0 T') t := by
    have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hT'.2⟩
    have hfb := (force_balance_eq hD hVee hdata.symm hW hsol m t ht).sub
      (hdata.hasDerivWithinAt_ρ' hT' m t ht)
    convert hfb using 1
    have hρΨ : MemHs 1 (density (Ψ t)) :=
      memHs_mono (by norm_num) (density_memHs_two hD (hB t ht).1)
    have hρt : MemHs 1 (ρ t) := memHs_mono (by norm_num) (hdata.mem_D.1.1 t htT)
    have hVt : MemHs 0 (V t) := memHs_mono (Nat.zero_le _) (hnls.2.2.1 t ht).2.1
    have hh' : MemHs 0 (-divCurrent (Ψ t) - ρ' t) :=
      (divCurrent_memHs_zero hD (hB t ht).1).neg.sub
        (memHs_mono (Nat.zero_le _) (hdata.mem_D.2.2.1.1 t htT))
    have hsplit : nlsPot V ρ' Ψ t = V t + (-divCurrent (Ψ t) - ρ' t) := by
      simp only [nlsPot]; abel
    have hK1 := congrFun (kAct_add_right hρΨ hVt hh') m
    have hK2 := congrFun (kAct_sub_left hρΨ hρt hVt) m
    have hvpsi := (hnls.2.2.1 t ht).2.2.2 m
    rw [hsplit, hK1]
    simp only [Pi.add_apply, Pi.sub_apply] at hK2 ⊢
    rw [← hK2]
    simp only [bilap, Pi.sub_apply] at hvpsi ⊢
    linear_combination hvpsi
  have hz := mismatch_zero hD hdata hT' Ψ V hΨ hnls.2.1
    (fun m t ht => (continuity_equation hD hVee hW hsol m t ht).sub
      (hdata.hasDerivWithinAt_ρ hT' m t ht))
    hacc (by simp only [hsol.2.1, hdata.init_density, sub_self])
    (by simp only [hsol.2.1, hdata.init_current, sub_self])
  have heq t (ht : t ∈ Icc 0 T') : nlsPot V ρ' Ψ t = V t := by
      have hg := sub_eq_zero.mp (hz t ht).2
      simp only [nlsPot]; rw [← hg]; abel
  exact ⟨fun t ht => sub_eq_zero.mp (hz t ht).1, heq, hsol.congr heq⟩

end DFT.Continuum.Torus.TimeDependent.Density
