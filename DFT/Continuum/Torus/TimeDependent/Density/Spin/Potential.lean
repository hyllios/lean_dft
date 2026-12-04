/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Literal.Differences
import QM.ManyBody.Torus.SpinComponents
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The elliptic potential for a finite-spin state

The difference estimates of Lemma 3.5 carry over to the spin-summed source
and the one shared external potential of the spin remark. Cauchy–Schwarz
over spin configurations preserves the orbital constants.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set
open scoped lp

variable {N D : ℕ} [NeZero N]

/-- Sum of the reduced orbital force sources over the spin configurations. -/
noncomputable def spinSummedQ {σ : Type*} [Fintype σ] (v : Fn D)
    (x : (Fin N → σ) → Wf N D) : Fn D :=
  ∑ ξ, qPsi v (x ξ)

/-- The common H², mean-zero solution of the spin-summed elliptic equation. -/
def IsSpinVPsi {σ : Type*} [Fintype σ] (v ρ ρ'' : Fn D)
    (x : (Fin N → σ) → Wf N D) (V : Fn D) : Prop :=
  MemHs 2 V ∧ V 0 = 0 ∧ ∀ m, 2 * kAct ρ V m = -ρ'' m - bilap ρ m + spinSummedQ v x m

private theorem weighted_spin_sum {ι κ : Type*} [Fintype ι] (w : κ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (F : ι → κ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    {A B : ι → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hb : ∀ i, Summable (fun k => w k * ‖F i k‖ ^ 2) ∧
      ∑' k, w k * ‖F i k‖ ^ 2 ≤ C * A i * B i) :
    Summable (fun k => w k * ‖∑ i, F i k‖ ^ 2) ∧
      ∑' k, w k * ‖∑ i, F i k‖ ^ 2 ≤ C * (∑ i, A i) * (∑ i, B i) := by
  classical
  let z (i : ι) : ℓ²(κ, ℂ) := ⟨fun k => (√(w k) : ℂ) * F i k, by
    change Memℓp (fun k => (√(w k) : ℂ) * F i k) 2
    rw [memℓp_gen_iff (by norm_num)]
    simpa [norm_mul, mul_pow, Real.sq_sqrt (hw _)] using (hb i).1⟩
  have hz (i : ι) : ‖z i‖ ^ 2 = ∑' k, w k * ‖F i k‖ ^ 2 := by
    simpa [z, norm_mul, mul_pow, Real.sq_sqrt (hw _)] using
      lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (z i)
  have hzsum (k : κ) : (∑ i, z i) k = (√(w k) : ℂ) * ∑ i, F i k := by
    simp only [lp.coeFn_sum, Finset.sum_apply, z, Finset.mul_sum]
  let Z := ∑ i, z i
  have hzterm (k : κ) : ‖Z k‖ ^ 2 = w k * ‖∑ i, F i k‖ ^ 2 := by
    rw [show Z k = _ from hzsum k, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (hw k)]
  have hZnorm : ‖Z‖ ^ 2 = ∑' k, ‖Z k‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      lp.norm_rpow_eq_tsum (p := 2) (by norm_num) Z
  have hnorm : ‖∑ i, z i‖ ^ 2 = ∑' k, w k * ‖∑ i, F i k‖ ^ 2 :=
    hZnorm.trans (tsum_congr hzterm)
  have hm : Summable (fun k => ‖Z k‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp Z.property
  refine ⟨hm.congr hzterm, ?_⟩
  have hle : ‖∑ i, z i‖ ≤ √C * (√(∑ i, A i) * √(∑ i, B i)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i => √C * (√(A i) * √(B i))) fun i _ => ?_).trans ?_)
    · calc ‖z i‖ = √(‖z i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
           _ ≤ √C * (√(A i) * √(B i)) := by
             rw [hz, ← mul_assoc]
             exact paper_aux_sqrt_le hC (hA i) (hb i).2
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le Finset.univ hA hB)
        (Real.sqrt_nonneg _)
  rw [← hnorm]
  simpa only [mul_pow, Real.sq_sqrt hC, Real.sq_sqrt (Finset.sum_nonneg fun i _ => hA i),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => hB i), mul_assoc] using
      pow_le_pow_left₀ (norm_nonneg _) hle 2

private theorem orbital_low {v : Fn D} (hD : D ≤ 3) (hVee : VeeAssumption v) :
    ∃ C ≥ 0, ∀ a b : Wf N D, MemH12 a → MemH12 b →
      Summable (fun m => ((1 + kSq m) ^ 2)⁻¹ * ‖qPsi v a m - qPsi v b m‖ ^ 2) ∧
        ∑' m, ((1 + kSq m) ^ 2)⁻¹ * ‖qPsi v a m - qPsi v b m‖ ^ 2 ≤
          C * normHsSqN 1 (a - b) * normH12Sq (a + b) := by
  obtain ⟨CK, hCK, hKd⟩ := paper_aux_qKin_dual_pair (N := N) hD
  set c1 : ℂ := -4 * (N : ℂ) with hc1
  set c2 : ℂ := -2 * (N : ℂ) * ((N : ℂ) - 1) with hc2
  obtain ⟨CV, hCV, hVd⟩ : ∃ CV ≥ 0, ∀ d s : Wf N D, MemH12 d → MemH12 s →
      Summable (fun m => ((1 + kSq m) ^ 2)⁻¹ * ‖c2 * (qVee v d s m + qVee v s d m)‖ ^ 2) ∧
      ∑' m, ((1 + kSq m) ^ 2)⁻¹ * ‖c2 * (qVee v d s m + qVee v s d m)‖ ^ 2
        ≤ CV * normHsSqN 1 d * (normH12Sq s + normH12Sq s) := by
    by_cases h01 : (1 : Fin N) = 0
    · have hz : c2 = 0 := by
        simp only [hc2, qb_eq_one_of_one_eq_zero h01, Nat.cast_one, sub_self, mul_zero]
      refine ⟨0, le_rfl, fun d s _ _ => ?_⟩
      simp only [hz, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, tsum_zero]
      exact ⟨summable_zero, le_rfl⟩
    · obtain ⟨CV, hCV, hb⟩ := paper_aux_qVee_dual_pair hD hVee h01
      refine ⟨‖c2‖ ^ 2 * CV, by positivity, fun d s hd hs => ?_⟩
      obtain ⟨hs1, hle⟩ := hb d s hd hs
      have e : ∀ m, ((1 + kSq m) ^ 2)⁻¹ * ‖c2 * (qVee v d s m + qVee v s d m)‖ ^ 2
          = ‖c2‖ ^ 2 * (((1 + kSq m) ^ 2)⁻¹ * ‖qVee v d s m + qVee v s d m‖ ^ 2) :=
        fun m => by rw [norm_mul, mul_pow]; ring
      simp only [e]
      refine ⟨hs1.mul_left _, ?_⟩
      rw [tsum_mul_left]
      calc _ ≤ ‖c2‖ ^ 2 * (CV * normHsSqN 1 d * (normH12Sq s + normH12Sq s)) :=
            mul_le_mul_of_nonneg_left hle (sq_nonneg _)
        _ = _ := by ring
  refine ⟨‖c1‖ ^ 2 * CK + CV, by positivity, fun Ψ₁ Ψ₂ h₁ h₂ => ?_⟩
  have hδ := h₁.sub h₂
  have hσ := paper_aux_memH12_add h₁ h₂
  have hpol := fun m => paper_aux_qPsi_polar hD hVee h₁ h₂ m
  obtain ⟨sK, bK⟩ := hKd _ _ hδ hσ
  obtain ⟨sV, bV⟩ := hVd _ _ hδ hσ
  set XK := fun m => qKin (Ψ₁ - Ψ₂) (Ψ₁ + Ψ₂) m + qKin (Ψ₁ + Ψ₂) (Ψ₁ - Ψ₂) m
  set XV := fun m => qVee v (Ψ₁ - Ψ₂) (Ψ₁ + Ψ₂) m + qVee v (Ψ₁ + Ψ₂) (Ψ₁ - Ψ₂) m
  have hpt : ∀ m, ((1 + kSq m) ^ 2)⁻¹ * ‖(qPsi v Ψ₁ m - qPsi v Ψ₂ m)‖ ^ 2
      ≤ 1 / 2 * (‖c1‖ ^ 2 * (((1 + kSq m) ^ 2)⁻¹ * ‖XK m‖ ^ 2)
        + ((1 + kSq m) ^ 2)⁻¹ * ‖c2 * XV m‖ ^ 2) := by
    intro m
    have hw : 0 ≤ ((1 + kSq m) ^ 2)⁻¹ := by have := bracket_pos m; positivity
    have e : (qPsi v Ψ₁ m - qPsi v Ψ₂ m) = (c1 * XK m + c2 * XV m) / 2 := by
      linear_combination hpol m / 2
    have hn : ‖(qPsi v Ψ₁ m - qPsi v Ψ₂ m)‖ ^ 2 ≤ (‖c1 * XK m‖ ^ 2 + ‖c2 * XV m‖ ^ 2) / 2 := by
      rw [e, norm_div, div_pow]
      have h4 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [h4]
      have := norm_add_sq_le (c1 * XK m) (c2 * XV m)
      nlinarith
    rw [norm_mul, mul_pow] at hn
    nlinarith [mul_le_mul_of_nonneg_left hn hw]
  have hR : Summable fun m => 1 / 2 * (‖c1‖ ^ 2 * (((1 + kSq m) ^ 2)⁻¹ * ‖XK m‖ ^ 2)
        + ((1 + kSq m) ^ 2)⁻¹ * ‖c2 * XV m‖ ^ 2) := ((sK.mul_left _).add sV).mul_left _
  have hsL := Summable.of_nonneg_of_le (fun m => mul_nonneg
    (by have := bracket_pos m; positivity) (sq_nonneg _)) hpt hR
  have hsum := Summable.tsum_le_tsum hpt hsL hR
  rw [tsum_mul_left, (sK.mul_left _).tsum_add sV, tsum_mul_left] at hsum
  refine ⟨hsL, hsum.trans ?_⟩
  calc _ ≤ 1 / 2 * (‖c1‖ ^ 2 * (CK * normHsSqN 1 (Ψ₁ - Ψ₂) *
               (normH12Sq (Ψ₁ + Ψ₂) + normH12Sq (Ψ₁ + Ψ₂))) +
               CV * normHsSqN 1 (Ψ₁ - Ψ₂) * (normH12Sq (Ψ₁ + Ψ₂) + normH12Sq (Ψ₁ + Ψ₂))) := by
                 gcongr
       _ = _ := by ring

private theorem orbital_high {v : Fn D} (hD : D ≤ 3) (hv : VeeAssumption v) :
    ∃ C ≥ 0, ∀ a b : Wf N D, MemH12 a → MemH12 b →
      MemL2 (qPsi v a) ∧ MemL2 (qPsi v a - qPsi v b) ∧
      normL2Sq (qPsi v a - qPsi v b) ≤ C * normH12Sq (a - b) * normH12Sq (a + b) := by
  obtain ⟨L,hL,h⟩ := qPsi_lipschitz (N := N) hD hv
  refine ⟨2 * L, by positivity, fun a b ha hb => ?_⟩
  obtain ⟨hm, hd, hn⟩ := h a b ha hb
  obtain ⟨_, _, hn'⟩ := h a (-b) ha (paper_aux_memH12_neg hb)
  rw [paper_aux_qPsi_neg, sub_neg_eq_add, paper_aux_normH12Sq_neg] at hn'
  have hp := paper_aux_normH12Sq_par ha hb
  have hs := normH12Sq_nonneg' (paper_aux_memH12_add ha hb)
  have hδ := normH12Sq_nonneg' (ha.sub hb)
  refine ⟨hm, hd, ?_⟩
  rcases le_total (normH12Sq (a-b)) (normH12Sq (a+b)) with hle | hle
  · nlinarith [mul_le_mul_of_nonneg_left (hp.trans (by linarith : _ ≤ 2*normH12Sq (a+b)))
      (mul_nonneg hL hδ)]
  · nlinarith [mul_le_mul_of_nonneg_left (hp.trans (by linarith : _ ≤ 2*normH12Sq (a-b)))
      (mul_nonneg hL hs)]

/-- Both polarized source estimates are independent of the number of spin
labels. The lower bound measures the state difference in ordinary H¹. -/
theorem spinSummedQ_difference {v : Fn D} (hD : D ≤ 3) (hv : VeeAssumption v) :
    ∃ C ≥ 0, ∀ (σ : Type*) [Fintype σ] (a b : (Fin N → σ) → Wf N D),
      (∀ i, MemH12 (a i)) → (∀ i, MemH12 (b i)) →
      let F := spinSummedQ v a - spinSummedQ v b
      let B := ∑ i, normH12Sq (a i + b i)
      MemL2 (spinSummedQ v a) ∧ MemL2 F ∧
        normL2Sq F ≤ C * (∑ i, normH12Sq (a i - b i)) * B ∧
        (∑' m, ((1 + kSq m) ^ 2)⁻¹ * ‖F m‖ ^ 2) ≤
          C * (∑ i, normHsSqN 1 (a i - b i)) * B := by
  classical
  obtain ⟨CH, hCH, hH⟩ := orbital_high (N := N) hD hv
  obtain ⟨CL, hCL, hL⟩ := orbital_low (N := N) hD hv
  refine ⟨max CH CL, hCH.trans (le_max_left _ _), fun σ _ a b ha hb => ?_⟩
  let F i (m : Mom D) := qPsi v (a i) m - qPsi v (b i) m
  have he (m : Mom D) : (spinSummedQ v a - spinSummedQ v b) m = ∑ i, F i m := by
    simp [spinSummedQ, F, Finset.sum_sub_distrib]
  have hB i := normH12Sq_nonneg' (paper_aux_memH12_add (ha i) (hb i))
  have hA i := normH12Sq_nonneg' ((ha i).sub (hb i))
  have hhigh := weighted_spin_sum (fun _ : Mom D => (1 : ℝ)) (fun _ => zero_le_one)
    F hCH hA hB (fun i => by
      simpa only [one_mul, F, MemL2, normL2Sq, Pi.sub_apply] using (hH _ _ (ha i) (hb i)).2)
  have hlow := weighted_spin_sum (fun m : Mom D => ((1 + kSq m) ^ 2)⁻¹)
    (fun _ => by positivity) F hCL (fun i => ne_normHsSqN_nonneg 1 (a i - b i)) hB
    (fun i => hL _ _ (ha i) (hb i))
  have hm : MemL2 (spinSummedQ v a) := by
    change MemL2 (∑ i, qPsi v (a i))
    apply MemHs.memL2 (s := 0)
    exact Finset.sum_induction _ (fun x => MemHs 0 x) (fun _ _ => MemHs.add)
      (by simp [MemHs]) (fun i _ => paper_aux_memHs_zero (hH _ _ (ha i) (hb i)).1)
  have hu := Finset.sum_nonneg (s := Finset.univ) fun i _ => hB i
  dsimp only
  simp only [MemL2, normL2Sq, he, one_mul] at hhigh ⊢
  refine ⟨hm, hhigh.1, hhigh.2.trans ?_, hlow.2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun i _ => hA i)) hu
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Finset.sum_nonneg fun i _ => ne_normHsSqN_nonneg 1 _)) hu

/-- The shared elliptic field is real and unique on all H¹₂ spinors for
density data with constant mass. Uniqueness holds even among complex fields. -/
theorem spinVPsi_existsUnique {v : Fn D} (hD : D ≤ 3) (hv : VeeAssumption v)
    {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ} {mass : ℂ} (hT : 0 < T) (hc : 0 < c)
    (hρ : InD ρ ρ' ρ'' T) (hr : ∀ t ∈ Icc 0 T, IsReal (ρ t))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x, c ≤ (pointValue (ρ t) x).re)
    (hM : ∀ t ∈ Icc 0 T, ρ t 0 = mass) {σ : Type*} [Fintype σ]
    (x : (Fin N → σ) → Wf N D) (hx : ∀ i, MemH12 (x i)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ V : Fn D, IsReal V ∧ IsSpinVPsi v (ρ t) (ρ'' t) x V ∧
      ∀ W, IsSpinVPsi v (ρ t) (ρ'' t) x W → W = V := by
  classical
  obtain ⟨_, _, hQ⟩ := spinSummedQ_difference (N := N) hD hv
  have hQm := (hQ σ x x hx hx).1
  obtain ⟨h4, hd1, h2, hd2, h0⟩ := hρ
  have hp := nx_deriv_const_zero hT hM
    (hasDerivWithinAt_coeff hd1 (fun u hu => memHs_mono (by norm_num) (h4.1 u hu)) 0)
  have hpp := nx_deriv_const_zero hT hp
    (hasDerivWithinAt_coeff hd2 (fun u hu => memHs_mono (by norm_num) (h2.1 u hu)) 0)
  let F : Fn D := (1 / 2 : ℝ) • (-ρ'' t - bilap (ρ t) + spinSummedQ v x)
  have hF : MemL2 F := ((((h0.1 t ht).neg.sub
    (paper_aux_memHs_zero (vc_bilap_bound (h4.1 t ht)).1)).add
    (paper_aux_memHs_zero hQm)).smul _).memL2
  have hF0 : F 0 = 0 := by
    simp [F, hpp t ht, paper_aux_bilap_zero, spinSummedQ, paper_aux_qPsi_zero]
  have hQr : IsReal (spinSummedQ v x) := by
    intro m
    simp only [spinSummedQ, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => paper_aux_isReal_qPsi hD hv (hx i) m
  have hFr : IsReal F := by
    have hj := (InD.isReal_deriv hT ⟨h4, hd1, h2, hd2, h0⟩ hr t ht).2
    have hk := nx_isReal_bilap (hr t ht)
    intro m
    simp [F, hj m, hk m, hQr m, Complex.real_smul, map_ofNat]
  obtain ⟨V, ⟨hV2,hVz,hVK⟩, hu⟩ := (paper_lemma_3_2_a hD ⟨h4,hd1,h2,hd2,h0⟩ hr hc hpos).2.1
    t ht F hF hF0
  have hVr : IsReal V := by
    have hrK : kAct (ρ t) (kxRefl V) = F := by
      funext m
      rw [kx_kAct_kxRefl (hr t ht), hVK, hFr m, Complex.conj_conj]
    have he := hu (kxRefl V) ⟨kx_memHs_kxRefl hV2, by simp [kxRefl, hVz], hrK⟩
    intro m
    simpa only [kxRefl, neg_neg] using (congrFun he (-m)).symm
  have hFval m : 2 * F m = -ρ'' t m - bilap (ρ t) m + spinSummedQ v x m := by
    simp only [F, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Complex.real_smul]
    push_cast
    ring
  refine ⟨V, hVr, ⟨hV2,hVz, fun m => hVK ▸ hFval m⟩, fun W hW => hu W ⟨hW.1,hW.2.1,?_⟩⟩
  exact funext fun m => mul_left_cancel₀ two_ne_zero ((hW.2.2 m).trans (hFval m).symm)

/-- Uniform lower and upper endpoint estimates for two common external fields
at the same time, in terms of squared direct-sum spinor norms. -/
theorem spinVPsi_difference {v : Fn D} (hD : D ≤ 3) (hv : VeeAssumption v)
    {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ} (hc : 0 < c) (hρ : InD ρ ρ' ρ'' T)
    (hr : ∀ t ∈ Icc 0 T, IsReal (ρ t)) (hpos : ∀ t ∈ Icc 0 T, ∀ x, c ≤ (pointValue (ρ t) x).re) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ (σ : Type*) [Fintype σ] (a b : (Fin N → σ) → Wf N D),
      (∀ i, MemH12 (a i)) → (∀ i, MemH12 (b i)) → ∀ V W : Fn D,
      IsSpinVPsi v (ρ t) (ρ'' t) a V → IsSpinVPsi v (ρ t) (ρ'' t) b W →
      let B := ∑ i, normH12Sq (a i + b i)
      normL2Sq (V - W) ≤ C * (∑ i, normHsSqN 1 (a i - b i)) * B ∧
        normHsSq 2 (V - W) ≤ C * (∑ i, normH12Sq (a i - b i)) * B := by
  classical
  obtain ⟨CQ,hCQ,hQ⟩ := spinSummedQ_difference (N := N) hD hv
  obtain ⟨A, hA⟩ := paper_aux_uniform_l1 hD hρ
  obtain ⟨CI,hCI,hinv⟩ := kAct_exists (D := D) hc A
  obtain ⟨CH,hCH,hH⟩ := kAct_H2_estimate (D := D) hc A
  let C := (2 * CI + CH) * CQ
  refine ⟨C, by dsimp [C]; positivity, fun t ht σ _ a b ha hb V W hV hW => ?_⟩
  obtain ⟨_,_,hh,hl⟩ := hQ σ a b ha hb
  let u := V - W
  let F := spinSummedQ v a - spinSummedQ v b
  have hρ1 := memHs_mono (by norm_num : 1 ≤ 4) (hρ.1.1 t ht)
  have hu : MemHs 2 u := hV.1.sub hW.1
  have h0 : u 0 = 0 := by simp [u, hV.2.1, hW.2.1]
  have hKu (m : Mom D) : kAct (ρ t) u m = F m / 2 := by
    dsimp only [u]
    rw [ne_kAct_sub_right hρ1 (memHs_mono (Nat.zero_le _) hV.1) (memHs_mono (Nat.zero_le _) hW.1)]
    dsimp only [F, Pi.sub_apply]
    linear_combination (hV.2.2 m - hW.2.2 m) / 2
  have hkn m : ‖kAct (ρ t) u m‖ ^ 2 ≤ ‖F m‖ ^ 2 := by
    rw [hKu, norm_div]
    norm_num
    nlinarith [sq_nonneg ‖F m‖]
  obtain ⟨z,hz,_,hKz,hzb⟩ := hinv (ρ t) (hA t ht).1 (hA t ht).2 (hpos t ht) u hu.memL2 h0
  obtain ⟨hkm, hkl⟩ := ne_dual_bound (hA t ht).1 (hr t ht) hu hz hKz hCI hzb
  obtain ⟨hkm', hkh⟩ := hH (ρ t) (hA t ht).1 (hA t ht).2 (hpos t ht) u hu h0
  have hmF := (hQ σ a b ha hb).2.1
  have hw (m : Mom D) : 0 ≤ ((1 + kSq m) ^ 2)⁻¹ := by positivity
  have hw1 (m : Mom D) : ((1 + kSq m) ^ 2)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    nlinarith [kSq_nonneg m, sq_nonneg (kSq m)]
  have hlF : Summable (fun m => ((1 + kSq m) ^ 2)⁻¹ * ‖F m‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (hw m) (sq_nonneg _))
      (fun m => mul_le_of_le_one_left (sq_nonneg _) (hw1 m)) hmF
  have hkL := hkm.tsum_le_tsum (fun m => mul_le_mul_of_nonneg_left (hkn m) (hw m)) hlF
  have hkH := hkm'.tsum_le_tsum hkn hmF
  have hB := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
    normH12Sq_nonneg' (paper_aux_memH12_add (ha i) (hb i))
  have hD0 := Finset.sum_nonneg (s := Finset.univ) fun i _ => ne_normHsSqN_nonneg 1 (a i - b i)
  have hD2 := Finset.sum_nonneg (s := Finset.univ) fun i _ => normH12Sq_nonneg' ((ha i).sub (hb i))
  dsimp only
  constructor
  · refine (hkl.trans (mul_le_mul_of_nonneg_left (hkL.trans hl) (by positivity))).trans ?_
    dsimp only [C]
    simp only [mul_assoc]
    rw [← mul_assoc 2 CI]
    apply mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCH)
    positivity
  · refine (hkh.trans (mul_le_mul_of_nonneg_left (hkH.trans hh) hCH)).trans ?_
    dsimp only [C]
    simp only [mul_assoc]
    apply mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (show 0 ≤ 2*CI by positivity))
    positivity

/-- The Lipschitz estimate for the true sum of tagged current divergences.
The orbital constant also bounds the sum on the finite Hilbert direct sum. -/
theorem spin_current_difference (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ (ι : Type*) [Fintype ι] (a b : ι → Wf N D),
      (∀ i, MemHsN 2 (a i)) → (∀ i, MemHsN 2 (b i)) →
      (∀ i, NxH11 (a i)) → (∀ i, NxH11 (b i)) →
      let J := (∑ i, divCurrent (a i)) - ∑ i, divCurrent (b i)
      MemL2 J ∧ normL2Sq J ≤ C * (∑ i, normH11Sq (a i - b i)) *
        (∑ i, (normH11Sq (a i) + normH11Sq (b i))) := by
  classical
  obtain ⟨C,hC,hl⟩ := nx_dj_lip (N := N) hD
  refine ⟨C,hC,fun ι _ a b ha hb ha' hb' => ?_⟩
  have h := weighted_spin_sum (fun _ : Mom D => (1 : ℝ)) (fun _ => zero_le_one)
    (fun i q => (divCurrent (a i) - divCurrent (b i)) q) hC
    (fun i => normH11Sq_nonneg' (a i - b i))
    (fun i => add_nonneg (normH11Sq_nonneg' (a i)) (normH11Sq_nonneg' (b i)))
    (fun i => by simpa only [MemL2,normL2Sq,one_mul] using hl (a i) (b i) (ha i) (hb i) (ha' i) (hb' i))
  simpa only [MemL2,normL2Sq,one_mul,Pi.sub_apply,Finset.sum_sub_distrib,Finset.sum_apply] using h

end DFT.Continuum.Torus.TimeDependent.Density
