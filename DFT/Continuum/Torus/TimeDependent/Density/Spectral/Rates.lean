/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Literal.Differences

/-!
# Current dissipation in the spectral energy estimate

## Main results

* `DensityData.spectral_energy_rates` bounds the potential and the energy production with
  constants independent of the energy cutoff. The statement is (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set
open scoped ComplexConjugate

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {Ψ₀ : Wf N D} {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

omit [NeZero N] in
/-- The truncated bracket and full total momentum are controlled by the mixed energy. -/
theorem spectral_bracket_sum_le (M : ℝ) {Φ : Wf N D} (h : MemH12 Φ) :
    normHsSqN 1 (rgMul (fun q => 1 + rgB M q) Φ) +
      normL2SqN (rgMul (fun q => 1 + kSq q) Φ) ≤ 4 * normH12Sq Φ := by
  let f (p : Fin N → Mom D) := (1 + kSq (totalMom p) ^ 2) * (1 + kSqN p) * ‖Φ p‖ ^ 2
  have hf : Summable f := h
  have hface (p : Fin N → Mom D) (b : ℝ) (hb : 0 ≤ b) (hle : b ≤ kSq (totalMom p)) :
      (1 + kSqN p) * (1 + b) ^ 2 * ‖Φ p‖ ^ 2 ≤ 2 * f p := by
    have he : (1 + b) ^ 2 ≤ 2 * (1 + kSq (totalMom p) ^ 2) := by
      nlinarith [sq_nonneg (b - 1), pow_le_pow_left₀ hb hle 2]
    dsimp [f]
    have hw : 0 ≤ 1 + kSqN p := by linarith [kSqN_nonneg p]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hw)
      (sq_nonneg ‖Φ p‖)]
  have hpoint (p : Fin N → Mom D) :
      (1 + kSqN p ^ 1) * ‖rgMul (fun q => 1 + rgB M q) Φ p‖ ^ 2 ≤ 2 * f p := by
    simpa only [rgMul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, pow_one,
      abs_of_pos (by linarith [rgB_nonneg M (totalMom p)] : 0 < 1 + rgB M (totalMom p)),
      mul_assoc] using hface p _ (rgB_nonneg M _) (rgB_le M _)
  have hpoint' (p : Fin N → Mom D) : ‖rgMul (fun q => 1 + kSq q) Φ p‖ ^ 2 ≤ 2 * f p := by
    have hp := hface p _ (kSq_nonneg _) le_rfl
    have hp' : (1 + kSq (totalMom p)) ^ 2 * ‖Φ p‖ ^ 2 ≤
        (1 + kSqN p) * (1 + kSq (totalMom p)) ^ 2 * ‖Φ p‖ ^ 2 := by
      nlinarith [mul_nonneg (kSqN_nonneg p)
        (mul_nonneg (sq_nonneg (1 + kSq (totalMom p))) (sq_nonneg ‖Φ p‖))]
    simpa only [rgMul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (bracket_pos _)] using hp'.trans hp
  have htw := hf.mul_left 2
  have h₁ := (Summable.of_nonneg_of_le (fun p => by have := kSqN_nonneg p; positivity)
    hpoint htw).tsum_le_tsum
    hpoint htw
  have h₂ := (Summable.of_nonneg_of_le (fun p => sq_nonneg _) hpoint' htw).tsum_le_tsum
    hpoint' htw
  simp only [tsum_mul_left] at h₁ h₂
  change _ ≤ 4 * ∑' p, f p
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- Lemma 3.8 and the physical potential give half of the squared H² current as dissipation
when the momentum multiplier agrees with the untruncated weight on the current's support. -/
theorem DensityData.spectral_energy_rates (hD : D ≤ 3) (hv : VeeAssumption Vee)
    (data : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) (K : ℝ) :
    ∃ A ≥ 1, ∀ t ∈ Icc 0 T, ∀ (M : ℝ), 0 < M → ∀ (Φ : Wf N D),
      MemHsN 2 Φ → MemH12 Φ → IsSymm fermionic Φ → MemHs 2 (divCurrent Φ) →
      (∀ q, divCurrent Φ q ≠ 0 → rgB M q = kSq q) →
      let W := nxU Vee ρ ρ' ρ'' T t Φ
      let R := 1 + normH12Sq Φ
      let J := normHsSq 2 (divCurrent Φ)
      normL2Sq W ≤ A * R ^ 2 ∧ normHsSq 2 W ≤ A * (R ^ 2 + J) ∧
        rgD Vee K M W Φ + J / 2 ≤ A * R ^ 2 := by
  obtain ⟨Cv, hCv, hvb⟩ := data.nx_V_spec (Vee := Vee) hD
  obtain ⟨Cq, hCq, hqb⟩ := nx_qPsi_bound (N := N) hD hv
  obtain ⟨Cj, hCj, hjb⟩ := du_divCurrent_bound (N := N) hD
  obtain ⟨C, hC, hrate⟩ := paper_lemma_3_8 (N := N) hD hv K
  obtain ⟨Br, hBr⟩ := data.mem_D.2.2.1.bdd
  let B := 1 + Cv * (1 + Cq) + max Br 0 + Cj
  have hz := mul_nonneg hCv (by linarith : 0 ≤ 1 + Cq)
  have hB : 1 ≤ B := by dsimp [B]; linarith [le_max_right Br 0]
  refine ⟨12 * B + 32 * C ^ 2 + 2, by nlinarith [sq_nonneg C], ?_⟩
  intro t ht M hM Φ h2 h12 hs hj hband
  let V := nxV Vee ρ ρ'' t Φ
  let r := ρ' t
  let j := divCurrent Φ
  let W := V - r - j
  let R := 1 + normH12Sq Φ
  have hW : nxU Vee ρ ρ' ρ'' T t Φ = W := by simp [W, V, r, j, nxU, nx_clamp_of_mem ht,
    sub_right_comm]
  dsimp only
  rw [hW]
  have hn := normH12Sq_nonneg' h12
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hnR : normH12Sq Φ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hn (by dsimp [R]; linarith) 2
  obtain ⟨hq, hqle⟩ := hqb Φ h12
  obtain ⟨hVr, hVs, hvle⟩ := hvb t ht Φ h12 hq (paper_aux_isReal_qPsi hD hv h12)
  obtain ⟨hjm, hjle⟩ := hjb Φ h12
  have hrv : MemHs 2 r := (hBr t ht).1
  have hVm : MemHs 2 V := hVs.1
  have hsub := hVm.sub hrv
  have hWm : MemHs 2 W := hsub.sub hj
  have hWr : IsReal W :=
    (hVr.sub (InD.isReal_deriv data.T_pos data.mem_D data.real t ht).1).sub (isReal_divCurrent Φ)
  have hscaled (z : ℝ) (hz : z ≤ B) : z * R ^ 2 ≤ B * R ^ 2 :=
    mul_le_mul_of_nonneg_right hz (sq_nonneg R)
  have hvm : normHsSq 2 V ≤ B * R ^ 2 := by
    have hq' := hqle.trans (mul_le_mul_of_nonneg_left hnR hCq)
    have hq'' : 1 + normL2Sq (qPsi Vee Φ) ≤ (1 + Cq) * R ^ 2 := by linarith
    refine hvle.trans ((mul_le_mul_of_nonneg_left hq'' hCv).trans ?_)
    rw [← mul_assoc]
    apply hscaled
    dsimp [B]
    linarith [le_max_right Br 0]
  have hrm : normHsSq 2 r ≤ B * R ^ 2 := by
    apply ((hBr t ht).2.trans (le_max_left Br 0)).trans
    refine (le_mul_of_one_le_right (le_max_right Br 0) hR2).trans (hscaled _ ?_)
    dsimp [B]
    nlinarith [mul_nonneg hCv (by linarith : 0 ≤ 1 + Cq)]
  have hjL : normL2Sq j ≤ B * R ^ 2 :=
    (nx_normL2Sq_le_H1 hjm).trans (hjle.trans ((mul_le_mul_of_nonneg_left hnR hCj).trans
      (hscaled _ (by dsimp [B]; linarith [le_max_right Br 0]))))
  have hsr : normHsSq 2 (V - r) ≤ 4 * B * R ^ 2 := by
    linarith [du_normHsSq_sub_le hVm hrv]
  have hu : normHsSq 2 W ≤ 8 * B * R ^ 2 + 2 * normHsSq 2 j := by
    linarith [du_normHsSq_sub_le hsub hj]
  have hA : 9 * B ≤ 12 * B + 32 * C ^ 2 + 2 := by nlinarith [sq_nonneg C]
  have hA' := mul_le_mul_of_nonneg_right hA (sq_nonneg R)
  refine ⟨?_, ?_, ?_⟩
  · have hl := (nx_normL2Sq_three hVm.memL2 hrv.memL2 hj.memL2).2
    change normL2Sq (V - r - j) ≤ _
    linarith [(nx_normL2Sq_le_H2 hVm).trans hvm, (nx_normL2Sq_le_H2 hrv).trans hrm]
  · have hh : 2 ≤ 12 * B + 32 * C ^ 2 + 2 := by nlinarith [sq_nonneg C]
    nlinarith only [hu, hA', mul_nonneg (by linarith : 0 ≤ B) (sq_nonneg R),
      mul_le_mul_of_nonneg_right hh (nx_normHsSq_nonneg 2 j)]
  · have hh := (abs_le.mp (hrate M W Φ fermionic hM hWr hWm h2 hs)).2
    rw [← paper_aux_current_eq (N := N) M (divCurrent Φ) hWr] at hh
    have hd := nx_A11_le (N := N) M hsub hj (isReal_divCurrent Φ) hband
    have hwt := spectral_bracket_sum_le M h12
    have hfac := mul_le_mul_of_nonneg_left hwt (mul_nonneg hC (Real.sqrt_nonneg (normHsSq 2 W)))
    have hfac' : 4 * normH12Sq Φ ≤ 4 * R := by dsimp [R]; linarith
    have hh' := mul_le_mul_of_nonneg_left hfac' (mul_nonneg hC (Real.sqrt_nonneg (normHsSq 2 W)))
    have hy := sq_nonneg (√(normHsSq 2 (V-r)) - √(normHsSq 2 j) / 2)
    have hu' := sq_nonneg (√(normHsSq 2 W) - 16 * C * R)
    have hs1 := Real.sq_sqrt (nx_normHsSq_nonneg 2 (V-r))
    have hs2 := Real.sq_sqrt (nx_normHsSq_nonneg 2 j)
    have hs3 := Real.sq_sqrt (nx_normHsSq_nonneg 2 W)
    change (N : ℝ) * (nxA11 N M W j).im ≤ _ at hd
    change rgD Vee K M W Φ + normHsSq 2 j / 2 ≤ _
    nlinarith only [hh, hd, hfac, hh', hy, hu', hs1, hs2, hs3, hsr, hu,
      mul_nonneg (by linarith : 0 ≤ B) (sq_nonneg R), sq_nonneg R]

end DFT.Continuum.Torus.TimeDependent.Density
