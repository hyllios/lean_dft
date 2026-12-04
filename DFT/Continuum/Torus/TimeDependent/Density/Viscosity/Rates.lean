/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Literal.Differences

/-!
# Positive viscosity in the uniform spectral energy rates

## Main results

* `viscosity_spectral_rates` controls both potential norms and the true
  energy production with half the viscosity-weighted current as dissipation.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Complex
open scoped ComplexConjugate
variable {D N : ℕ}

private theorem sq_smul (s : ℕ) (ν : ℝ) (f : Fn D) :
    normHsSq s (ν • f) = ν^2 * normHsSq s f := by
  simp only [normHsSq, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← tsum_mul_left]
  exact tsum_congr fun _ => by ring

private theorem l2_smul (ν : ℝ) (f : Fn D) : normL2Sq (ν • f) = ν^2 * normL2Sq f := by
  simp only [normL2Sq, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, tsum_mul_left]

private theorem real_smul {f : Fn D} (hf : IsReal f) (ν : ℝ) : IsReal (ν • f) := by
  intro q
  simp only [Pi.smul_apply, Complex.real_smul, hf q, map_mul, Complex.conj_ofReal]

private theorem scaled_A11 (ν M : ℝ) (f j : Fn D) :
    nxA11 N M (ν • f) j = (ν : ℂ) * nxA11 N M f j := by
  simp only [nxA11, ← tsum_mul_left, Pi.smul_apply, Complex.real_smul]
  exact tsum_congr fun _ => by ring

private theorem young_current {a j u R C : ℝ} (ha : 0 ≤ a) (hj : 0 ≤ j) (hu : 0 ≤ u)
    (hub : u ≤ 2 * a + 2 * j) :
    -j + √a * √j + C * √u * (3 * R) + j/2 ≤ 2*a + 18*C^2*R^2 := by
  nlinarith only [sq_nonneg (√a - √j/2), sq_nonneg (√u - 12*C*R),
    Real.sq_sqrt ha, Real.sq_sqrt hj, Real.sq_sqrt hu, hub, ha]

variable [NeZero N] {fermionic : Bool} {Vee : Fn D} {Ψ₀ : Wf N D}
variable {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

/-- The current completion of the square gives cutoff-independent estimates
for the actual ν-feedback and the projected Hamiltonian energy rate. -/
theorem viscosity_spectral_rates (hD : D ≤ 3) (hv : VeeAssumption Vee)
    (data : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {ν : ℝ} (hν : 0 < ν)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ A ≥ 1, ∀ t ∈ Icc 0 T, ∀ M > (0 : ℝ), ∀ Φ : Wf N D,
      MemHsN 2 Φ → MemH12 Φ → IsSymm fermionic Φ → MemHs 2 (divCurrent Φ) →
      (∀ q, divCurrent Φ q ≠ 0 → rgB M q = kSq q) →
      let W := nxV Vee ρ ρ'' t Φ + ν • (-divCurrent Φ - ρ' t)
      let R := 1 + normH12Sq Φ
      let J := ν * normHsSq 2 (divCurrent Φ)
      normL2Sq W ≤ A * R ^ 2 ∧ normHsSq 2 W ≤ A * (R ^ 2 + J) ∧
        rgD Vee K M W Φ + J / 2 ≤ A * R ^ 2 := by
  obtain ⟨C, hC, hsplit⟩ := paper_aux_rgD_split (N := N) hD hv hK
  obtain ⟨Cv, hCv, hvb⟩ := paper_aux_V_bound hD hv data
  obtain ⟨Cj, hCj, hjb⟩ := du_divCurrent_bound (N := N) hD
  obtain ⟨Br, hBr⟩ := data.mem_D.2.2.1.bdd
  let B := 2 * (ν⁻¹^2 * Cv) + 2 * max Br 0
  let A := 1 + 2*ν^2*(B+Cj) + 2*ν + ν*(2*B+18*C^2)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hB₁ : 0 ≤ 2*ν^2*(B+Cj) := by positivity
  have hB₂ : 0 ≤ ν*(2*B+18*C^2) := by positivity
  have hA : 1 ≤ A := by dsimp only [A]; linarith
  refine ⟨A, hA, ?_⟩
  intro t ht M hM Φ h2 h12 hsym hd hband
  let V := nxV Vee ρ ρ'' t Φ
  let r := ρ' t
  let j := divCurrent Φ
  let Z := ν⁻¹ • V - r
  let Y := Z - j
  let W := ν • Y
  let R := 1 + normH12Sq Φ
  have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have he : V + ν • (-j - r) = W := by
    funext q
    simp only [W, Y, Z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply,
      Complex.real_smul, Complex.ofReal_inv]
    field_simp
    ring
  change normL2Sq (V + ν • (-j - r)) ≤ _ ∧ normHsSq 2 (V + ν • (-j - r)) ≤ _ ∧
    rgD Vee K M (V + ν • (-j - r)) Φ + ν * normHsSq 2 j / 2 ≤ _
  rw [he]
  obtain ⟨_, _, hQ⟩ := nx_qPsi_bound (N := N) hD hv
  obtain ⟨_, _, hV⟩ := data.nx_V_spec (Vee := Vee) hD
  obtain ⟨hreal, hspec, _⟩ := hV t ht Φ h12 (hQ _ h12).1 (paper_aux_isReal_qPsi hD hv h12)
  have hr : MemHs 2 r := (hBr t ht).1
  have hz : MemHs 2 Z := (hspec.1.smul ν⁻¹).sub hr
  have hy : MemHs 2 Y := hz.sub hd
  have hys : IsReal W := real_smul (((real_smul hreal ν⁻¹).sub
    (InD.isReal_deriv data.T_pos data.mem_D data.real t ht).1).sub (isReal_divCurrent Φ)) ν
  have hn := du_normH12Sq_nonneg Φ
  have hR : 1 ≤ R := by dsimp only [R]; linarith
  have hR2 := one_le_pow₀ hR (n := 2)
  have hzb : normHsSq 2 Z ≤ B * R^2 := by
    have hv' := mul_le_mul_of_nonneg_left (hvb t ht Φ h12 V hspec) (sq_nonneg ν⁻¹)
    have hr' := ((hBr t ht).2.trans (le_max_left Br 0)).trans
      (le_mul_of_one_le_right (le_max_right Br 0) hR2)
    have hh := du_normHsSq_sub_le (hspec.1.smul ν⁻¹) hr
    rw [sq_smul] at hh
    dsimp only [B, Z, R, V, r] at *
    nlinarith only [hh, hv', hr']
  have hyb := du_normHsSq_sub_le hz hd
  change normHsSq 2 Y ≤ 2 * normHsSq 2 Z + 2 * normHsSq 2 j at hyb
  have hjb' : normL2Sq j ≤ Cj * R^2 := by
    obtain ⟨hm, hb⟩ := hjb Φ h12
    exact (nx_normL2Sq_le_H1 hm).trans (hb.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hn (by dsimp [R]; linarith) 2) hCj))
  have hA1 : 2*ν^2*(B+Cj) ≤ A := by dsimp only [A]; linarith
  have hA2 : 2*ν ≤ A := by dsimp only [A]; linarith
  have hA3 : ν*(2*B+18*C^2) ≤ A := by dsimp only [A]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [show W = ν • Y from rfl, l2_smul]
    have hh := nx_normL2Sq_sub_le2 hz.memL2 hd.memL2
    change normL2Sq Y ≤ _ at hh
    apply le_trans _ (mul_le_mul_of_nonneg_right hA1 (sq_nonneg R))
    have hh' : normL2Sq Y ≤ 2*(B+Cj)*R^2 := by
      nlinarith only [hh, (nx_normL2Sq_le_H2 hz).trans hzb, hjb']
    exact (mul_le_mul_of_nonneg_left hh' (sq_nonneg ν)).trans_eq (by ring)
  · rw [show W = ν • Y from rfl, sq_smul]
    change _ ≤ A*(R^2+ν*normHsSq 2 j)
    have ht := mul_le_mul_of_nonneg_left (by linarith [hyb, hzb] :
      normHsSq 2 Y ≤ 2*B*R^2+2*normHsSq 2 j) (sq_nonneg ν)
    have hA1' : 2*ν^2*B ≤ A := by nlinarith [mul_nonneg (sq_nonneg ν) hCj]
    nlinarith only [ht, mul_le_mul_of_nonneg_right hA1' (sq_nonneg R),
      mul_le_mul_of_nonneg_right hA2 (mul_nonneg hν.le (nx_normHsSq_nonneg 2 j))]
  · have hh := (abs_le.mp (hsplit M W Φ fermionic hM.le hys (hy.smul ν) h2 hsym)).2
    have hX := du_totNormSq_le h12
    have hE := rg_rgEbar_le_H12 M (ne_memHsN_one h2).1 h12
    have hX0 : 0 ≤ totNormSq 2 (fun p => ‖Φ p‖) :=
      tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg _ _) (sq_nonneg _)
    have hE0 := rg_rgEbar_nonneg M Φ
    have hprod : √(totNormSq 2 (fun p => ‖Φ p‖)) * √(rgEbar M Φ) + rgEbar M Φ ≤ 3*R := by
      dsimp only [R]
      nlinarith [sq_nonneg (√(totNormSq 2 (fun p => ‖Φ p‖)) - √(rgEbar M Φ)),
        Real.sq_sqrt hX0, Real.sq_sqrt hE0]
    have hP := mul_le_mul_of_nonneg_left hprod (mul_nonneg hC (Real.sqrt_nonneg (normHsSq 2 W)))
    have hcurr := nx_A11_le (N := N) M hz hd (isReal_divCurrent Φ) hband
    change (N : ℝ) * (nxA11 N M Y j).im ≤ _ at hcurr
    have hyoung := young_current (nx_normHsSq_nonneg 2 Z) (nx_normHsSq_nonneg 2 j)
      (nx_normHsSq_nonneg 2 Y) hyb (R := R) (C := C)
    change rgD Vee K M W Φ - N * (nxA11 N M W j).im ≤
      C * √(normHsSq 2 W) * (√(totNormSq 2 (fun p => ‖Φ p‖)) * √(rgEbar M Φ) + rgEbar M Φ) at hh
    have hcomb := hh.trans hP
    rw [show W = ν • Y from rfl, scaled_A11, Complex.im_ofReal_mul, sq_smul,
      Real.sqrt_mul (sq_nonneg ν), Real.sqrt_sq hν.le] at hcomb
    apply le_trans _ (mul_le_mul_of_nonneg_right hA3 (sq_nonneg R))
    nlinarith only [hcomb, mul_le_mul_of_nonneg_left hcurr hν.le,
      mul_le_mul_of_nonneg_left hyoung hν.le, mul_le_mul_of_nonneg_left hzb hν.le]

end DFT.Continuum.Torus.TimeDependent.Density
