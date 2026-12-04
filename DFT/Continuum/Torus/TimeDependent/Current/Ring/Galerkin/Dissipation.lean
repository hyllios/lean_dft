/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.Feedback
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Rates

/-!
# Dissipation for the coupled ring evolution

In coordinates moving with the uniform drift, the wavefunction evolves by the
scalar Hamiltonian with the multiplier B−div j. The H² current pairing controls
the energy of the trial state and the circulating vector potential. The constants
in the rate bound do not depend on the spectral cutoff.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex Set ForMathlib
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N]

/-- The feedback penalty produces a negative square in the mixed energy derivative
for either exchange symmetry. B is any real regular part of the multiplier. -/
theorem penalty_dissipation {w : Fn 1} (hw : VeeAssumption w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {M : ℝ}, 0 < M → ∀ {B : Fn 1}, IsReal B → MemHs 2 B →
      ∀ {ψ : Wf N 1} {fermionic : Bool}, MemH12 ψ → MemHsN 2 ψ → IsSymm fermionic ψ →
      MemHs 2 (divCurrent ψ) → (∀ k, divCurrent ψ k ≠ 0 → rgB M k = kSq k) →
      rgD w K M (B - divCurrent ψ) ψ + normHsSq 2 (divCurrent ψ) / 2 ≤
        2 * normHsSq 2 B + C * normH12Sq ψ ^ 2 := by
  obtain ⟨C, hC, rate⟩ := paper_lemma_3_8 (N := N) (by decide) hw K
  refine ⟨32*C^2, by positivity, ?_⟩
  intro M hM B hr hB ψ fermionic hψ h2 hs hj hband
  let j := divCurrent ψ
  let U := B - j
  have hU : MemHs 2 U := hB.sub hj
  have rU : IsReal U := hr.sub (isReal_divCurrent ψ)
  have h := (abs_le.mp (rate M U ψ fermionic hM rU hU h2 hs)).2
  rw [← paper_aux_current_eq (N := N) M (divCurrent ψ) rU] at h
  have d := nx_A11_le (N := N) M hB hj (isReal_divCurrent ψ) hband
  change (N : ℝ) * (nxA11 N M U j).im ≤ _ at d
  have z := mul_le_mul_of_nonneg_left (spectral_bracket_sum_le M hψ)
    (mul_nonneg hC (Real.sqrt_nonneg (normHsSq 2 U)))
  have dB := sq_nonneg (√(normHsSq 2 B) - √(normHsSq 2 j) / 2)
  have eU := sq_nonneg (√(normHsSq 2 U) - 16 * C * normH12Sq ψ)
  have hUle : normHsSq 2 U ≤ 2 * normHsSq 2 B + 2 * normHsSq 2 j := du_normHsSq_sub_le hB hj
  change rgD w K M U ψ + normHsSq 2 j / 2 ≤ _
  nlinarith only [h, d, z, dB, eU, hUle, Real.sq_sqrt (nx_normHsSq_nonneg 2 B),
    Real.sq_sqrt (nx_normHsSq_nonneg 2 j), Real.sq_sqrt (nx_normHsSq_nonneg 2 U),
    nx_normHsSq_nonneg 2 B]

/-- The rate of the mixed energy plus a² retains half the current dissipation.
This is the cutoff-independent differential inequality in Appendix A.2. -/
theorem coupled_rate_bound {w : Fn 1} (hw : VeeAssumption w) (K : ℝ)
    {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C ≥ 0, ∀ n J Jt : Fn 1, MemHs 4 n → normHsSq 4 n ≤ B →
      MemHs 3 J → normHsSq 3 J ≤ B → MemHs 1 Jt → normHsSq 1 Jt ≤ B →
      IsReal n → IsReal J → IsReal Jt → (∀ x, c ≤ (pointValue n x).re) →
      ∀ (a : ℝ) {ψ : Wf N 1} {fermionic : Bool}, MemH12 ψ → MemHsN 2 ψ → IsSymm fermionic ψ →
      MemHs 2 (divCurrent ψ) → ∀ {M : ℝ}, 0 < M →
      (∀ k, divCurrent ψ k ≠ 0 → rgB M k = kSq k) →
      let U := penaltyBase n J Jt w a ψ - divCurrent ψ
      rgD w K M U ψ + 2*a*uniformRate n J Jt w a ψ + normHsSq 2 (divCurrent ψ)/2 ≤
        C * (1 + normH12Sq ψ + a^2)^2 := by
  obtain ⟨L, hL, fields⟩ := feedback_energy_bound (N := N) hw hB hc
  obtain ⟨D, hD, diss⟩ := penalty_dissipation (N := N) hw K
  refine ⟨2*L + D + 1, by positivity, ?_⟩
  intro n J Jt hn bn hj bj ht bt rn rj rt pos a ψ fermionic hm h2 hs hdiv M hM hband
  obtain ⟨_, hb, e⟩ := fields n J Jt hn bn hj bj ht bt pos a ψ hm
  have rbase := penaltyBase_real hw hc pos hn hj ht rn rj rt a hm
  have h := diss hM rbase hb hm h2 hs hdiv hband
  let Y := 1 + normH12Sq ψ + a^2
  have en := normH12Sq_nonneg' hm
  have ye : normH12Sq ψ ^ 2 ≤ Y^2 := pow_le_pow_left₀ en
    (by dsimp [Y]; linarith [sq_nonneg a]) _
  have ya : a^2 ≤ Y^2 := by
    have h1 : 1 ≤ Y := by dsimp [Y]; linarith [sq_nonneg a]
    have h2 : a^2 ≤ Y := by dsimp [Y]; linarith
    nlinarith only [h2, mul_nonneg (by linarith : 0 ≤ Y) (sub_nonneg.mpr h1)]
  change _ ≤ _ * Y^2
  change _ + _ + _ ≤ L * Y^2 at e
  nlinarith only [h, e, sq_nonneg (a - uniformRate n J Jt w a ψ), ya,
    mul_le_mul_of_nonneg_left ye hD, nx_normHsSq_nonneg 2 (scalarDrive n J Jt w a ψ),
    sq_nonneg (uniformRate n J Jt w a ψ)]

end DFT.Continuum.Torus.TimeDependent.Current.Ring
