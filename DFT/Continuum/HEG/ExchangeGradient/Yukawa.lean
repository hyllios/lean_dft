/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Weak-screening limit of the Yukawa exchange gradient coefficient

For the homogeneous electron gas with Fermi wave number one, the long-wavelength
expansion at fixed Yukawa screening parameter `a > 0` gives the closed form
`yukawaCoefficient` (four times Eq. (13) of Kleinman and Lee, Phys. Rev. B 37, 4634).

## Main results

* `tendsto_yukawaCoefficient` gives the limit `7 / 81` of this formula as screening vanishes.
-/

public section

open Filter Topology

namespace DFT.Continuum.HEG.ExchangeGradient

/-- The explicit long-wavelength exchange gradient coefficient at screening ratio `a = κ/k_F`. -/
@[expose] noncomputable def yukawaCoefficient (a : ℝ) : ℝ :=
  2 / 27 * (2 - 3 * a ^ 2 / 4 * Real.log (1 + 4 / a ^ 2) -
    (40 - 6 * a ^ 2 - 3 * a ^ 4) / (3 * (4 + a ^ 2) ^ 2))

/-- In Sham's order of limits, the explicit Yukawa coefficient tends to `7 / 81`. -/
theorem tendsto_yukawaCoefficient : Tendsto yukawaCoefficient (𝓝[>] 0) (𝓝 (7 / 81)) := by
  -- Splitting the logarithm isolates x log x, which is continuous at zero.
  let f (a : ℝ) := 2 / 27 * (2 - 3 / 4 *
    (a ^ 2 * Real.log (a ^ 2 + 4) - a ^ 2 * Real.log (a ^ 2)) -
    (40 - 6 * a ^ 2 - 3 * a ^ 4) / (3 * (4 + a ^ 2) ^ 2))
  have hf : ContinuousAt f 0 := by
    have hlog : ContinuousAt (fun a : ℝ ↦ a ^ 2 * Real.log (a ^ 2)) 0 :=
      (Real.continuous_mul_log.comp (continuous_id.pow 2)).continuousAt
    dsimp [f]
    fun_prop (disch := norm_num)
  have hzero : f 0 = 7 / 81 := by norm_num [f]
  rw [← hzero]
  apply hf.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  have hsq : a ^ 2 ≠ 0 := pow_ne_zero _ ha.ne'
  have hratio : 1 + 4 / a ^ 2 = (a ^ 2 + 4) / a ^ 2 := by field_simp
  simp only [f, yukawaCoefficient, hratio, Real.log_div (by positivity : a ^ 2 + 4 ≠ 0) hsq]
  ring

end DFT.Continuum.HEG.ExchangeGradient
