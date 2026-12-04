/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import ForMathlib.Analysis.Fourier.TorusPrimitive
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.Current

/-!
# Density induced by a prescribed ring current

Integrating the continuity equation determines each Fourier coefficient of the density. In particular the total mass stays fixed.
-/

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent
open DFT.Continuum.Torus.TimeDependent.Density

open Set Filter UnitAddTorus MeasureTheory ForMathlib
variable {N : ℕ} [NeZero N] {fermionic : Bool} {ψ₀ : State N}
  {J n n' n'' : ℝ → Field} {T c : ℝ}

/-- The Fourier coefficient of the density at time t is the initial coefficient minus
the time integral of the corresponding coefficient of the current divergence. -/
theorem Data.density_coeff (hd : Data fermionic ψ₀ J n n' n'' T c)
    {t : ℝ} (ht : t ∈ Icc 0 T) (k : Mom 1) :
    mFourierCoeff (n t) k = mFourierCoeff (n 0) k -
      ∫ s in (0 : ℝ)..t, derivativeSymbol k * mFourierCoeff (J s) k := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hder := hasDerivWithinAt_coeff hd.density_reg.2.1
    (fun u hu => memHs_mono (by decide) (hd.density_reg.1.1 u hu)) k
  have eqn (s : ℝ) (hs : s ∈ Icc 0 T) : derivativeSymbol k * mFourierCoeff (J s) k =
      -mFourierCoeff (n' s) k := by
    have h := (hasWeakDeriv_iff _ _ _).mp
      ((hasWeakDerivMulti_single _ _ _).mp (hd.continuity_eq s hs)) k
    simpa only [derivativeSymbol, ← torusBasis_repr, map_neg, lp.coeFn_neg, Pi.neg_apply]
      using h.symm
  have hc : ContinuousOn (fun u => mFourierCoeff (n' u) k) (Icc 0 T) := fun u hu =>
    (hasDerivWithinAt_coeff hd.density_reg.2.2.2.1
      (fun v hv => memHs_mono (Nat.zero_le _) (hd.density_reg.2.2.1.1 v hv))
      k u hu).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((show ContinuousOn (fun u => mFourierCoeff (n u) k) (Icc 0 T) from
      fun u hu => (hder u hu).continuousWithinAt).mono hsub)
    (fun s hs => (hder s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))) ((hc.mono hsub).intervalIntegrable_of_Icc ht.1)
  have he := intervalIntegral.integral_congr (μ := volume)
    (fun s hs => eqn s (hsub ((uIcc_of_le ht.1) ▸ hs)))
  rw [he, intervalIntegral.integral_neg, hFTC]
  abel

/-- Conservation of the particle number follows from the current data on the periodic ring. -/
theorem Data.mass (hd : Data fermionic ψ₀ J n n' n'' T c) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x, n t x ∂torusMeasure (Fin 1)) = N := by
  have he := hd.density_coeff ht 0
  simp only [derivativeSymbol, Pi.zero_apply, Int.cast_zero, mul_zero, zero_mul,
    intervalIntegral.integral_zero, sub_zero, mFourierCoeff_zero_eq_integral] at he
  rw [he, integral_congr_ae hd.init_density, integral_complex_ofReal, integral_densityFn,
    hd.normalized]
  simp

end DFT.Continuum.Torus.TimeDependent.Current.Ring
