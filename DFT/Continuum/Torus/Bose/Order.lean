/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Slope

/-!
# Strict supporting inequality for the Bose pressure

## Main results

* `strict_support` rules out any two distinct potentials giving the same
  depletion, including potentials differing by a constant.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open Set Real Filter Topology ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState Thermal QM.ManyBody.BoseMode

variable {v w : RingDual} {s : RingSpectrum free v} {u : RingSpectrum free w} {β : ℝ}

lemma heat_support (s : RingSpectrum free v) (u : RingSpectrum free w) (hb : 0 < β) :
    s.partition β * exp (-β * (w - v) (s.gibbs_ensemble hb).density) ≤ u.partition β := by
  let Γ := s.gibbs_ensemble hb
  have eq : ensembleFreeEnergy free β Γ + w Γ.density =
      ensembleFreeEnergy free β Γ + v Γ.density + (w - v) Γ.density := by
    rw [sub_apply]
    ring
  have h := trial_le u hb Γ
  rw [eq, mul_add, exp_add, trial_eq s hb] at h
  exact h

private lemma strict_heat (s : RingSpectrum free v) (u : RingSpectrum free w)
    (hb : 0 < β) (hne : w ≠ v) :
    s.partition β / β - s.partition β * (w - v) (s.gibbs_ensemble hb).density <
      u.partition β / β := by
  let Γ := s.gibbs_ensemble hb
  let x := (w - v) Γ.density
  have hs : s.partition β * exp (-β * x) ≤ u.partition β := heat_support s u hb
  have hz := s.partition_pos hb
  have strict : s.partition β * (-β * x + 1) < u.partition β := by
    by_cases hx : x = 0
    · rw [hx, mul_zero, exp_zero, mul_one] at hs
      rw [hx, mul_zero, zero_add, mul_one]
      refine hs.lt_of_ne fun eq ↦ hne ?_
      have same : s.gibbs β = u.gibbs β := by
        rw [← s.gibbs_operator hb]
        apply u.gibbs_unique hb
        change ensembleFreeEnergy free β Γ + w Γ.density = _
        rw [← eq, ← s.gibbs_helmholtz hb]
        change w Γ.density - v Γ.density = 0 at hx
        rw [sub_eq_zero.mp hx]
      obtain ⟨c, hc⟩ := s.gauge_of_same_gibbs u hb same
      change (w - v) Γ.density = 0 at hx
      rw [hc, smul_apply, Γ.density_mass] at hx
      simp only [smul_eq_mul, zero_add, Nat.cast_one, mul_one] at hx
      exact sub_eq_zero.mp (hc.trans (by rw [hx, zero_smul]))
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left
        (add_one_lt_exp (mul_ne_zero (neg_ne_zero.mpr hb.ne') hx)) hz) hs
  change _ - s.partition β * x < _
  field_simp
  linarith

theorem strict_support (hb : 0 < β) (he : ∀ i, 0 < s.E i) (hu : ∀ j, 0 < u.E j)
    (hne : w ≠ v) :
    pressure s β - 2 * (w - v) (density s β) < pressure u β := by
  have h := (pressure_sum hb he).sub (slope_sum hb he (w - v))
  have g := pressure_sum hb hu
  rw [← h.tsum_eq, ← g.tsum_eq]
  exact h.summable.tsum_lt_tsum (fun n ↦ (strict_heat s u (time_pos hb n) hne).le)
    (strict_heat s u (time_pos hb 0) hne) g.summable

end DFT.Continuum.Torus.Bose
