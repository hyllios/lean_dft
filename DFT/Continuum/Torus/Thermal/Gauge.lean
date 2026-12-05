/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.Uniqueness
import DFT.Continuum.Torus.Thermal.FormCore

/-!
# Gauge uniqueness for the interacting Gibbs state

## Main results

* `RingSpectrum.gauge_of_same_density` shows that potentials representing the same
  physical thermal density differ by a constant distribution.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal.RingSpectrum

open Real DFT.Continuum.Torus.GroundState
open scoped InnerProductSpace

variable {n : ℕ} {W : RingInteraction n} {v w : RingDual}
  (s : RingSpectrum W v) (t : RingSpectrum W w)

theorem gibbs_operator {β : ℝ} (hβ : 0 < β) : (s.gibbs_ensemble hβ).operator = s.gibbs β :=
  s.gibbs_unique hβ _ (s.gibbs_helmholtz hβ)

private lemma cross_energy {β : ℝ} (hβ : 0 < β) (he : s.gibbs β = t.gibbs β)
    (i : s.Index) (j : t.Index) (hij : ⟪t.basis j,s.basis i⟫_ℂ ≠ 0) :
    t.E j = s.E i + (log (s.partition β) - log (t.partition β)) / β := by
  have eigen (a : RingSpectrum W v) (k) : a.gibbs β (a.basis k) = (a.probability β k : ℂ) • a.basis k :=
    a.basis.traceSeries_eigen (a.probability_sum hβ).summable k
  have left : t.gibbs β (t.basis j) = (t.probability β j : ℂ) • t.basis j :=
    t.basis.traceSeries_eigen (t.probability_sum hβ).summable j
  have eq : ⟪t.gibbs β (t.basis j),s.basis i⟫_ℂ = ⟪t.basis j,t.gibbs β (s.basis i)⟫_ℂ :=
    (t.gibbs_positive hβ).isSymmetric _ _
  rw [left, ← he, eigen, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at eq
  have pr : t.probability β j = s.probability β i := Complex.ofReal_injective (mul_right_cancel₀ hij eq)
  have prob {v' : RingDual} (b : RingSpectrum W v') (k) :
      log (b.probability β k) = -β * b.E k - log (b.partition β) := by
    rw [probability, log_div (exp_pos _).ne' (b.partition_pos hβ).ne', log_exp]
  have h := congrArg log pr
  rw [prob,prob] at h
  field_simp [hβ.ne']
  linarith

theorem gauge_of_same_gibbs {β : ℝ} (hβ : 0 < β) (he : s.gibbs β = t.gibbs β) :
    ∃ c : ℝ, w - v = c • ringIntegral := by
  let k := (log (s.partition β) - log (t.partition β)) / β
  let r i := s.E i + k + ringShift W w
  have shared i : ringResolvent W w (s.basis i) = (r i : ℂ)⁻¹ • s.basis i := by
    apply t.basis.repr.injective
    ext j
    rw [t.basis.repr_apply_apply, t.basis.repr_apply_apply, inner_smul_right]
    have eq : ⟪t.basis j,ringResolvent W w (s.basis i)⟫_ℂ =
        ⟪ringResolvent W w (t.basis j),s.basis i⟫_ℂ := ((ringResolvent_symmetric W w) _ _).symm
    rw [eq, t.inverse, inner_smul_left, map_inv₀, Complex.conj_ofReal]
    by_cases hz : ⟪t.basis j,s.basis i⟫_ℂ = 0
    · simp [hz]
    · rw [s.cross_energy t hβ he i j hz]
  have pos i : 0 < r i := by
    obtain ⟨j,hj⟩ : ∃ j, ⟪t.basis j,s.basis i⟫_ℂ ≠ 0 := by
      by_contra! h
      have hh : s.basis i = 0 := by
        apply t.basis.repr.injective
        ext j; simp [t.basis.repr_apply_apply, h]
      have := s.basis.orthonormal.1 i; simp [hh] at this
    simpa only [r, k, s.cross_energy t hβ he i j hj] using t.shifted_pos j
  let D := k + ringShift W w - ringShift W v
  have pairing (x z : formGraph n) : shiftedPairing W w x z = shiftedPairing W v x z +
      D * (inner ℂ (physicalInclusion n x) (physicalInclusion n z)).re := by
    apply s.form_core (fun x => shiftedPairing W w x z = shiftedPairing W v x z +
      D * (inner ℂ (physicalInclusion n x) (physicalInclusion n z)).re) _ _ _ _ x
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · simp
    · intro a b ha hb
      simp only [map_add, add_apply, inner_add_left, Complex.add_re]
      linarith
    · intro i c
      rw [pairing_of_inverse_eigen (pos i).ne' (s.inclusion_eigen i) (shared i),
        pairing_of_inverse_eigen (s.shifted_pos i).ne' (s.inclusion_eigen i) (s.inverse i),
        map_smul, s.inclusion_eigen]
      dsimp only [r,D]
      ring
  apply (potential_scalar_iff n (w-v)).mp
  refine ⟨k,fun u => ?_⟩
  have H := pairing (graphEquiv n u.val) (graphEquiv n u.val)
  rw [shiftedPairing_unit, shiftedPairing_unit] at H
  have hu : (inner ℂ (formVector u) (formVector u)).re = 1 := by
    change RCLike.re (inner ℂ (formVector u) (formVector u)) = 1
    rw [← norm_sq_eq_re_inner, formVector_norm, one_pow]
  change _ = _ + D * (inner ℂ (formVector u) (formVector u)).re at H
  rw [hu,mul_one] at H
  change w _ - v _ = _
  dsimp only [D] at H
  linarith

theorem gauge_of_same_density {β : ℝ} (hβ : 0 < β)
    (he : (s.gibbs_ensemble hβ).density = (t.gibbs_ensemble hβ).density) :
    ∃ c : ℝ, w - v = c • ringIntegral := by
  let Γ := s.gibbs_ensemble hβ
  let Δ := t.gibbs_ensemble hβ
  have h₁ := (s.helmholtz_minimum hβ).2 (Set.mem_range_self Δ)
  have h₂ := (t.helmholtz_minimum hβ).2 (Set.mem_range_self Γ)
  have eqv := s.gibbs_helmholtz hβ
  have eqw := t.gibbs_helmholtz hβ
  change Γ.density = Δ.density at he
  change ensembleFreeEnergy W β Γ + v Γ.density = _ at eqv
  change ensembleFreeEnergy W β Δ + w Δ.density = _ at eqw
  change _ ≤ ensembleFreeEnergy W β Δ + v Δ.density at h₁
  change _ ≤ ensembleFreeEnergy W β Γ + w Γ.density at h₂
  rw [he] at h₂ eqv
  apply s.gauge_of_same_gibbs t hβ
  rw [← s.gibbs_operator hβ]
  apply t.gibbs_unique hβ
  rw [he]
  linarith

end DFT.Continuum.Torus.Thermal.RingSpectrum
