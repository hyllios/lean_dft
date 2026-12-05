/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.Galerkin.Ritz

/-!
# Quadratic error of the lowest Ritz energy

## Main results

* `ground_ritz_error` bounds the energy error by the spectral spread times the squared
  Hilbert-space distance of a normalized ground eigenvector from the trial space.
-/

namespace QM.Finite.Galerkin

open Module
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {H : E →ₗ[ℂ] E}

private lemma shifted_energy (H : E →ₗ[ℂ] E) (e₀ : ℝ) (x : E) :
    energy (H - (e₀ : ℂ) • LinearMap.id) x = energy H x - e₀ * ‖x‖ ^ 2 := by
  change (inner ℂ x (H x - (e₀ : ℂ) • x)).re = _
  have hnorm : (inner ℂ x x).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, hnorm]
  rfl

/-- Subtracting a multiple of an eigenvector leaves the quadratic form of
the shifted Hamiltonian unchanged. -/
private lemma remove_eigenvector (hH : H.IsSymmetric) {ψ : E} {e₀ : ℝ}
    (hψ : H ψ = (e₀ : ℂ) • ψ) (x : E) (s : ℝ) :
    let z := x - (s : ℂ) • ψ
    energy H z - e₀ * ‖z‖ ^ 2 = energy H x - e₀ * ‖x‖ ^ 2 := by
  let S := H - (e₀ : ℂ) • LinearMap.id
  have hs : S.IsSymmetric := hH.sub (LinearMap.IsSymmetric.smul (by simp) .id)
  have hz : S ψ = 0 := by simp [S, hψ]
  have ho : inner ℂ ψ (S x) = 0 := by rw [← hs, hz, inner_zero_left]
  dsimp only
  rw [← shifted_energy, ← shifted_energy]
  change (inner ℂ (x - (s : ℂ) • ψ) (S (x - (s : ℂ) • ψ))).re = _
  rw [map_sub, map_smul, hz, smul_zero, sub_zero, inner_sub_left, inner_smul_left, ho]
  simp [energy, S]

variable [FiniteDimensional ℂ E]

/-- Lowest Ritz energy error for every nonzero trial space, with the full spectral
spread as the explicit constant. Ground-state degeneracy is allowed. -/
theorem ground_ritz_error [Nontrivial E] (hH : H.IsSymmetric) (V : Submodule ℂ E)
    [Nontrivial V] (ψ : E) (hunit : ‖ψ‖ = 1) (hψ : H ψ = (lowest hH : ℂ) • ψ) :
    let θ := lowest (compression_symmetric hH V)
    0 ≤ θ - lowest hH ∧
      θ - lowest hH ≤ (highest hH - lowest hH) * (Metric.infDist ψ (V : Set E)) ^ 2 := by
  let hC := compression_symmetric hH V
  let θ := lowest hC
  change 0 ≤ θ - lowest hH ∧ _
  refine ⟨sub_nonneg.mpr (level_le_ritz hH V ⟨0, Module.finrank_pos⟩), ?_⟩
  let p := V.orthogonalProjectionOnto ψ
  let t := ‖p‖ ^ 2
  have ht : 0 ≤ t := sq_nonneg _
  have dist : (Metric.infDist ψ (V : Set E)) ^ 2 = 1 - t := by
    have hh := V.norm_sq_eq_add_norm_sq_starProjection ψ
    rw [V.starProjection_orthogonal_val, hunit, one_pow, ← dist_eq_norm,
      V.dist_starProjection_eq_infDist] at hh
    change 1 = t + _ at hh
    linarith
  rw [dist]
  have upper (x : E) := energy_le_of_support hH x (highest hH)
    (fun i _ => level_le_highest hH i)
  by_cases ht0 : t = 0
  · let i : Fin (finrank ℂ V) := ⟨0, Module.finrank_pos⟩
    let v := eigenbasis hC i
    have hv : ‖v‖ = 1 := (eigenbasis hC).orthonormal.1 i
    have he := upper (v : E)
    rw [← energy_compression V v] at he
    change energy (compression H V) v ≤ highest hH * ‖v‖ ^ 2 at he
    have hvE : energy (compression H V) v = θ := by
      unfold energy
      rw [show compression H V v = (θ : ℂ) • v from H_eigenbasis hC i,
        inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
      simp
    rw [hvE, hv] at he
    simp only [ht0, sub_zero, mul_one]
    linarith
  · have htrial := le_energy_of_support hC p θ (fun i _ => lowest_le_level hC i)
    rw [energy_compression] at htrial
    let z := (p : E) - (t : ℂ) • ψ
    have hp : (inner ℂ (p : E) ψ).re = t := V.re_inner_starProjection_eq_normSq ψ
    have hn : ‖z‖ ^ 2 = t - t ^ 2 := by
      rw [show z = (p : E) - (t : ℂ) • ψ from rfl, norm_sub_sq (𝕜 := ℂ),
        inner_smul_right, norm_smul, hunit, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht]
      change t - 2 * ((t : ℂ) * inner ℂ (p : E) ψ).re + t ^ 2 = _
      rw [Complex.re_ofReal_mul, hp]
      ring
    have hz := remove_eigenvector hH hψ (p : E) t
    change energy H z - lowest hH * ‖z‖ ^ 2 = energy H (p : E) - lowest hH * t at hz
    have hmax := upper z
    rw [hn] at hz hmax
    change θ * t ≤ energy H (p : E) at htrial
    apply le_of_mul_le_mul_right (a := t) ?_ (lt_of_le_of_ne ht (Ne.symm ht0))
    nlinarith only [hz, hmax, htrial]

end QM.Finite.Galerkin
