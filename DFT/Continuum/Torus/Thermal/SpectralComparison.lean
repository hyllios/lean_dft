/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.GibbsTrace

/-!
# Peierls' bound for arbitrary orthonormal interacting form states

## Main results

* `RingSpectrum.peierls` compares the Boltzmann factor of a form state with the
  diagonal of the full heat operator in that state.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal.RingSpectrum

open Real ForMathlib DFT.Continuum.Torus.GroundState
open scoped InnerProductSpace

variable {n : ℕ} {W : RingInteraction n} {v : RingDual} (s : RingSpectrum W v)

def formVector (u : UnitFermion n) : fermionSpace n := physicalInclusion n (graphEquiv n u.val)

lemma formVector_norm (u : UnitFermion n) : ‖formVector u‖ = 1 := by
  have H : ‖formVector u‖^2 = 1 := (PiLp.norm_sq_eq_of_L2 _ (physicalState u)).trans u.prop
  nlinarith [norm_nonneg (formVector u)]

private def coeff (u : UnitFermion n) (i : s.Index) := s.basis.repr (formVector u) i

private lemma mass (u : UnitFermion n) : HasSum (fun i => ‖s.coeff u i‖^2) 1 := by
  have H := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) (s.basis.repr (formVector u))
  simpa only [coeff, ENNReal.toReal_ofNat, Real.rpow_two, s.basis.repr.norm_map, formVector_norm,
    one_pow] using H

private lemma finite_moment (u : UnitFermion n) (t : Finset s.Index) :
    ∑ i ∈ t, (s.E i + ringShift W v) * ‖s.coeff u i‖^2 ≤
      internalEnergy W u + v (stateDensity u) + ringShift W v := by
  classical
  let shifted i := s.E i + ringShift W v
  let x := formVector u
  let c := s.coeff u
  let f := ∑ i ∈ t, ((shifted i : ℂ) * c i) • s.basis i
  let y := ∑ i ∈ t, c i • s.basis i
  have Rf : ringResolvent W v f = y := by
    simp only [f, y, map_sum, map_smul, s.inverse, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    change (↑(shifted i) * c i) * (↑(shifted i) : ℂ)⁻¹ = c i
    have nz : (↑(shifted i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (s.shifted_pos i).ne'
    rw [mul_comm (↑(shifted i) : ℂ), mul_assoc, mul_inv_cancel₀ nz, mul_one]
  have inner_y (i) (hi : i ∈ t) : ⟪s.basis i, y⟫_ℂ = c i := by
    simp [y, inner_sum, inner_smul_right, orthonormal_iff_ite.mp s.basis.orthonormal, hi]
  have eval (z : fermionSpace n) (hz : ∀ i ∈ t, ⟪s.basis i,z⟫_ℂ = c i) :
      (⟪f,z⟫_ℂ).re = ∑ i ∈ t, shifted i * ‖c i‖^2 := by
    simp only [f, sum_inner, inner_smul_left, map_mul, Complex.conj_ofReal, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hz i hi, mul_assoc, Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  have H := ringForm_lower_tangent W v u f
  change 2 * (⟪f,x⟫_ℂ).re - (⟪f, ringResolvent W v f⟫_ℂ).re ≤ _ at H
  rw [Rf, eval y inner_y, eval x (fun i _ => (s.basis.repr_apply_apply x i).symm)] at H
  linarith

private lemma moment (u : UnitFermion n) :
    ∃ T : ℝ, HasSum (fun i => (s.E i + ringShift W v) * ‖s.coeff u i‖^2) T ∧
      T ≤ internalEnergy W u + v (stateDensity u) + ringShift W v := by
  let p i := ‖s.coeff u i‖^2
  let shifted i := s.E i + ringShift W v
  have nn i : 0 ≤ shifted i * p i := mul_nonneg (s.shifted_pos i).le (sq_nonneg _)
  have hs := summable_of_sum_le nn (s.finite_moment u)
  exact ⟨_,hs.hasSum,hs.tsum_le_of_sum_le (s.finite_moment u)⟩

private lemma heat_diagonal {β : ℝ} (hβ : 0 < β) (u : UnitFermion n) :
    HasSum (fun i => exp (-β * (s.E i + ringShift W v)) * ‖s.coeff u i‖^2)
      (exp (-β * ringShift W v) * (inner ℂ (formVector u) (s.heatOperator β (formVector u))).re) := by
  have diag := s.basis.traceSeries_diagonal (s.heat_sum hβ) (formVector u)
  apply (diag.mul_left (exp (-β * ringShift W v))).congr_fun
  intro i
  dsimp [coeff]
  rw [mul_add, exp_add, HilbertBasis.repr_apply_apply, norm_inner_symm (s.basis i)]
  ring_nf
  rfl

theorem peierls {β : ℝ} (hβ : 0 < β) (u : UnitFermion n) :
    exp (-β * (internalEnergy W u + v (stateDensity u))) ≤
      (inner ℂ (formVector u) (s.heatOperator β (formVector u))).re := by
  let p i := ‖s.coeff u i‖^2
  let shifted i := s.E i + ringShift W v
  obtain ⟨T,hs,bound⟩ := s.moment u
  have H := exp_neg_mean_le p shifted (fun _ => sq_nonneg _) (fun i => (s.shifted_pos i).le)
    (s.mass u) hβ hs
  rw [(s.heat_diagonal hβ u).tsum_eq] at H
  apply (le_of_mul_le_mul_left (a := exp (-β * ringShift W v)) _ (exp_pos _))
  apply le_trans _ H
  rw [← exp_add]
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left bound hβ.le]

/-- A form vector saturating Peierls' bound only overlaps energy eigenvectors with its own energy. -/
theorem peierls_support {β : ℝ} (hβ : 0 < β) (u : UnitFermion n)
    (he : exp (-β * (internalEnergy W u + v (stateDensity u))) =
      (inner ℂ (formVector u) (s.heatOperator β (formVector u))).re) (i : s.Index)
    (hi : s.basis.repr (formVector u) i ≠ 0) : s.E i = internalEnergy W u + v (stateDensity u) := by
  let Q := internalEnergy W u + v (stateDensity u)
  let d := ringShift W v
  obtain ⟨T,hs,bound⟩ := s.moment u
  have hx : HasSum (fun j => (-β * (s.E j + d)) * ‖s.coeff u j‖^2) (-β * T) := by
    simpa only [mul_assoc, d] using hs.mul_left (-β)
  have he' := s.heat_diagonal hβ u
  rw [← he, ← exp_add] at he'
  have eq : -β * d + -β * Q = -β * (Q + d) := by ring
  change HasSum _ (exp (-β*d + -β*Q)) at he'
  rw [eq] at he'
  have H := exp_tangent_support (fun j => sq_nonneg ‖s.coeff u j‖) (s.mass u) hx
    (mul_le_mul_of_nonpos_left bound (neg_nonpos.mpr hβ.le)) he' i
    (sq_pos_of_pos (norm_pos_iff.mpr hi))
  change -β * (s.E i + d) = -β * (Q + d) at H
  exact add_right_cancel (mul_left_cancel₀ (neg_ne_zero.mpr hβ.ne') H)

end DFT.Continuum.Torus.Thermal.RingSpectrum
