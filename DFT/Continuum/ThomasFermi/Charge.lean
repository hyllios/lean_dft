/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.ThomasFermi.Ball

/-!
# Screening at zero chemical potential

The nuclear and electronic charges multiply the same quadratic term
in the ball radius. The kinetic contribution grows at most linearly.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

variable {c N : ℝ} {V ρ σ : X → ℝ}
variable {R : ℝ} {K : ℕ} {Z : Fin K → ℝ} {Y : Fin K → X}

private theorem sublinear {a : ℝ} (ha : 0 ≤ a) (hR : 0 < R) :
    a ^ (2 / 3 : ℝ) ≤ R * a + R⁻¹ ^ 2 := by
  let z := a ^ (1 / 3 : ℝ)
  have hz : 0 ≤ z := Real.rpow_nonneg ha _
  have h2 : a ^ (2 / 3 : ℝ) = z ^ 2 := by
    unfold z
    rw [← Real.rpow_mul_natCast ha]
    norm_num
  have h3 : z ^ 3 = a := by
    unfold z
    rw [← Real.rpow_mul_natCast ha]
    norm_num
  rw [h2]
  rcases le_total z R⁻¹ with h | h
  · exact (pow_le_pow_left₀ hz h 2).trans (le_add_of_nonneg_left (by positivity))
  · have he := mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hR).mp h) (sq_nonneg z)
    rw [← h3]
    linarith only [he, sq_nonneg R⁻¹]

theorem ball_kinetic (h : Trial ρ) (hR : 0 < R) :
    (∫ x, slope (ρ x) * cloud R x) ≤ 5 / 3 * R * ((∫ x, ρ x) + B) := by
  have hi := (cloud_trial R).mass
  have he := integral_mono (slope_int h (cloud_trial R))
    (((h.mass.const_mul R).add (hi.const_mul (R⁻¹ ^ 2))).const_mul (5 / 3)) fun x => by
      simp only [slope, Pi.add_apply]
      by_cases hx : x ∈ ball (0 : X) R
      · rw [cloud, indicator_of_mem hx, mul_one, mul_one]
        exact mul_le_mul_of_nonneg_left (sublinear (h.nn x) hR) (by norm_num)
      · rw [cloud, indicator_of_notMem hx, mul_zero, mul_zero, add_zero]
        have := h.nn x
        positivity
  simp only [Pi.add_apply] at he
  rw [integral_const_mul, integral_add (h.mass.const_mul R) (hi.const_mul _),
    integral_const_mul, integral_const_mul, volume_cloud hR] at he
  refine he.trans_eq ?_
  field_simp

theorem ball_repulsion (h : Trial ρ) (hR : 0 < R) :
    coul ρ (cloud R) ≤ J * R ^ 2 * ∫ x, ρ x := by
  rw [coul_symm, coul_field (cloud_trial R) h, ← integral_const_mul]
  exact integral_mono (field_int (cloud_trial R) h) (h.mass.const_mul _)
    fun x => mul_le_mul_of_nonneg_right (ball_upper hR x) (h.nn x)

/-- First radial moment of the nuclear charges about the chosen origin. -/
def moment (Z : Fin K → ℝ) (Y : Fin K → X) := ∑ k, Z k * ‖Y k‖

theorem ball_attraction (hZ : ∀ k, 0 ≤ Z k) (Y : Fin K → X) (hR : 0 < R) :
    J * (R ^ 2 * (∑ k, Z k) - 2 * R * moment Z Y) ≤
    ∫ x, nuclear Z Y x * cloud R x := by
  simp only [nuclear, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun k _ =>
    ((unit_charge (Y k)).attraction (cloud_trial R)).const_mul (Z k))]
  simp only [integral_const_mul, moment, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun k _ => by
    have hu := mul_le_mul_of_nonneg_left (ball_lower hR (Y k)) (hZ k)
    unfold field at hu
    linarith only [hu]

private theorem linear_bound (hc : 0 < c) (hZ : ∀ k, 0 ≤ Z k)
    (h : Trial ρ) (hs : ∀ᵐ x ∂volume, 0 ≤ gradient c (nuclear Z Y) ρ x) (hR : 0 < R) :
    R * (J * ((∑ k, Z k) - ∫ x, ρ x)) ≤
      c * (5 / 3) * ((∫ x, ρ x) + B) + 2 * J * moment Z Y := by
  have he : 0 ≤ action c (nuclear Z Y) ρ (cloud R) :=
    integral_nonneg_of_ae (hs.mono fun x hx => mul_nonneg hx ((cloud_trial R).nn x))
  rw [action_eq (molecule hZ Y) h (cloud_trial R)] at he
  apply le_of_mul_le_mul_left _ hR
  linarith only [he, ball_repulsion h hR, ball_attraction hZ Y hR,
    mul_le_mul_of_nonneg_left (ball_kinetic h hR) hc.le]

/-- A nonnegative first variation everywhere forces full screening. -/
theorem screened (hc : 0 < c) (hZ : ∀ k, 0 ≤ Z k) (h : Trial ρ)
    (hs : ∀ᵐ x ∂volume, 0 ≤ gradient c (nuclear Z Y) ρ x) :
    (∑ k, Z k) ≤ ∫ x, ρ x := by
  by_contra! hlt
  let d := J * ((∑ k, Z k) - ∫ x, ρ x)
  let A := c * (5 / 3) * ((∫ x, ρ x) + B) + 2 * J * moment Z Y
  have hd : 0 < d := mul_pos J_pos (sub_pos.mpr hlt)
  obtain ⟨R, hR⟩ := exists_gt (max 0 (A / d))
  have hi : A < R * d := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hR)
  exact hi.not_ge (linear_bound hc hZ h hs ((le_max_left _ _).trans_lt hR))

theorem Minimizer.ion (h : Minimizer c (nuclear Z Y) N ρ) (hc : 0 < c)
    (hZ : ∀ k, 0 ≤ Z k) (hN : 0 < N) (hm : (∫ x, ρ x) < ∑ k, Z k) :
    chemical c (nuclear Z Y) N ρ < 0 := by
  have hs := h.stationary hc (molecule hZ Y) hN
  exact lt_of_le_of_ne hs.sign fun he => hm.not_ge
    (screened hc hZ h.toTrial (Y := Y) (he ▸ hs.lower))

theorem Minimizer.saturated (h : Minimizer c (nuclear Z Y) N ρ) (hc : 0 < c)
    (hZ : ∀ k, 0 ≤ Z k) (hN : 0 < N) (hu : N ≤ ∑ k, Z k) :
    ∫ x, ρ x = N := by
  rcases h.bound.eq_or_lt with he | hl
  · exact he
  have hi := h.ion hc hZ hN (hl.trans_le hu)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h.slack hc (molecule hZ Y) hN)).resolve_left hi.ne)

/-- Existence at the prescribed mass, uniqueness up to null sets, and
the Euler equation for ions and neutral molecules. -/
theorem molecular_minimum (hc : 0 < c) (hZ : ∀ k, 0 ≤ Z k) (Y : Fin K → X)
    (hN : 0 < N) (hu : N ≤ ∑ k, Z k) :
    ∃ ρ, Minimizer c (nuclear Z Y) N ρ ∧ (∫ x, ρ x) = N ∧
      (∀ σ, Trial σ → (∫ x, σ x) = N → energy c (nuclear Z Y) ρ ≤ energy c (nuclear Z Y) σ ∧
        (energy c (nuclear Z Y) σ = energy c (nuclear Z Y) ρ → σ =ᵐ[volume] ρ)) ∧
      ∃ μ : ℝ, μ ≤ 0 ∧ (N < ∑ k, Z k → μ < 0) ∧
        ∀ᵐ x ∂volume, ρ x = filling c (nuclear Z Y x - field ρ x + μ) := by
  have hv := molecule hZ Y
  obtain ⟨ρ, h⟩ := relaxed hc hv hN.le
  have hm := h.saturated hc hZ hN hu
  refine ⟨ρ, h, hm, ?_, _, h.nonpos hc hv hN,
    fun hl => h.ion hc hZ hN (hm.trans_lt hl), h.euler hc hv hN⟩
  intro σ k hk
  have hs : Admissible N σ := ⟨k, hk.le⟩
  refine ⟨h.attains.trans_le (hs.lower hc hv), fun he => ?_⟩
  have hσ : Minimizer c (nuclear Z Y) N σ := ⟨hs, he.trans h.attains⟩
  exact hσ.unique h hc hv

end
end DFT.Continuum.ThomasFermi
