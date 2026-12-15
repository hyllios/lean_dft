/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.ThomasFermi.Potential

/-!
# Finite Coulomb energy and convexity

Uniform control of the field gives finiteness. The Gaussian resolution
of the Coulomb kernel writes the quadratic form as a sum of squares.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

open QM.ManyBody.LiebOxford

variable {ρ σ : X → ℝ}

/-- Repulsive Coulomb potential created by a density. -/
def field (ρ : X → ℝ) (y : X) := ∫ x, point (x - y) * ρ x

/-- Two-density Coulomb integrand. -/
def pair (ρ σ : X → ℝ) (p : X × X) := point (p.1 - p.2) * ρ p.1 * σ p.2

/-- Bilinear Coulomb integral. The energy includes a further factor of one half. -/
def coul (ρ σ : X → ℝ) := ∫ p, pair ρ σ p ∂volume.prod volume

theorem Trial.field_meas (h : Trial ρ) : Measurable (field ρ) :=
  (StronglyMeasurable.integral_prod_right' (f := fun p : X × X => point (p.2 - p.1) * ρ p.2)
    (by have := h.meas; unfold point; fun_prop)).measurable

theorem Trial.field_nn (h : Trial ρ) (y : X) : 0 ≤ field ρ y :=
  integral_nonneg fun x => mul_nonneg ((unit_charge y).nn x) (h.nn x)

theorem Trial.field_bdd (h : Trial ρ) : ∃ C : ℝ, ∀ y, field ρ y ≤ C := by
  refine ⟨(∫ x, power (ρ x)) + (∫ x, ρ x) + (∫ x, core 1 1 x), fun y => ?_⟩
  have hw : Integrable fun x => core 1 1 (x - y) :=
    (measurePreserving_sub_right volume y).integrable_comp_of_integrable (core_int one_pos 1)
  have he := integral_mono ((unit_charge y).attraction h) ((h.kin.add h.mass).add hw)
    fun x => by
      simpa only [one_mul, Pi.add_apply] using core_bound one_pos one_pos (x - y) (h.nn x)
  simp only [Pi.add_apply] at he
  rw [integral_add (f := fun x => power (ρ x) + ρ x) (h.kin.add h.mass) hw,
    integral_add h.kin h.mass, integral_sub_right_eq_self (core 1 1)] at he
  exact he

theorem pair_nn (h : Trial ρ) (k : Trial σ) (p : X × X) : 0 ≤ pair ρ σ p :=
  mul_nonneg (mul_nonneg ((unit_charge _).nn _) (h.nn _)) (k.nn _)

theorem field_int (h : Trial ρ) (k : Trial σ) : Integrable fun y => field ρ y * σ y := by
  obtain ⟨C, hC⟩ := h.field_bdd
  exact (k.mass.const_mul C).mono_nonneg (h.field_meas.mul k.meas).aestronglyMeasurable
    (.of_forall fun y => mul_nonneg (h.field_nn _) (k.nn _))
    (.of_forall fun y => mul_le_mul_of_nonneg_right (hC y) (k.nn y))

theorem pair_int (h : Trial ρ) (k : Trial σ) :
    Integrable (pair ρ σ) (volume.prod volume) := by
  have hm : Measurable (pair ρ σ) := by
    have := h.meas
    have := k.meas
    unfold pair point
    fun_prop
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨.of_forall fun y =>
    ((unit_charge y).attraction h).mul_const (σ y), ?_⟩
  simp_rw [fun x y => Real.norm_of_nonneg (pair_nn h k (x, y))]
  unfold pair
  simp_rw [integral_mul_const]
  exact field_int h k

theorem coul_field (h : Trial ρ) (k : Trial σ) : coul ρ σ = ∫ y, field ρ y * σ y := by
  rw [coul, integral_prod_symm _ (pair_int h k)]
  simp only [pair, integral_mul_const, field]

theorem coul_symm (ρ σ : X → ℝ) : coul ρ σ = coul σ ρ := by
  unfold coul
  rw [← integral_prod_swap (pair ρ σ)]
  exact integral_congr_ae (.of_forall fun p => by simp [pair, point, norm_sub_rev p.2]; ring)

theorem coul_nonneg (h : Trial ρ) (k : Trial σ) : 0 ≤ coul ρ σ :=
  integral_nonneg (pair_nn h k)

private theorem resolve_energy (h : Trial ρ) :
    ENNReal.ofReal (coul ρ ρ) =
      ∫⁻ u, ENNReal.ofReal (4 * u.1 ^ 3 * mean ρ u ^ 2) ∂probes := by
  rw [← direct_decomposition h.nn h.mass h.meas, coul,
    ofReal_integral_eq_lintegral_ofReal (pair_int h h) (.of_forall (pair_nn h h))]
  refine lintegral_congr_ae (.of_forall fun p => ?_)
  apply congrArg ENNReal.ofReal
  unfold pair point
  ring

private theorem mean_avg (h : Trial ρ) (k : Trial σ) (u : Param) :
    mean (avg ρ σ) u = (mean ρ u + mean σ u) / 2 := by
  simp only [mean, avg, ← mul_div_assoc, mul_add, integral_div,
    integral_add (integrable_mean h.mass u) (integrable_mean k.mass u)]

theorem coul_avg (h : Trial ρ) (k : Trial σ) :
    coul (avg ρ σ) (avg ρ σ) ≤ (coul ρ ρ + coul σ σ) / 2 := by
  have hm : Measurable (mean ρ) :=
    (StronglyMeasurable.integral_prod_right' (f := fun p : Param × X =>
      g p.1.1 p.1.2 p.2 * ρ p.2) (by have := h.meas; unfold g; fun_prop)).measurable
  have hn := coul_nonneg h h
  have hn' := coul_nonneg k k
  rw [le_div_iff₀ (by norm_num), mul_comm]
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hn hn')).mp
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_add hn hn',
    resolve_energy (h.average k), resolve_energy h, resolve_energy k,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [positive_scale] with u hu
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mean_avg h k]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  linarith only [mul_nonneg (pow_nonneg hu.le 3) (sq_nonneg (mean ρ u - mean σ u))]

end
end DFT.Continuum.ThomasFermi
