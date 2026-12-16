/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.PositiveDensity
import QM.ManyBody.BoseMode

/-!
# Thermal Bose depletion on the unit ring

The one-particle sector of the ring model has two identical spin channels.
We use its spin sum divided by two. The linear source changes the coherent
amplitude, leaving this spectral condition on the depletion unchanged.

## Main results

* `density_series` constructs the per-channel depletion in periodic H¹.
* `density_positive` bounds it below by a positive constant.
* `node_obstruction` rules out a smooth target with positive a.e. depletion.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open Set Real ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState Thermal QM.ManyBody.BoseMode MeasureTheory

/-- One particle, kinetic energy -∂², no interaction. -/
def free : RingInteraction 0 where
  form := 0
  hermitian := ⟨fun x y => by simp⟩
  nonnegative := by simp
  bound := ⟨0, 0, le_rfl, zero_lt_one, le_rfl, by simp⟩

variable {v : RingDual} (s : RingSpectrum free v) {β : ℝ}

private instance periodicComplete : CompleteSpace periodicSpace :=
  ((deltaH ⟨1, by simp⟩ - deltaH ⟨0, by simp⟩).isClosed_ker).isComplete.completeSpace_coe

/-- Per-channel diagonal of the Bose occupation operator. -/
def density (β : ℝ) : periodicSpace :=
  ∑' i, (depletion β (s.E i) / 2) • stateDensity (s.u i)

theorem density_series (hb : 0 < β) (he : ∀ i, 0 < s.E i) :
    HasSum (fun i ↦ (depletion β (s.E i) / 2) • stateDensity (s.u i)) (density s β) := by
  obtain ⟨B, bound⟩ := stateDensity_norm_bound 0
  have kin := (s.gibbs_kinetic hb).mul_left (s.partition β)
  have hz := s.partition_pos hb
  apply Summable.hasSum
  apply (((s.heat_sum hb).add kin).mul_left B).of_norm_bounded_eventually
  filter_upwards [(s.heat_sum hb).tendsto_cofinite_zero.eventually_lt_const
    (show (0 : ℝ) < 1 / 2 by norm_num)] with i hi
  have hd := depletion_den_pos hb (he i)
  have le : depletion β (s.E i) / 2 ≤ exp (-β * s.E i) := by
    rw [neg_mul, exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)] at hi
    rw [neg_mul, exp_neg, depletion, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    field_simp
    norm_num at hi
    linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by unfold depletion; positivity)]
  change _ ≤ B * (exp (-β * s.E i) + s.partition β *
    (s.probability β i * stateKinetic (s.u i)))
  refine (mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (bound (s.u i)) (exp_nonneg _)).trans_eq ?_
  unfold RingSpectrum.probability
  field_simp

theorem density_positive (hb : 0 < β) (he : ∀ i, 0 < s.E i) :
    ∃ c > 0, ∀ t ∈ Icc (0 : ℝ) 1, c ≤ fnE (density s β).val t := by
  obtain ⟨c, hc, h⟩ := s.gibbs_density_positive hb
  have hz := s.partition_pos hb
  refine ⟨s.partition β / 2 * c, by positivity, fun t ht ↦ ?_⟩
  let x : Icc (0 : ℝ) 1 := ⟨t, ht⟩
  refine (mul_le_mul_of_nonneg_left (h t ht) (by positivity : 0 ≤ s.partition β / 2)).trans ?_
  rw [← point_apply x, ← point_apply x]
  refine hasSum_le ?_ (((s.gibbs_ensemble hb).density_series.hasSum.mapL
    (pointPotential x)).mul_left (s.partition β / 2))
    ((density_series s hb he).mapL (pointPotential x))
  intro (i : s.Index)
  simp only [map_smul, smul_eq_mul, ← mul_assoc]
  change s.partition β / 2 * s.probability β i * pointPotential x (stateDensity (s.u i)) ≤ _
  apply mul_le_mul_of_nonneg_right
  · rw [RingSpectrum.probability, show s.partition β / 2 *
        (exp (-β * s.E i) / s.partition β) = exp (-β * s.E i) / 2 by field_simp]
    rw [neg_mul, exp_neg, depletion]
    exact div_le_div_of_nonneg_right ((inv_le_inv₀ (exp_pos _)
      (depletion_den_pos hb (he i))).mpr (by linarith)) (by norm_num)
  · rw [point_apply]
    unfold stateDensity totalDensityRep
    rw [orbitalDensity_eval _ x.prop]
    exact sq_nonneg _

/-- Necessary spectral condition for a scalar potential and a linear source.
The amplitude is unrestricted, even if the corresponding source would be singular. -/
def Fits (β : ℝ) (n : ℝ → ℝ) (φ : ℝ → ℂ) : Prop :=
  ∃ (v : RingDual) (s : RingSpectrum free v), (∀ i, 0 < s.E i) ∧
    (fun t ↦ n t - ‖φ t‖ ^ 2) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fnE (density s β).val

theorem node_obstruction (hb : 0 < β) :
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), 0 < sin (π * t) ^ 2) ∧
    ¬ Fits β (fun t ↦ 1 + sin (π * t) ^ 2) (fun _ ↦ 1) := by
  constructor
  · rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact pow_pos (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1)
      (mul_lt_of_lt_one_right pi_pos ht.2)) _
  rintro ⟨v, s, he, h⟩
  simp only [norm_one, one_pow, add_sub_cancel_left] at h
  have eq := Measure.eqOn_of_ae_eq h (by fun_prop) (continuousOn_fnE _)
    (by rw [interior_Icc, closure_Ioo zero_ne_one])
  obtain ⟨c, hc, low⟩ := density_positive s hb he
  have h0 := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have := low 0 h0
  rw [← eq h0] at this
  exact hc.not_ge (by simpa using this)

end DFT.Continuum.Torus.Bose
