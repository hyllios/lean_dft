/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.General.Transport

/-!
# An exact two-electron transport benchmark

## Main results

* `Plan.moment_lower` bounds the Coulomb integral by the reciprocal first radial moment.
* `complementary_radii` proves optimality of a constant-separation antipodal graph.

Roadmap F7 approved by Miguel on 2026-12-15.
-/

noncomputable section

namespace DFT.Continuum.General.Scaling

open MeasureTheory QM.ManyBody.CoordinateScaling Filter

variable {d : ℕ} {ρ : Site d → ℝ} {μ : Measure (Site d)} {R : ℝ}

/-- Euclidean distance to the chosen origin. -/
def radius (x : Site d) := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖

private lemma rad_cont : Continuous (radius (d := d)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).norm

private lemma rad_ne {x : Site d} (h : x ≠ 0) : 0 < radius x :=
  norm_pos_iff.mpr (fun he => h (congrArg WithLp.ofLp he))

private lemma tangent (R : ℝ) (x y : Site d) (hne : x ≠ y) :
    2 * R - (radius x + radius y) ≤ R ^ 2 * (radius (x - y))⁻¹ := by
  have ht : radius (x - y) ≤ radius x + radius y := by
    unfold radius
    rw [WithLp.toLp_sub]
    apply norm_sub_le
  have hp := rad_ne (sub_ne_zero.mpr hne)
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  nlinarith [sq_nonneg (R - radius (x - y))]

/-- The probability measure of either particle. -/
def HalfLaw (ρ : Site d → ℝ) (μ : Measure (Site d)) :=
  ∀ s, MeasurableSet s → μ s = ENNReal.ofReal (∫ y in s, ρ y / 2)

private lemma Plan.coord (p : Plan ρ) (hμ : HalfLaw ρ μ) (i : Fin 2) :
    MeasurePreserving (fun x => x i) p.law μ where
  measurable := measurable_pi_apply i
  map_eq := by
    ext s hs
    rw [Measure.map_apply (measurable_pi_apply i) hs, hμ _ hs]
    exact p.marginal i s hs

private lemma rad_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → Site d} (h : MeasurePreserving f ν μ) :
    (∫ x, radius (f x) ∂ν) = ∫ y, radius y ∂μ := by
  have he := integral_map h.measurable.aemeasurable
    (rad_cont.aestronglyMeasurable (μ := ν.map f))
  rw [h.map_eq] at he
  exact he.symm

/-- Lower bound valid for any coupling with the specified marginals. -/
theorem Plan.moment_lower (p : Plan ρ) (hμ : HalfLaw ρ μ)
    (hi : Integrable radius μ) (hR : 0 < R) (he : 2 * (∫ x, radius x ∂μ) = R) :
    R⁻¹ ≤ p.energy := by
  let _ := p.prob
  have h (i : Fin 2) : Integrable (fun x => radius (x i)) p.law :=
    ((p.coord hμ i).integrable_comp hi.aestronglyMeasurable).2 hi
  have hh : (∫ x, 2 * R - (radius (x 0) + radius (x 1)) ∂p.law) ≤
      ∫ x, R ^ 2 * repulsion x ∂p.law := by
    apply integral_mono_ae ((integrable_const _).sub ((h 0).add (h 1))) (p.finite.const_mul _)
    filter_upwards [p.distinct] with x hx
    exact tangent R _ _ hx
  have hi' : Integrable (fun x => radius (x 0) + radius (x 1)) p.law := (h 0).add (h 1)
  rw [integral_sub (integrable_const _) hi', integral_const,
    integral_add (h 0) (h 1), rad_integral (p.coord hμ 0), rad_integral (p.coord hμ 1),
    integral_const_mul, probReal_univ, one_smul] at hh
  apply le_of_mul_le_mul_left _ (pow_pos hR 2)
  rw [show R ^ 2 * R⁻¹ = R by field_simp]
  unfold Plan.energy
  linarith

variable [IsProbabilityMeasure μ] {S : Site d → Site d}

private lemma radius_moment (hS : MeasurePreserving S μ μ)
    (hs : ∀ᵐ x ∂μ, radius x + radius (S x) = R) :
    Integrable radius μ ∧ 2 * (∫ x, radius x ∂μ) = R := by
  have hi : Integrable radius μ := by
    refine (integrable_const R).mono' rad_cont.aestronglyMeasurable ?_
    filter_upwards [hs] with x hx
    rw [← hx, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ radius x from norm_nonneg _)]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have he := integral_congr_ae hs
  have hj : Integrable (fun x => radius (S x)) μ := (hS.integrable_comp
    rad_cont.aestronglyMeasurable).2 hi
  rw [integral_add hi hj, rad_integral hS, integral_const, probReal_univ, one_smul] at he
  exact ⟨hi, by rwa [two_mul]⟩

/-- Pairing a point with its image under the transport map. -/
def graph (S : Site d → Site d) (x : Site d) : Config d 2 := ![x, S x]

omit [IsProbabilityMeasure μ] in
private lemma graph_meas (hS : MeasurePreserving S μ μ) : Measurable (graph S) := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact measurable_id
  · exact hS.measurable

private lemma graph_prob (hS : MeasurePreserving S μ μ) :
    IsProbabilityMeasure (μ.map (graph S)) := by
  constructor
  rw [Measure.map_apply (graph_meas hS) MeasurableSet.univ]
  simp

omit [IsProbabilityMeasure μ] in
private lemma graph_dist (hS : MeasurePreserving S μ μ)
    (hd : ∀ᵐ x ∂μ, radius (x - S x) = R) :
    ∀ᵐ z ∂μ.map (graph S), radius (z 0 - z 1) = R := by
  refine (ae_map_iff (graph_meas hS).aemeasurable ?_).2 hd
  have hc : Continuous (fun z : Config d 2 => z 0 - z 1) := by fun_prop
  exact measurableSet_eq_fun (rad_cont.comp hc).measurable measurable_const

/-- Antipodal matching with radii adding up to a constant attains the transport cost. -/
theorem complementary_radii (hμ : HalfLaw ρ μ) (hS : MeasurePreserving S μ μ)
    (hR : 0 < R) (hd : ∀ᵐ x ∂μ, radius (x - S x) = R)
    (hs : ∀ᵐ x ∂μ, radius x + radius (S x) = R) :
    transport ρ = R⁻¹ ∧ ∃ p : Plan ρ, p.law = μ.map (graph S) ∧ p.energy = transport ρ := by
  let _ := graph_prob hS
  have hcost : repulsion =ᵐ[μ.map (graph S)] (fun _ => R⁻¹) :=
    (graph_dist hS hd).mono fun _ hz => congrArg Inv.inv hz
  let p : Plan ρ :=
    { law := μ.map (graph S)
      prob := graph_prob hS
      marginal := by
        intro i s ha
        have hx : MeasurableSet {z : Config d 2 | z i ∈ s} := (measurable_pi_apply i) ha
        rw [Measure.map_apply (graph_meas hS) hx, ← hμ _ ha]
        fin_cases i
        · rfl
        · exact hS.measure_preimage ha.nullMeasurableSet
      distinct := by
        filter_upwards [graph_dist hS hd] with z hz
        intro he
        rw [he, sub_self] at hz
        exact hR.ne (by simpa [radius] using hz)
      finite := (integrable_congr hcost).2 (integrable_const _) }
  have hp : p.energy = R⁻¹ := by
    refine (integral_congr_ae hcost).trans ?_
    simp
  have ht : transport ρ = R⁻¹ := by
    let _ : Nonempty (Plan ρ) := ⟨p⟩
    obtain ⟨hi, he⟩ := radius_moment hS hs
    exact le_antisymm ((transport_le p).trans_eq hp)
      (le_ciInf fun q => q.moment_lower hμ hi hR he)
  exact ⟨ht, p, rfl, hp.trans ht.symm⟩

end DFT.Continuum.General.Scaling
