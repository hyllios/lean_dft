/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.SpatialDipoleEnergy

/-!
# Polar probability law for the independent hydrogen pair

A point sampled from the 1s density can be reconstructed from its scaled
radius and a uniform direction. The two-electron version keeps both radii
together so that the angular integration can be performed at fixed radii.
-/

namespace QM.Dispersion
open MeasureTheory Set Real Metric ForMathlib HydrogenPair
open scoped ENNReal
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => sphere (0 : E) 1
local notation "σ" => sphereMeasure E

/-- Law of twice the radius in the 1s state. -/
noncomputable def slaterRadialLaw : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun t => ENNReal.ofReal (radialWeight t)

/-- The normalized atomic ground-state density in Cartesian coordinates. -/
noncomputable def slaterPositionLaw : Measure E :=
  volume.withDensity fun x => ENNReal.ofReal (slaterMoment 0 x)

instance : IsFiniteMeasure slaterPositionLaw := isFiniteMeasure_withDensity_ofReal (integrable_slaterMoment 0).2

instance : IsFiniteMeasure slaterRadialLaw := by
  apply isFiniteMeasure_withDensity_ofReal
  have mass : (∫ t in Ioi (0 : ℝ), radialWeight t) = 1 := by
    simpa [radialWeight] using hydrogenRadialMoment 0
  exact (Integrable.of_integral_ne_zero (mass.trans_ne one_ne_zero)).2

/-- Reconstruct the electron position from its scaled radius and direction. -/
noncomputable def slaterPolarPosition (p : ℝ × S) : E := (p.1/2) • (p.2 : E)

theorem integral_slaterPositionLaw (f : E → ℝ) :
    (∫ x, f x ∂slaterPositionLaw) = ∫ x, slaterMoment 0 x*f x := by
  unfold slaterPositionLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold slaterMoment; fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (slaterMoment_nonneg ..),smul_eq_mul]

theorem integral_slaterRadialLaw (f : ℝ → ℝ) :
    (∫ t, f t ∂slaterRadialLaw) = ∫ t in Ioi (0:ℝ), radialWeight t*f t := by
  unfold slaterRadialLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold radialWeight; fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have nonneg (t : ℝ) : 0 ≤ radialWeight t := by unfold radialWeight; positivity
  simp only [ENNReal.toReal_ofReal (nonneg _),smul_eq_mul]

private theorem integral_prod_density {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {w : X → ℝ} (hm : Measurable w) (hp : ∀ x, 0 ≤ w x) (F : X × X → ℝ) :
    let m := μ.withDensity fun x => ENNReal.ofReal (w x)
    (∫ x, F x ∂m.prod m) = ∫ x, (w x.1*w x.2)*F x ∂μ.prod μ := by
  dsimp only
  rw [prod_withDensity hm.ennreal_ofReal hm.ennreal_ofReal,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hp _),smul_eq_mul]

theorem integral_slaterRadialLaw_pair (F : ℝ × ℝ → ℝ) :
    (∫ x, F x ∂slaterRadialLaw.prod slaterRadialLaw) =
      ∫ x, (radialWeight x.1*radialWeight x.2)*F x
        ∂(volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ))) :=
  integral_prod_density _ (by unfold radialWeight; fun_prop) (by intro x; unfold radialWeight; positivity) F

theorem integral_slaterPositionLaw_pair (F : E × E → ℝ) :
    (∫ x, F x ∂slaterPositionLaw.prod slaterPositionLaw) =
      ∫ x, (slaterMoment 0 x.1*slaterMoment 0 x.2)*F x ∂(volume : Measure E).prod volume :=
  integral_prod_density _ (by unfold slaterMoment; fun_prop) (slaterMoment_nonneg 0) F

/-- Equality of measures, valid also for unbounded nonnegative observables. -/
theorem slaterPolarPosition_preserving :
    MeasurePreserving slaterPolarPosition (slaterRadialLaw.prod σ) slaterPositionLaw := by
  have m : Measurable slaterPolarPosition := by unfold slaterPolarPosition; fun_prop
  refine ⟨m,?_⟩
  ext s hs
  rw [Measure.map_apply m hs]
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← integral_indicator_one (m hs),← integral_indicator_one hs,integral_slaterPositionLaw]
  let f : E → ℝ := s.indicator 1
  have eq : (slaterPolarPosition ⁻¹' s).indicator (1 : ℝ × S → ℝ) = f ∘ slaterPolarPosition := by
    ext x; by_cases h : slaterPolarPosition x ∈ s <;> simp [f,h]
  rw [eq,integral_prod _ (by rw [← eq]; exact (integrable_const (1:ℝ)).indicator (m hs)),integral_slaterRadialLaw]
  symm
  apply slater_polar_integral
  have eq' : (fun x : E => slaterMoment 0 x*s.indicator (1:E → ℝ) x) = s.indicator (slaterMoment 0) := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [eq']
  exact (integrable_slaterMoment 0).indicator hs

/-- Reconstruct both positions, with both radii as the first pair and
both directions as the second. -/
noncomputable def slaterPairPosition (p : (ℝ × ℝ) × (S × S)) : E × E :=
  (slaterPolarPosition (p.1.1,p.2.1), slaterPolarPosition (p.1.2,p.2.2))

theorem slaterPairPosition_preserving :
    MeasurePreserving slaterPairPosition ((slaterRadialLaw.prod slaterRadialLaw).prod (Measure.prod σ σ))
      (slaterPositionLaw.prod slaterPositionLaw) := by
  let r := slaterRadialLaw
  let s := σ
  have ir := MeasurePreserving.id r
  have isph := MeasurePreserving.id s
  have a := measurePreserving_prodAssoc r r (s.prod s)
  have b := ir.prod ((measurePreserving_prodAssoc r s s).symm MeasurableEquiv.prodAssoc)
  have c := ir.prod ((Measure.measurePreserving_swap (μ := r) (ν := s)).prod isph)
  have d := ir.prod (measurePreserving_prodAssoc s r s)
  have e := (measurePreserving_prodAssoc r s (r.prod s)).symm MeasurableEquiv.prodAssoc
  exact (slaterPolarPosition_preserving.prod slaterPolarPosition_preserving).comp
    (e.comp (d.comp (c.comp (b.comp a))))

end QM.Dispersion
