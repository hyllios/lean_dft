/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.SpatialFluxNorm
import QM.Dispersion.Channels.PairFactorization

/-!
# The angular certificate in the physical two-electron space
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open MeasureTheory SpaceDHilbertSpace SchwartzMap HydrogenPair
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "X" => Space (2*3)

/-- Cartesian certificate component, including the normalized ground orbital. -/
noncomputable def londonFluxComponent (n : E) (i : Fin 2) (j : Fin 3) (x : X) : ℝ :=
  neutralProductOrbital 0 x * (if i=0 then londonFluxLeft n else londonFluxRight n) (pos 0 x,pos 1 x) j

private theorem component_meas (n : E) (i : Fin 2) (j : Fin 3) : Measurable (londonFluxComponent n i j) := by
  have p (k : Fin 2) : Continuous (pos k : X → E) := (posCLM k).continuous
  have w : Continuous (neutralProductOrbital (0:E)) := by unfold neutralProductOrbital; fun_prop
  have m : Measurable (if i=0 then londonFluxLeft n else londonFluxRight n) := by
    split
    · exact measurable_londonFluxLeft n
    · exact measurable_londonFluxRight n
  exact w.measurable.mul (((EuclideanSpace.proj j).continuous.measurable.comp m).comp
    ((p 0).measurable.prodMk (p 1).measurable))

private theorem total_component_norm {n : E} (hn : ‖n‖=1) :
    (1/2:ℝ)*(∫ x, ∑ i, ∑ j, (londonFluxComponent n i j x)^2) = (angularDualCost : ℝ) := by
  have norm_sq (z : E) : (∑ j, (z j)^2) = ‖z‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply,RCLike.inner_apply,pow_two]
    rfl
  rw [← (hydrogenConfiguration_measurePreserving 0).integral_comp (hydrogenConfiguration_measurableEmbedding 0)]
  apply Eq.trans _ (londonFlux_spatial_norm hn)
  apply congrArg (fun z : ℝ => (1/2:ℝ)*z)
  apply integral_congr_ae
  filter_upwards with z
  obtain ⟨hl,hr⟩ := hydrogenConfiguration_positions 0 z
  simp only [londonFluxComponent,Fin.sum_univ_two,hl,hr,add_zero,ite_true,
    show (1:Fin 2) ≠ 0 by decide,ite_false,mul_pow,← Finset.mul_sum,norm_sq,neutralProductOrbital_density]

/-- All six components are L², and their joint squared norm is the exact
value required by the variational flux inequality. -/
theorem londonFluxComponent_norm {n : E} (hn : ‖n‖=1) :
    (∀ i j, MemLp (londonFluxComponent n i j) 2 volume) ∧
    (∑ i, ∫ x, ∑ j, (londonFluxComponent n i j x)^2)/2 = (angularDualCost : ℝ) := by
  let G := londonFluxComponent n
  let F (x : X) := ∑ i, ∑ j, (G i j x)^2
  have k := total_component_norm hn
  have h : Integrable F := by
    apply Integrable.of_integral_ne_zero
    intro hz
    change (1/2:ℝ)*(∫ x, F x) = _ at k
    rw [hz,angularDualCost_exact.1] at k
    norm_num at k
  have m (i j) : MemLp (G i j) 2 volume := by
    apply (memLp_two_iff_integrable_sq (component_meas n i j).aestronglyMeasurable).2
    apply h.mono' ((component_meas n i j).pow_const 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    apply (Finset.single_le_sum (f := fun j => (G i j x)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    exact Finset.single_le_sum (f := fun k => ∑ j, (G k j x)^2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  refine ⟨m,?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (m i j).integrable_sq)] at k
  linarith only [k]

/-- The outstanding weak source identity suffices to obtain the strict
numerical upper endpoint for the actual continuum coefficient. -/
theorem continuumLondon_lt_of_londonFlux_identity {n : E} (hn : ‖n‖=1)
    (weak : ∀ (f : 𝓢(X,ℂ)), HasCompactSupport (⇑f) →
      2*(inner ℂ (schwartzIncl volume f) (continuumSource hn)).re =
        ∑ i, ∫ x, ∑ j, londonFluxComponent n i j x*(pairDifferential f i j x).re) :
    continuumLondonCoefficient hn < 650/100 := by
  obtain ⟨hm,hc⟩ := londonFluxComponent_norm hn
  have h := continuumLondonCoefficient_le_L2_flux hn _ hm weak
  rw [hc,angularDualCost_exact.1] at h
  exact h.trans_lt (by norm_num)

end QM.Dispersion
