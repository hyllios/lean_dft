/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.SlaterPolar
import QM.Dispersion.Channels.FluxNorm

/-!
# Configuration-space norm of the London flux

Radial and tangential components are integrated against both independent
atomic ground-state densities. The formulas use the physical volume measure
on the two electron positions.
-/

namespace QM.Dispersion
open MeasureTheory Set Real Metric ForMathlib HydrogenPair
open scoped RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => sphere (0 : E) 1
local notation "σ" => sphereMeasure E

/-- Vector with prescribed radial and tangential dipole amplitudes,
with the first direction belonging to the differentiated electron. -/
noncomputable def dipoleShellVector (n u v : E) (a b : ℝ) : E :=
  let p := v - (3*⟪n,v⟫) • n
  let d := ⟪p,u⟫
  (a*d) • u + b • (p - d • u)

private theorem shell_vector_integrable (n : E) (a b : ℝ) :
    Integrable (fun z : S × S => ‖dipoleShellVector n z.1 z.2 a b‖^2) (Measure.prod σ σ) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  unfold dipoleShellVector
  fun_prop

private theorem shell_vector_integral {n : E} (hn : ‖n‖=1) (a b : ℝ) :
    (∫ z : S × S, ‖dipoleShellVector n z.1 z.2 a b‖^2 ∂(Measure.prod σ σ)) =
      (2/3:ℝ)*a^2 + (4/3:ℝ)*b^2 := by
  rw [integral_prod_symm _ (shell_vector_integrable n a b)]
  exact dipole_flux_angular_average hn a b

private noncomputable def scaledRadii (z : E × E) : ℝ × ℝ := (2*‖z.1‖,2*‖z.2‖)
private noncomputable def direction (x : E) := ‖x‖⁻¹ • x

/-- One electron's contribution to the Cartesian flux under the 1s product law. -/
noncomputable def slaterDipoleFlux (n : E) (a b : ℝ × ℝ → ℝ) (z : E × E) : E :=
  dipoleShellVector n (direction z.1) (direction z.2) (a (scaledRadii z)) (b (scaledRadii z))

private theorem shell_positive {t : ℝ} (ht : 0 < t) (u : S) :
    2*‖slaterPolarPosition (t,u)‖ = t ∧ direction (slaterPolarPosition (t,u)) = u := by
  have ht' : 0 < t/2 := by positivity
  have eq : ‖slaterPolarPosition (t,u)‖ = t/2 := by
    simp [slaterPolarPosition,norm_smul,norm_eq_of_mem_sphere,abs_of_pos ht]
  rw [eq,direction,eq,slaterPolarPosition,smul_smul,inv_mul_cancel₀ ht'.ne',one_smul]
  exact ⟨by ring,rfl⟩

private theorem positive_pair : ∀ᵐ r ∂slaterRadialLaw.prod slaterRadialLaw, 0 < r.1 ∧ 0 < r.2 := by
  have h : ∀ᵐ r ∂slaterRadialLaw, r ∈ Ioi (0:ℝ) :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioi)).2
    (h.mono fun _ hx => h.mono fun _ hy => ⟨hx,hy⟩)

/-- Exact polar reduction for any two measurable radial profiles whose
angularly averaged square is integrable. -/
theorem slaterDipoleFlux_norm_integral {n : E} (hn : ‖n‖=1) {a b : ℝ × ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b)
    (hi : Integrable (fun r => (2/3:ℝ)*(a r)^2 + (4/3:ℝ)*(b r)^2)
      (slaterRadialLaw.prod slaterRadialLaw)) :
    Integrable (fun z => ‖slaterDipoleFlux n a b z‖^2) (slaterPositionLaw.prod slaterPositionLaw) ∧
    (∫ z, ‖slaterDipoleFlux n a b z‖^2 ∂slaterPositionLaw.prod slaterPositionLaw) =
      ∫ r, (2/3:ℝ)*(a r)^2 + (4/3:ℝ)*(b r)^2 ∂slaterRadialLaw.prod slaterRadialLaw := by
  let f (z : E × E) := ‖slaterDipoleFlux n a b z‖^2
  have mf : Measurable f := by unfold f slaterDipoleFlux dipoleShellVector scaledRadii direction; fun_prop
  let g := f ∘ slaterPairPosition
  have mg := mf.comp slaterPairPosition_preserving.measurable
  have shell : ∀ᵐ r ∂slaterRadialLaw.prod slaterRadialLaw, ∀ u : S × S,
      g (r,u) = ‖dipoleShellVector n u.1 u.2 (a r) (b r)‖^2 := by
    filter_upwards [positive_pair] with r hr
    intro u
    obtain ⟨tx,ux⟩ := shell_positive hr.1 u.1
    obtain ⟨ty,uy⟩ := shell_positive hr.2 u.2
    simp only [g,Function.comp_apply,f,slaterDipoleFlux,slaterPairPosition,scaledRadii,tx,ty,ux,uy,Prod.mk.eta]
  have row := shell.mono fun r hr => (integral_congr_ae (ae_of_all _ hr)).trans (shell_vector_integral hn (a r) (b r))
  have hg : Integrable g ((slaterRadialLaw.prod slaterRadialLaw).prod (Measure.prod σ σ)) := by
    apply (integrable_prod_iff mg.aestronglyMeasurable).2
    constructor
    · exact shell.mono fun r hr => (shell_vector_integrable n (a r) (b r)).congr (ae_of_all _ fun u => (hr u).symm)
    · apply hi.congr
      filter_upwards [row] with r hr
      rw [← hr]
      exact integral_congr_ae (ae_of_all _ fun u => (abs_of_nonneg (sq_nonneg _)).symm)
  refine ⟨(slaterPairPosition_preserving.integrable_comp mf.aestronglyMeasurable).1 hg,?_⟩
  change (∫ z, f z ∂_) = _
  rw [← slaterPairPosition_preserving.map_eq,integral_map slaterPairPosition_preserving.measurable.aemeasurable
    (mf.aestronglyMeasurable)]
  change (∫ p, g p ∂_) = _
  rw [integral_prod _ hg]
  exact integral_congr_ae row

/-- The trial gradient in the radial direction of the selected electron.
The coordinate order of the argument is always the original electron order. -/
noncomputable def londonRadialAmplitude (first : Bool) (r : ℝ × ℝ) : ℝ :=
  2*fderiv ℝ (amplitude trial) r (if first then (1,0) else (0,1))

/-- The tangential trial gradient plus its share of the dipole residual. -/
noncomputable def londonTangentAmplitude (first : Bool) (r : ℝ × ℝ) : ℝ :=
  let t := if first then r.1 else r.2
  2*amplitude trial r/t + t*amplitude residual r/4

private theorem radial_meas (i : Bool) : Measurable (londonRadialAmplitude i) := by
  have hc := (amplitude_smooth trial).continuous_fderiv (by simp)
  unfold londonRadialAmplitude
  fun_prop

private theorem tangent_meas (i : Bool) : Measurable (londonTangentAmplitude i) := by
  have ht := (amplitude_smooth trial).continuous.measurable
  have hr := (amplitude_smooth residual).continuous.measurable
  cases i <;> unfold londonTangentAmplitude <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

private noncomputable def angularCost (i : Bool) (r : ℝ × ℝ) : ℝ :=
  (2/3:ℝ)*(londonRadialAmplitude i r)^2 + (4/3:ℝ)*(londonTangentAmplitude i r)^2

private theorem angularCost_meas (i : Bool) : Measurable (angularCost i) := by
  have := radial_meas i
  have := tangent_meas i
  unfold angularCost
  fun_prop

private theorem radial_cost_law :
    (∫ r, angularCost true r + angularCost false r ∂slaterRadialLaw.prod slaterRadialLaw) =
      2*radialFluxCost := by
  rw [integral_slaterRadialLaw_pair,radialFluxCost,← mul_assoc,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  have hf := (amplitude_smooth trial).differentiable (by simp) r
  have dx := hf.hasFDerivAt.comp_hasDerivAt r.1 ((hasDerivAt_id r.1).prodMk (hasDerivAt_const r.1 r.2))
  have dy := hf.hasFDerivAt.comp_hasDerivAt r.2 ((hasDerivAt_const r.2 r.1).prodMk (hasDerivAt_id r.2))
  have ex : deriv (fun u => amplitude trial (u,r.2)) r.1 = fderiv ℝ (amplitude trial) r (1,0) := dx.deriv
  have ey : deriv (fun u => amplitude trial (r.1,u)) r.2 = fderiv ℝ (amplitude trial) r (0,1) := dy.deriv
  simp only [angularCost,londonRadialAmplitude,londonTangentAmplitude,ex,ey,ite_true,ite_false,Bool.false_eq_true]
  ring

/-- Two Cartesian electron fields, with the ground-state factor carried
by the Slater position measure. -/
noncomputable def londonFluxLeft (n : E) :=
  slaterDipoleFlux n (londonRadialAmplitude true) (londonTangentAmplitude true)

noncomputable def londonFluxRight (n : E) (z : E × E) :=
  slaterDipoleFlux n (londonRadialAmplitude false ∘ Prod.swap)
    (londonTangentAmplitude false ∘ Prod.swap) z.swap

theorem measurable_londonFluxLeft (n : E) : Measurable (londonFluxLeft n) := by
  have ha := radial_meas true
  have hb := tangent_meas true
  unfold londonFluxLeft slaterDipoleFlux dipoleShellVector scaledRadii direction
  fun_prop

theorem measurable_londonFluxRight (n : E) : Measurable (londonFluxRight n) := by
  have ha := radial_meas false
  have hb := tangent_meas false
  unfold londonFluxRight slaterDipoleFlux dipoleShellVector scaledRadii direction
  fun_prop

/-- Half the squared norm in physical position space equals the exact
rational dual cost, for every unit separation axis. -/
theorem londonFlux_spatial_norm {n : E} (hn : ‖n‖=1) :
    (1/2:ℝ)*(∫ z : E × E, (slaterMoment 0 z.1*slaterMoment 0 z.2)*
      (‖londonFluxLeft n z‖^2 + ‖londonFluxRight n z‖^2) ∂(volume : Measure E).prod volume) =
      (angularDualCost : ℝ) := by
  let m := slaterRadialLaw.prod slaterRadialLaw
  have isum : Integrable (fun r => angularCost true r + angularCost false r) m := by
    apply Integrable.of_integral_ne_zero
    rw [radial_cost_law,radialFluxCost_eq,angularDualCost_exact.1]
    norm_num
  have hi (i : Bool) : Integrable (angularCost i) m := by
    apply isum.mono' (angularCost_meas i).aestronglyMeasurable
    filter_upwards with r
    have nonneg (k : Bool) : 0 ≤ angularCost k r := by unfold angularCost; positivity
    rw [Real.norm_eq_abs,abs_of_nonneg (nonneg i)]
    cases i <;> linarith only [nonneg true,nonneg false]
  obtain ⟨hl,el⟩ := slaterDipoleFlux_norm_integral hn (radial_meas true) (tangent_meas true) (hi true)
  obtain ⟨hr,er⟩ := slaterDipoleFlux_norm_integral hn ((radial_meas false).comp measurable_swap)
    ((tangent_meas false).comp measurable_swap) (hi false).swap
  rw [← integral_slaterPositionLaw_pair,integral_add (f := fun z => ‖londonFluxLeft n z‖^2) (g := fun z => ‖londonFluxRight n z‖^2) hl hr.swap]
  unfold londonFluxLeft londonFluxRight
  rw [show (∫ z, ‖slaterDipoleFlux n (londonRadialAmplitude false ∘ Prod.swap) (londonTangentAmplitude false ∘ Prod.swap) z.swap‖^2 ∂slaterPositionLaw.prod slaterPositionLaw) = _ from integral_prod_swap (fun z => ‖slaterDipoleFlux n (londonRadialAmplitude false ∘ Prod.swap) (londonTangentAmplitude false ∘ Prod.swap) z‖^2)]
  rw [el,er]
  change (1/2:ℝ)*((∫ r, angularCost true r ∂m) + ∫ r, angularCost false r.swap ∂slaterRadialLaw.prod slaterRadialLaw) = _
  rw [integral_prod_swap,← integral_add (hi true) (hi false),radial_cost_law,radialFluxCost_eq]
  ring

end QM.Dispersion
