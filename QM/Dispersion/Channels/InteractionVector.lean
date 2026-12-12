/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.UncutInteraction
import QM.Dispersion.Channels.DipoleSource

/-!
# Dipole expansion in the electronic Hilbert space

The multiplication of the independent ground state by the interatomic
potential has a strong dipole limit. Its expectation against the ground
state decays faster than the London energy scale.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open MeasureTheory SpaceDHilbertSpace Filter Topology
open scoped InnerProductSpace ComplexConjugate
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "H" => SpaceDHilbertSpace (2*3)
local notation "vol₂" => (Measure.prod (volume : Measure E) volume)

/-- The interatomic potential in the Cartesian coordinates of the independent operator. -/
noncomputable def interactionMultiplier (R : ℝ) (n : E) (x : S) :=
  interatomicCoulomb R n (pos 0 x,pos 1 x)

private lemma change_product (p : E × E) :
    (neutralProductOrbital 0 (hydrogenConfiguration 0 p))^2 = pairWeight 0 p := by
  obtain ⟨hl,hr⟩ := hydrogenConfiguration_positions 0 p
  have sq (x : E) : (Real.exp (-‖x‖)/Real.sqrt Real.pi)^2 = slaterMoment 0 x := by
    rw [div_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_nat_mul]
    simp [slaterMoment]
  simp only [neutralProductOrbital,hl,hr,add_zero,sub_zero,mul_pow,sq,pairWeight,atomicWeight,pow_zero,mul_one]

private lemma change_mult (R : ℝ) (n : E) (p : E × E) :
    interactionMultiplier R n (hydrogenConfiguration 0 p) = interatomicCoulomb R n p := by
  obtain ⟨hl,hr⟩ := hydrogenConfiguration_positions 0 p
  simp [interactionMultiplier,hl,hr]

private lemma mult_meas (R : ℝ) (n : E) : Measurable (interactionMultiplier R n) := by
  have hp (i : Fin 2) : Measurable (pos i : S → E) := (posCLM i).continuous.measurable
  unfold interactionMultiplier interatomicCoulomb
  fun_prop

private lemma ground_mult_mem {R : ℝ} (hr : 1 ≤ R) (n : E) :
    MemLp (fun x => (interactionMultiplier R n x : ℂ)*continuumGround x) 2 volume := by
  have hm := (Complex.measurable_ofReal.comp (mult_meas R n)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable continuumGround)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  obtain ⟨_,_,h⟩ := interatomicCoulomb_weighted_sq 0
  have hi := (h R hr n).1
  have hs : Integrable (fun x => (neutralProductOrbital 0 x)^2 * (interactionMultiplier R n x)^2) := by
    apply ((hydrogenConfiguration_measurePreserving 0).integrable_comp_emb (hydrogenConfiguration_measurableEmbedding 0)).mp
    change Integrable (fun p : E × E => (neutralProductOrbital 0 (hydrogenConfiguration 0 p))^2 *
      (interactionMultiplier R n (hydrogenConfiguration 0 p))^2) vol₂
    simp_rw [change_product,change_mult]
    exact hi
  refine hs.congr (continuumGround_ae.mono fun x hx => ?_)
  change _ = ‖(interactionMultiplier R n x : ℂ)*continuumGround x‖^2
  rw [hx,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]
  exact mul_comm _ _

/-- The actual L² vector obtained by applying the interatomic potential. -/
noncomputable def groundInteraction {R : ℝ} (hr : 1 ≤ R) (n : E) : H := (ground_mult_mem hr n).toLp _

theorem groundInteraction_ae {R : ℝ} (hr : 1 ≤ R) (n : E) :
    ⇑(groundInteraction hr n) =ᵐ[volume] fun x => (interactionMultiplier R n x : ℂ)*continuumGround x :=
  (ground_mult_mem hr n).coeFn_toLp

/-- An eighth-order bound for the physical diagonal interaction. -/
theorem continuum_direct_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ} (hr : 1 ≤ R) {n : E}, ‖n‖=1 →
      R^8 * ‖inner ℂ continuumGround (groundInteraction hr n)‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := uncut_direct_estimate
  refine ⟨C,hC,fun hr n hn => ?_⟩
  rename_i R
  rw [inner_eq_integral_conj_mul]
  have eq : (fun x => conj (continuumGround x) * groundInteraction hr n x) =ᵐ[volume]
      fun x => (((neutralProductOrbital 0 x)^2 * interactionMultiplier R n x : ℝ):ℂ) := by
    filter_upwards [continuumGround_ae,groundInteraction_ae hr n] with x hx hv
    rw [hv,hx,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  rw [integral_congr_ae eq,integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,
    ← (hydrogenConfiguration_measurePreserving 0).integral_comp (hydrogenConfiguration_measurableEmbedding 0)
      (fun x => (neutralProductOrbital 0 x)^2 * interactionMultiplier R n x)]
  simp_rw [change_product,change_mult]
  exact h hr hn

/-- Strong convergence of the rescaled interaction to the dipole source,
with a uniform quantitative error in the internuclear axis. -/
theorem continuum_dipole_residual :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ} (hr : 1 ≤ R) {n : E} (hn : ‖n‖=1),
      R^2*‖((R^3:ℝ):ℂ) • groundInteraction hr n - continuumSource hn‖^2 ≤ C := by
  obtain ⟨C,hC,h⟩ := uncut_dipole_residual_estimate
  refine ⟨C,hC,fun hr n hn => ?_⟩
  rename_i R
  let v : H := ((R^3:ℝ):ℂ) • groundInteraction hr n - continuumSource hn
  have eq : (fun x => ‖v x‖^2) =ᵐ[volume] fun x => (neutralProductOrbital 0 x)^2 *
      (R^3*interactionMultiplier R n x-hydrogenDipole n (pos 0 x) (pos 1 x))^2 := by
    filter_upwards [Lp.coeFn_sub (((R^3:ℝ):ℂ) • groundInteraction hr n) (continuumSource hn),
      Lp.coeFn_smul ((R^3:ℝ):ℂ) (groundInteraction hr n),groundInteraction_ae hr n,continuumGround_ae,
      continuumSource_ae hn] with x hs hc hv hw hb
    change ‖(((R^3:ℝ):ℂ) • groundInteraction hr n - continuumSource hn) x‖^2 = _
    rw [hs,Pi.sub_apply,hc,Pi.smul_apply,smul_eq_mul,hv,hw,hb,continuumDipoleSource,Complex.ofReal_mul]
    rw [show ((R^3:ℝ):ℂ) * ((interactionMultiplier R n x : ℂ)*(neutralProductOrbital 0 x:ℂ)) -
        (neutralProductOrbital 0 x:ℂ)*(hydrogenDipole n (pos 0 x) (pos 1 x):ℂ) =
        ((neutralProductOrbital 0 x * (R^3*interactionMultiplier R n x-hydrogenDipole n (pos 0 x) (pos 1 x)) : ℝ):ℂ) by push_cast; ring]
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]
  change R^2*‖v‖^2 ≤ C
  rw [norm_sq_eq_integral,integral_congr_ae eq,← (hydrogenConfiguration_measurePreserving 0).integral_comp
    (hydrogenConfiguration_measurableEmbedding 0) (fun x => (neutralProductOrbital 0 x)^2 *
      (R^3*interactionMultiplier R n x-hydrogenDipole n (pos 0 x) (pos 1 x))^2)]
  have he (p : E × E) := hydrogenConfiguration_positions 0 p
  simp_rw [change_product,change_mult,fun p => (he p).1,fun p => (he p).2,add_zero]
  exact (h hr hn).2

end QM.Dispersion
