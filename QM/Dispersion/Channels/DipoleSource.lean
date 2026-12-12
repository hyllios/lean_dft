/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.NeutralPairCoordinates

/-!
# The dipole source of the decoupled continuum operator

The normalized two-atom product and its image under the dipole interaction
are square integrable. The dipole image has squared norm six and is
orthogonal to the product ground state.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open MeasureTheory SpaceDHilbertSpace
open scoped InnerProductSpace ComplexConjugate
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "vol₂" => (Measure.prod (volume : Measure E) volume)

/-- The physical dipole source in coordinates relative to the two nuclei. -/
noncomputable def continuumDipoleSource (n : E) (x : S) : ℝ :=
  neutralProductOrbital 0 x * hydrogenDipole n (pos 0 x) (pos 1 x)

/-- Product of the two atomic position densities in relative coordinates. -/
theorem neutralProductOrbital_density (p : E × E) :
    (neutralProductOrbital 0 (hydrogenConfiguration 0 p))^2 = slaterMoment 0 p.1 * slaterMoment 0 p.2 := by
  obtain ⟨hl,hr⟩ := hydrogenConfiguration_positions 0 p
  have sq (x : E) : (Real.exp (-‖x‖)/Real.sqrt Real.pi)^2 = slaterMoment 0 x := by
    rw [div_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_nat_mul]
    simp [slaterMoment]
  simp only [neutralProductOrbital,hl,hr,add_zero,sub_zero,mul_pow,sq]

theorem neutralProduct_mass : (∫ x, (neutralProductOrbital 0 x)^2) = 1 := by
  rw [← (hydrogenConfiguration_measurePreserving 0).integral_comp (hydrogenConfiguration_measurableEmbedding 0)
    (fun x => (neutralProductOrbital 0 x)^2)]
  simp_rw [neutralProductOrbital_density]
  change (∫ p : E × E, slaterMoment 0 p.1 * slaterMoment 0 p.2 ∂vol₂) = 1
  rw [integral_prod_mul,integral_slaterMoment]
  norm_num

theorem continuumDipoleSource_mass {n : E} (hn : ‖n‖ = 1) :
    (∫ x, (continuumDipoleSource n x)^2) = 6 := by
  rw [← (hydrogenConfiguration_measurePreserving 0).integral_comp (hydrogenConfiguration_measurableEmbedding 0)
    (fun x => (continuumDipoleSource n x)^2)]
  have eq (p : E × E) : (continuumDipoleSource n (hydrogenConfiguration 0 p))^2 =
      slaterMoment 0 p.1 * slaterMoment 0 p.2 * (hydrogenDipole n p.1 p.2)^2 := by
    obtain ⟨hl,hr⟩ := hydrogenConfiguration_positions 0 p
    rw [continuumDipoleSource,mul_pow,neutralProductOrbital_density,hl,hr,add_zero]
  simp_rw [eq]
  exact (dipole_moment_pair hn 0 0).trans (by norm_num)

private lemma continuous_pos' (i : Fin 2) : Continuous (pos i : S → E) := (posCLM i).continuous

attribute [local fun_prop] continuous_pos'

private lemma product_cont : Continuous (neutralProductOrbital (0:E)) := by
  unfold neutralProductOrbital
  fun_prop (disch := exact continuous_pos' _)

attribute [local fun_prop] product_cont

private lemma source_cont (n : E) : Continuous (continuumDipoleSource n) := by
  unfold continuumDipoleSource hydrogenDipole
  fun_prop (disch := first | exact product_cont | exact continuous_pos' _)

private lemma product_mem : MemLp (fun x => (neutralProductOrbital 0 x : ℂ)) 2 volume := by
  apply MemLp.ofReal
  apply (memLp_two_iff_integrable_sq_norm product_cont.aestronglyMeasurable).2
  simp only [Real.norm_eq_abs,sq_abs]
  exact Integrable.of_integral_ne_zero (neutralProduct_mass.trans_ne one_ne_zero)

private lemma source_mem {n : E} (hn : ‖n‖ = 1) : MemLp (fun x => (continuumDipoleSource n x : ℂ)) 2 volume := by
  apply MemLp.ofReal
  apply (memLp_two_iff_integrable_sq_norm (source_cont n).aestronglyMeasurable).2
  simp only [Real.norm_eq_abs,sq_abs]
  exact Integrable.of_integral_ne_zero ((continuumDipoleSource_mass hn).trans_ne (by norm_num))

/-- The neutral product as a vector of the two-particle Hilbert space. -/
noncomputable def continuumGround : SpaceDHilbertSpace (2*3) := product_mem.toLp _

/-- The dipole source as a vector of the two-particle Hilbert space. -/
noncomputable def continuumSource {n : E} (hn : ‖n‖ = 1) : SpaceDHilbertSpace (2*3) := (source_mem hn).toLp _

theorem continuumGround_ae : ⇑continuumGround =ᵐ[volume] fun x => (neutralProductOrbital 0 x : ℂ) :=
  product_mem.coeFn_toLp

theorem continuumSource_ae {n : E} (hn : ‖n‖ = 1) : ⇑(continuumSource hn) =ᵐ[volume] fun x => (continuumDipoleSource n x : ℂ) :=
  (source_mem hn).coeFn_toLp

theorem continuumGround_norm : ‖continuumGround‖ = 1 := by
  have m : ‖continuumGround‖^2 = 1 := by
    rw [norm_sq_eq_integral, ← neutralProduct_mass]
    apply integral_congr_ae
    filter_upwards [continuumGround_ae] with x hx
    simp [hx,Complex.norm_real,Real.norm_eq_abs]
  nlinarith [norm_nonneg continuumGround]

theorem continuumSource_norm_sq {n : E} (hn : ‖n‖ = 1) : ‖continuumSource hn‖^2 = 6 := by
  rw [norm_sq_eq_integral, ← continuumDipoleSource_mass hn]
  apply integral_congr_ae
  filter_upwards [continuumSource_ae hn] with x hx
  simp [hx,Complex.norm_real,Real.norm_eq_abs]

theorem continuumSource_orthogonal {n : E} (hn : ‖n‖ = 1) : inner ℂ continuumGround (continuumSource hn) = 0 := by
  let F (p : E × E) := slaterMoment 0 p.1 * slaterMoment 0 p.2 * hydrogenDipole n p.1 p.2
  have parity (p : E × E) : F (-p.1,p.2) = -F p := by
    simp [F,slaterMoment,hydrogenDipole]
    ring
  let T := Prod.map (Neg.neg : E → E) (id : E → E)
  have mp : MeasurePreserving T vol₂ vol₂ :=
    (Measure.measurePreserving_neg (volume : Measure E)).prod (MeasurePreserving.id volume)
  have emb : MeasurableEmbedding T := ((Homeomorph.neg E).prodCongr (Homeomorph.refl E)).measurableEmbedding
  have hs := mp.integral_comp emb F
  simp_rw [show ∀ p, F (T p) = -F p from parity] at hs
  rw [integral_neg] at hs
  have zero : ∫ p, F p ∂vol₂ = 0 := by linarith
  rw [inner_eq_integral_conj_mul]
  have eq : (fun x => conj (continuumGround x) * continuumSource hn x) =ᵐ[volume]
      fun x => ((neutralProductOrbital 0 x * continuumDipoleSource n x : ℝ) : ℂ) := by
    filter_upwards [continuumGround_ae,continuumSource_ae hn] with x h₀ h₁
    simp [h₀,h₁]
  rw [integral_congr_ae eq,integral_complex_ofReal, ← (hydrogenConfiguration_measurePreserving 0).integral_comp
    (hydrogenConfiguration_measurableEmbedding 0) (fun x => neutralProductOrbital 0 x * continuumDipoleSource n x)]
  have pt (p : E × E) : neutralProductOrbital 0 (hydrogenConfiguration 0 p) *
      continuumDipoleSource n (hydrogenConfiguration 0 p) = F p := by
    obtain ⟨hl,hr⟩ := hydrogenConfiguration_positions 0 p
    rw [continuumDipoleSource,← mul_assoc,← sq,neutralProductOrbital_density,hl,hr,add_zero]
  simp_rw [pt]
  exact_mod_cast zero

end QM.Dispersion
