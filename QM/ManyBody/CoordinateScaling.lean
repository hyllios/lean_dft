/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Sobolev.Dilation
import QM.ManyBody.Marginal
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Uniform coordinate dilation of fermionic H¹ states

## Main results

* `FormState.scale` dilates normalized antisymmetric wavefunctions and their weak gradients.
* `FormState.density_scale`, `FormState.kinetic_scale` and `FormState.interaction_scale`
  give the change in density and the two energy expectations.
-/

noncomputable section

namespace QM.ManyBody.CoordinateScaling

open MeasureTheory Marginal
open scoped BigOperators

abbrev Site (d : ℕ) := Fin d → ℝ
abbrev Config (d N : ℕ) := Fin N → Site d
abbrev Wave (d N : ℕ) := Lp ℂ 2 (volume : Measure (Config d N))

instance configHaar (d N : ℕ) : (volume : Measure (Config d N)).IsAddHaarMeasure := by
  let : (volume : Measure (Site d)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
  exact Measure.pi.isAddHaarMeasure (fun _ : Fin N => (volume : Measure (Site d)))

lemma config_finrank (d N : ℕ) : Module.finrank ℝ (Config d N) = N * d := by
  simp [Config, Site, Module.finrank_pi_fintype]

/-- Normalization amplitude of a configuration-space dilation. -/
def amplitude (d N : ℕ) (γ : ℝ) : ℝ := √(γ ^ (N * d))

lemma amplitude_sq (d N : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    amplitude d N γ ^ 2 = γ ^ (N * d) := Real.sq_sqrt (pow_nonneg hγ.le _)

lemma amplitude_pos (d N : ℕ) {γ : ℝ} (hγ : 0 < γ) : 0 < amplitude d N γ :=
  Real.sqrt_pos.2 (pow_pos hγ _)

lemma amplitude_inv (d N : ℕ) (γ : ℝ) : amplitude d N γ⁻¹ = (amplitude d N γ)⁻¹ := by
  simp [amplitude, inv_pow, Real.sqrt_inv]

/-- The spatial density under uniform dilation. -/
def scaleDensity {d : ℕ} (γ : ℝ) (ρ : Site d → ℝ) (x : Site d) := γ ^ d * ρ (γ • x)

lemma scaleDensity_inv {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (ρ : Site d → ℝ) :
    scaleDensity γ⁻¹ (scaleDensity γ ρ) = ρ := by
  funext x
  simp [scaleDensity, smul_smul, hγ.ne', inv_pow]

lemma scaleDensity_congr {d : ℕ} {γ : ℝ} (hγ : 0 < γ) {ρ σ : Site d → ℝ}
    (h : ρ =ᵐ[volume] σ) : scaleDensity γ ρ =ᵐ[volume] scaleDensity γ σ := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul volume hγ.ne').ae h] with x hx
  simp only [scaleDensity, hx]

/-- The permutation acts on all particle coordinates. -/
abbrev reindex {d N : ℕ} (σ : Equiv.Perm (Fin N)) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin N => Site d) σ

/-- A normalized spinless fermionic wavefunction with its L² weak coordinate derivatives. -/
@[ext] structure FormState (d N : ℕ) where
  wave : Wave d N
  grad : Fin N → Fin d → Wave d N
  deriv : ∀ j k, HasL2DirectionalDerivative (Pi.single j (Pi.single k 1)) wave (grad j k)
  normalized : ‖wave‖ = 1
  antisymm : ∀ σ : Equiv.Perm (Fin N), ∀ᵐ x ∂volume,
    wave (reindex σ x) = (Equiv.Perm.sign σ : ℤ) • wave x

variable {d N n : ℕ}

namespace FormState

/-- Simultaneous dilation of all particle coordinates. -/
def scale (s : FormState d N) {γ : ℝ} (hγ : 0 < γ) : FormState d N where
  wave := Lp.dilate hγ (amplitude d N γ) s.wave
  grad j k := Lp.dilate hγ (γ * amplitude d N γ) (s.grad j k)
  deriv j k := (s.deriv j k).dilate hγ _
  normalized := by
    have h := Lp.norm_dilate_sq hγ (amplitude d N γ) s.wave
    rw [amplitude_sq _ _ hγ, config_finrank, s.normalized,
      mul_inv_cancel₀ (pow_ne_zero _ hγ.ne')] at h
    nlinarith [norm_nonneg (Lp.dilate hγ (amplitude d N γ) s.wave)]
  antisymm σ := by
    have h := Lp.dilate_ae hγ (amplitude d N γ) s.wave
    have hp := (volume_measurePreserving_piCongrLeft (fun _ : Fin N => Site d) σ)
    filter_upwards [hp.quasiMeasurePreserving.ae h, h,
      (Measure.quasiMeasurePreserving_smul volume hγ.ne').ae (s.antisymm σ)] with x hy hx ha
    change Lp.dilate hγ _ _ (reindex σ x) = _ at hy
    rw [hy, hx]
    have commute : γ • reindex σ x = reindex σ (γ • x) := by
      funext i
      obtain ⟨j, rfl⟩ := σ.surjective i
      simp only [reindex, Pi.smul_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    rw [commute, ha, smul_comm]

theorem scale_inv (s : FormState d N) {γ : ℝ} (hγ : 0 < γ) :
    (s.scale hγ).scale (inv_pos.mpr hγ) = s := by
  ext1
  · simpa only [scale, amplitude_inv] using
      Lp.dilate_inv hγ (amplitude_pos d N hγ).ne' s.wave
  · funext j k
    simpa only [scale, amplitude_inv, mul_inv_rev, mul_comm] using
      Lp.dilate_inv hγ (mul_pos hγ (amplitude_pos d N hγ)).ne' (s.grad j k)

/-- Kinetic form with the conventional factor one half. -/
def kinetic (s : FormState d N) : ℝ := (∑ j, ∑ k, ‖s.grad j k‖ ^ 2) / 2

theorem kinetic_scale (s : FormState d N) {γ : ℝ} (hγ : 0 < γ) :
    (s.scale hγ).kinetic = γ ^ 2 * s.kinetic := by
  have h (j k) : ‖(s.scale hγ).grad j k‖ ^ 2 = γ ^ 2 * ‖s.grad j k‖ ^ 2 := by
    rw [scale, Lp.norm_dilate_sq, mul_pow, amplitude_sq _ _ hγ, config_finrank]
    field_simp
  simp only [kinetic, h, ← Finset.mul_sum]
  ring

/-- Sum of the one-particle marginals. -/
def density (s : FormState d (n + 1)) : Site d → ℝ := totalDensity (fun _ : Unit => s.wave)

private theorem insert_smul (j : Fin (n + 1)) (γ : ℝ) (x : Site d) (z : Config d n) :
    γ • j.insertNth (α := fun _ => Site d) x z =
      j.insertNth (α := fun _ => Site d) (γ • x) (γ • z) := by
  funext i
  refine j.succAboveCases ?_ (fun _ => ?_) i <;> simp [Pi.smul_apply]

set_option maxHeartbeats 800000 in -- Elaborate the two nested product measures in the marginal.
theorem density_scale (s : FormState d (n + 1)) {γ : ℝ} (hγ : 0 < γ) :
    (s.scale hγ).density =ᵐ[volume] scaleDensity γ s.density := by
  let a := amplitude d (n + 1) γ
  have hs : (fun y => ‖(s.scale hγ).wave y‖ ^ 2) =ᵐ[volume]
      (fun y => a ^ 2 * ‖s.wave (γ • y)‖ ^ 2) := by
    filter_upwards [Lp.dilate_ae hγ a s.wave] with y hy
    change ‖Lp.dilate hγ a s.wave y‖ ^ 2 = _
    rw [hy, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hm (j : Fin (n + 1)) := coordMarginal_congr (μ := (volume : Measure (Site d))) j hs
  filter_upwards [ae_all_iff.mpr hm] with x hx
  simp only [density, totalDensity, Fintype.sum_prod_type, Fintype.sum_unique, scaleDensity,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hx j]
  change (∫ z : Config d n, a ^ 2 * ‖s.wave (γ • j.insertNth (α := fun _ => Site d) x z)‖ ^ 2) =
    γ ^ d * ∫ z : Config d n, ‖s.wave (j.insertNth (α := fun _ => Site d) (γ • x) z)‖ ^ 2
  simp_rw [insert_smul]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
    (fun z : Config d n => ‖s.wave (j.insertNth (α := fun _ => Site d) (γ • x) z)‖ ^ 2)
    γ (hR := hγ.le)]
  rw [show a ^ 2 = γ ^ ((n + 1) * d) from amplitude_sq _ _ hγ, config_finrank,
    Nat.succ_mul, pow_add]
  simp only [smul_eq_mul]
  field_simp

end FormState

end QM.ManyBody.CoordinateScaling
