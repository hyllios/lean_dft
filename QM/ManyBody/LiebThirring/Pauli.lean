/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.LiebThirring.Contraction
import QM.ManyBody.LiebThirring.Rumin
import ForMathlib.MeasureTheory.Function.L2Sections

/-!
# Continuum Lieb–Thirring inequality in the momentum representation

The input is a spinless antisymmetric N-particle momentum amplitude with
finite kinetic moments. The density is evaluated by transforming the first
coordinate with all other momenta kept as Hilbert-valued spectators.

## Main results

* `pauli` gives one-body exclusion without a finite orbital expansion.
* `fermionic` gives the kinetic estimate with an explicit positive constant.
-/

namespace QM.ManyBody.LiebThirring
open MeasureTheory Marginal Filter FourierTransform
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

abbrev Wave (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (n : ℕ) :=
  ConfigL2 (volume : Measure E) n

theorem exists_sections (ψ : Wave E (n + 1)) :
    ∃ U : Field E (Wave E n), Sections ψ U := by
  have he := (split_preserving (volume : Measure E) n).symm _
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨U, hu⟩ := ((Lp.memLp ψ).comp_measurePreserving he).exists_L2_sections
    ((Lp.stronglyMeasurable ψ).comp_measurable he.measurable)
  refine ⟨U, ?_⟩
  filter_upwards [hu] with x hx
  filter_upwards [hx] with y hy
  simpa only [Function.comp_apply, join_apply] using hy.symm

def sections (ψ : Wave E (n + 1)) := (exists_sections ψ).choose

def scaled (ψ : Wave E (n + 1)) : Field E (Wave E n) :=
  Real.sqrt ((n : ℝ) + 1) • sections ψ

def density (ψ : Wave E (n + 1)) := rho (scaled ψ)

variable {ψ : Wave E (n + 1)}

theorem pauli (hs : Skew ψ) (hn : ‖ψ‖ = 1) : Pauli (scaled ψ) := by
  intro f hf
  let c := Real.sqrt ((n : ℝ) + 1)
  have he : (∫ x, f x • scaled ψ x) = c • ∫ x, f x • sections ψ x := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c (sections ψ)] with x hx
    change f x • (c • sections ψ) x = c • f x • sections ψ x
    rw [hx, Pi.smul_apply, smul_comm]
  erw [he, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    show c ^ 2 = (n : ℝ) + 1 by unfold c; rw [Real.sq_sqrt (by positivity)]]
  exact occupation hf hs (exists_sections ψ).choose_spec hn

def moment (ψ : Wave E (n + 1)) (i : Fin (n + 1)) (p : Fin (n + 1) → E) :=
  ‖p i‖ ^ 2 * ‖ψ p‖ ^ 2

def kinetic (ψ : Wave E (n + 1)) :=
  ∑ i, ∫ p, moment ψ i p ∂configMeasure (volume : Measure E) (n + 1)

lemma same_moment (hs : Skew ψ) (i : Fin (n + 1)) :
    (∫ p, moment ψ i p ∂configMeasure (volume : Measure E) (n + 1)) =
    ∫ p, moment ψ 0 p ∂configMeasure (volume : Measure E) (n + 1) := by
  by_cases hi : i = 0
  · rw [hi]
  let σ := Equiv.swap i 0
  have he : MeasurableEmbedding (fun p : Fin (n + 1) → E => p ∘ σ) := by
    have hh : (fun p : Fin (n + 1) → E => p ∘ σ) =
        MeasurableEquiv.piCongrLeft (fun _ => E) σ.symm := by
      funext p j
      simpa using (MeasurableEquiv.piCongrLeft_apply_apply σ.symm
        (β := fun _ => E) p (σ j)).symm
    rw [hh]
    exact MeasurableEquiv.measurableEmbedding _
  rw [← (permuting (volume : Measure E) σ).integral_comp he (moment ψ i)]
  apply integral_congr_ae
  filter_upwards [hs i 0 hi] with p hp
  simp [moment, σ, hp]

private lemma first_coordinate
    (hi : Integrable (moment ψ 0) (configMeasure (volume : Measure E) (n + 1))) :
    Integrable (fun x => ‖x‖ ^ 2 * ‖sections ψ x‖ ^ 2) ∧
    (∫ x, ‖x‖ ^ 2 * ‖sections ψ x‖ ^ 2) =
      ∫ p, moment ψ 0 p ∂configMeasure (volume : Measure E) (n + 1) := by
  have he := ((split_preserving (volume : Measure E) n).symm _).integrable_comp_of_integrable hi
  have hu := he.integral_prod_left
  simp only [Function.comp_apply, join_apply] at hu
  have hs : (fun x => ∫ y, moment ψ 0 (Fin.cons x y)
      ∂configMeasure (volume : Measure E) n) =ᵐ[volume]
      (fun x => ‖x‖ ^ 2 * ‖sections ψ x‖ ^ 2) := by
    have hh : Sections ψ (sections ψ) := (exists_sections ψ).choose_spec
    filter_upwards [hh] with x hx
    rw [← real_inner_self_eq_norm_sq (x := sections ψ x), L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hx] with y hy
    simp [moment, hy]
  exact ⟨hu.congr hs, (integral_congr_ae hs.symm).trans (integral_split hi).symm⟩

lemma kinetic_eq (hs : Skew ψ)
    (hi : Integrable (moment ψ 0) (configMeasure (volume : Measure E) (n + 1))) :
    Integrable (fun x => ‖x‖ ^ 2 * ‖scaled ψ x‖ ^ 2) ∧
    (∫ x, ‖x‖ ^ 2 * ‖scaled ψ x‖ ^ 2) = kinetic ψ := by
  have he : (fun x => ‖x‖ ^ 2 * ‖scaled ψ x‖ ^ 2) =ᵐ[volume]
      fun x => ((n : ℝ) + 1) * (‖x‖ ^ 2 * ‖sections ψ x‖ ^ 2) := by
    filter_upwards [Lp.coeFn_smul (Real.sqrt ((n : ℝ) + 1)) (sections ψ)] with x hx
    simp only [scaled, hx, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)]
    ring
  obtain ⟨hu, hf⟩ := first_coordinate hi
  refine ⟨(hu.const_mul _).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul, hf, kinetic]
  simp_rw [fun i => same_moment hs i]
  simp [nsmul_eq_mul]

/-- The kinetic energy is measured in squared Fourier frequencies. With
the angular wave vector multiply both sides by (2π)². -/
theorem fermionic (hd : 0 < Module.finrank ℝ E) (hs : Skew ψ) (hn : ‖ψ‖ = 1)
    (hi : Integrable (moment ψ 0) (configMeasure (volume : Measure E) (n + 1))) :
    Integrable (fun x => density ψ x ^ (1 + exponent E)) ∧
      constant E * (∫ x, density ψ x ^ (1 + exponent E)) ≤ kinetic ψ := by
  obtain ⟨ha, he⟩ := kinetic_eq hs hi
  rw [← he]
  exact (pauli hs hn).rumin hd ha

theorem density_mass (hn : ‖ψ‖ = 1) :
    Integrable (density ψ) ∧ (∫ x, density ψ x) = (n : ℝ) + 1 := by
  refine ⟨(Lp.memLp (𝓕 (scaled ψ))).norm.integrable_sq, ?_⟩
  have he : ‖sections ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [← square_integral, ← real_inner_self_eq_norm_sq (x := ψ), L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    rw [integral_split (Lp.memLp ψ).norm.integrable_sq]
    apply integral_congr_ae
    have hh : Sections ψ (sections ψ) := (exists_sections ψ).choose_spec
    filter_upwards [hh] with x hx
    rw [← real_inner_self_eq_norm_sq (x := sections ψ x), L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx] with y hy
    simp [hy]
  unfold density rho
  rw [square_integral, Lp.norm_fourier_eq, scaled, norm_smul, mul_pow, he, hn, one_pow, mul_one,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]

end
end QM.ManyBody.LiebThirring
