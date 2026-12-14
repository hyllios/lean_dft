/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.GroundModulus
import DFT.Continuum.Coulomb.NuclearDensity
import ForMathlib.Analysis.Sobolev.PositiveBarrier
import QM.Schrodinger.HVZ.Ground

/-!
# Wilson reconstruction for unrestricted molecular ground states

## Main results

* `unrestricted_ground_density` proves that every normalized unrestricted ground
  eigenstate has a nowhere-zero continuous representative and a strictly positive
  Coulombic density.
* `exists_coulombic_ground_density` supplies such a state under the binding
  condition on total nuclear charge.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato
open MeasureTheory SchwartzMap Filter Topology ForMathlib
open scoped Laplacian ContDiff

namespace DFT.Continuum.Coulomb

variable {N K : ℕ} (R : Fin K → R3) (Z : Fin K → ℝ)
local notation "Q" => molecule N R Z
local notation "X" => Space (N * 3)
local notation "e₀" => molEnergy N R Z

-- The continuous representative and the L² gauge must have the same derivative.
private lemma gauge_regular (hN : 1 ≤ N) (q : (Q).hamiltonianOperator.closure.domain)
    (hq : (Q).hamiltonianOperator.closure q = (e₀ : ℂ) • q.val)
    (ht : q.val ∈ (Q).kineticSA.domain) {u : X → ℝ} (hu : Continuous u)
    (huq : gaugePhi R Z PartMap.re (ψ := q.val) =ᵐ[volume] u) :
    ContDiff ℝ 1 u ∧ ∀ᵐ x, ‖(Q).gaugeV R Z ht PartMap.re x‖ = ‖fderiv ℝ u x‖ := by
  have hn : 3 ≤ Module.finrank ℝ (X) := by rw [Space.finrank_eq_dim]; omega
  obtain ⟨A, hA⟩ := (Q).exists_ae_abs_gaugeSource_le R Z ht PartMap.re rfl e₀ 1
  obtain ⟨hφ, hv⟩ := (Q).gauge_ae_eq_conv R Z PartMap.re hN rfl rfl ht q.property hq one_pos
  obtain ⟨hc, hd, _⟩ := bessel_regularity hn one_pos (memLp_gaugePhi R Z PartMap.re)
    ((Q).memLp_gaugeV R Z ht PartMap.re)
    ((Q).aestronglyMeasurable_gaugeSource R Z ht PartMap.re rfl e₀ 1) hA hφ hv
    (fun g hg hs w => (Q).integral_gaugePhi_fderiv R Z ht PartMap.re hg hs w)
  rw [Measure.eq_of_ae_eq (huq.symm.trans hφ) hu hc.continuous]
  refine ⟨hc, ?_⟩
  filter_upwards [hv] with x hx
  rw [hd, hx, innerSL_apply_norm]

private lemma gauge_positive (hN : 1 ≤ N) (q : (Q).hamiltonianOperator.closure.domain)
    (hq : (Q).hamiltonianOperator.closure q = (e₀ : ℂ) • q.val)
    {u : X → ℝ} (hu : Continuous u) (huq : gaugePhi R Z PartMap.re (ψ := q.val) =ᵐ[volume] u)
    (hn : ∀ x, 0 ≤ u x) {c : X} (hc : 0 < u c) (z : X) : 0 < u z := by
  have ht := (Q).mem_kineticSA_domain_of_closure R Z rfl q.property
  obtain ⟨hd, hv⟩ := gauge_regular R Z hN q hq ht hu huq
  obtain ⟨A, hA⟩ := (Q).exists_ae_abs_gaugeSource_le R Z ht PartMap.re rfl e₀ 0
  let F := (Q).gaugeSource R Z ht PartMap.re e₀ 0
  refine positive_of_weak_laplacian_le hd hn hc (C := 2 * |A|) (by positivity) ?_ z
  intro g hg hs hg0
  let s : 𝓢(X, ℝ) := hs.toSchwartzMap hg
  have he : (∫ x, (-(1 / 2) * Δ g x + 0 * g x) * gaugePhi R Z PartMap.re (ψ := q.val) x) =
      ∫ x, g x * F x := (Q).integral_gauge_eq R Z ht PartMap.re rfl rfl q.property hq 0 s
  have hi : Integrable fun x => g x * F x :=
    (s.memLp 2).integrable_mul ((Q).memLp_gaugeSource R Z ht PartMap.re rfl e₀ 0)
  have he' : (∫ x, Δ g x * u x) = ∫ x, -2 * (g x * F x) := by
    have hu' : (∫ x, Δ g x * gaugePhi R Z PartMap.re (ψ := q.val) x) =
        ∫ x, Δ g x * u x := by
      apply integral_congr_ae
      filter_upwards [huq] with x hx
      rw [hx]
    simp only [zero_mul, add_zero, mul_assoc, integral_const_mul] at he
    rw [← hu', integral_const_mul, ← he]
    ring
  rw [he']
  have hb : Continuous (fun x => 2 * |A| * (u x + ‖fderiv ℝ u x‖)) :=
    continuous_const.mul (hu.add (hd.continuous_fderiv one_ne_zero).norm)
  apply integral_mono_ae (hi.const_mul _) ((hg.continuous.mul hb).integrable_of_hasCompactSupport
    (hs.mul_right))
  filter_upwards [hA, hv, huq] with x hf hx hu'
  rw [hx, hu', Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hn x)] at hf
  have hh : -F x ≤ |A| * (u x + ‖fderiv ℝ u x‖) :=
    (neg_le_abs _).trans (hf.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (add_nonneg (hn x) (norm_nonneg _))))
  rw [Pi.mul_apply]
  linarith only [mul_le_mul_of_nonneg_left hh (hg0 x)]

/-- For an unrestricted ground eigenfunction, the modulus is positive even on
the electron-nucleus coincidence sets. The density satisfies all Wilson hypotheses. -/
theorem unrestricted_ground_density (hN : 1 ≤ N) (hR : Function.Injective R)
    (hZ : ∀ k, 0 < Z k) (p : (Q).hamiltonianOperator.closure.domain)
    (hp : (Q).hamiltonianOperator.closure p = (e₀ : ℂ) • p.val) (hn : ‖p.val‖ = 1) :
    ∃ u : X → ℂ, Continuous u ∧ (p.val : X → ℂ) =ᵐ[volume] u ∧
      (∀ x, u x ≠ 0) ∧ (∀ r, 0 < oneDensity u r) ∧
      IsCoulombicDensity (oneDensity u) N R Z := by
  obtain ⟨u, hu, hae, _, hs, _⟩ :=
    (Q).steiner_cusp R Z hN rfl rfl hR p.property hp
  obtain ⟨q, hq, _, he⟩ := ground_modulus R Z p hp
  let φ : X → ℝ := fun x => Real.exp (-jastrowCut R Z x) * ‖u x‖
  have hc : Continuous φ := (Real.continuous_exp.comp (continuous_jastrowCut R Z).neg).mul hu.norm
  have hφ : gaugePhi R Z PartMap.re (ψ := q.val) =ᵐ[volume] φ := by
    filter_upwards [hae, hq] with x hx hy
    change Real.exp _ * (q.val x).re = _
    rw [hy, hx, Complex.ofReal_re]
  have hex : ∃ c, u c ≠ 0 := by
    by_contra! h
    have hz : p.val = 0 := by
      apply Lp.ext
      filter_upwards [hae, Lp.coeFn_zero (E := ℂ) (p := 2)
        (μ := (volume : Measure (X)))] with x hx h0
      rw [hx, h, h0]; rfl
    simp [hz] at hn
  obtain ⟨c, hcu⟩ := hex
  have hpos : ∀ x, 0 < φ x := gauge_positive R Z hN q he hc hφ
    (fun x => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (c := c) (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hcu))
  have hne (x) : u x ≠ 0 := fun hx => by simpa [φ, hx] using hpos x
  let i : Fin N := ⟨0, hN⟩
  have witness (r : R3) : ∃ (j : Fin N) (x : X), pos j x = r ∧ u x ≠ 0 :=
    ⟨i, embedPos i r 0, pos_embedPos_self i r 0, hne _⟩
  exact ⟨u, hu, hae, hne, fun r => (oneDensity_pos_iff hu r (fun j => hs j r)).mpr (witness r),
    (isCoulombicDensity_iff R Z hN hR hZ p hp hn hu hae).mpr (fun k => witness (R k))⟩

/-- If the sum of nuclear charges exceeds the number of other electrons,
a normalized unrestricted ground state exists and Wilson reconstructs its potential. -/
theorem exists_coulombic_ground_density (n : ℕ) (hR : Function.Injective R)
    (hZ : ∀ k, 0 < Z k) (hbind : (n : ℝ) < ∑ k, Z k) :
    ∃ p : (molecule (n + 1) R Z).hamiltonianOperator.closure.domain,
      ‖p.val‖ = 1 ∧ (molecule (n + 1) R Z).hamiltonianOperator.closure p =
        (molEnergy (n + 1) R Z : ℂ) • p.val ∧
      ∃ u : Space ((n + 1) * 3) → ℂ, Continuous u ∧
        (p.val : Space ((n + 1) * 3) → ℂ) =ᵐ[volume] u ∧
        IsCoulombicDensity (oneDensity u) (n + 1) R Z := by
  obtain ⟨p, hn, hp⟩ := molecule_ground_state R Z n hbind
  obtain ⟨u, hu, hae, _, _, hw⟩ := unrestricted_ground_density R Z (by omega) hR hZ p hp hn
  exact ⟨p, hn, hp, u, hu, hae, hw⟩

end DFT.Continuum.Coulomb
