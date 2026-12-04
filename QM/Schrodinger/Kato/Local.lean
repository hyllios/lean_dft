/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.Kato.Gauge
import ForMathlib.Analysis.WeightedBootstrap

/-!
# The uniform local estimate for the gauged eigenfunction (K6.0)

Stage K6.0 of the Kato regularity proposal (`git show
8f005a9:docs/proposals/kato-regularity-2026-11.md`) (blueprint `lem:kato-local`). The
`C¹` representative `φ` of `e^{-F_c} Re ψ` (or `Im ψ`) and its gradient are bounded near every
point `x₀` by a weighted `L²` norm centred at `x₀`, with constants independent of `x₀`.

## Main results

* `exists_local_bound_gaugePhi`.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

open MeasureTheory Set Filter Topology
open scoped Convolution

namespace QM.Schrodinger.Kato

variable {N K : ℕ} (Q : SpaceDQuantumSystem (N * 3)) (R : Fin K → R3) (Z : Fin K → ℝ)
  {ψ : SpaceDHilbertSpace (N * 3)} (P : PartMap)

lemma sq_eLpNorm_two {d : ℕ} {F : Type*} [NormedAddCommGroup F] {g : Space d → F}
    (hg : AEStronglyMeasurable g) :
    eLpNorm g 2 ^ 2 = ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := 2) two_ne_zero hg
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at h
  rw [h]
  congr 1
  funext x
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- **The uniform local estimate** (K6.0, weighted form). -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.exists_local_bound_gaugePhi (hN : 1 ≤ N) (hm : Q.m = (Constants.ℏ : ℝ) ^ 2)
    (hQ : Q.potential = molecularPotential R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ)))
    (hψH : ψ ∈ Q.hamiltonianOperator.closure.domain) {E : ℝ}
    (hE : Q.hamiltonianOperator.closure ⟨ψ, hψH⟩ = (E : ℂ) • ψ) :
    ∃ φ : Space (N * 3) → ℝ, ContDiff ℝ 1 φ ∧
      φ =ᵐ[volume] (fun x => Real.exp (-jastrowCut R Z x) * P.P (ψ x)) ∧
      MemLp φ 2 ∧ MemLp (fderiv ℝ φ) 2 ∧
      ∃ C c : ℝ, 0 < c ∧ ∀ x₀ x : Space (N * 3), ‖x - x₀‖ ≤ 1 →
        (|φ x| + ‖fderiv ℝ φ x‖) ^ 2 ≤
          C * ∫ y, Real.exp (-(c * ‖y - x₀‖)) * (φ y ^ 2 + ‖fderiv ℝ φ y‖ ^ 2) := by
  have hψ := Q.mem_kineticSA_domain_of_closure R Z hQ hψH
  have hn : 3 ≤ Module.finrank ℝ (Space (N * 3)) := by rw [Space.finrank_eq_dim]; omega
  obtain ⟨A, hA⟩ := Q.exists_ae_abs_gaugeSource_le R Z hψ P hQ E 1
  obtain ⟨hφG, hvG⟩ := Q.gauge_ae_eq_conv R Z P hN hm hQ hψ hψH hE one_pos
  have hu := memLp_gaugePhi R Z P (ψ := ψ)
  have hv := Q.memLp_gaugeV R Z hψ P
  have hfm := Q.aestronglyMeasurable_gaugeSource R Z hψ P hQ E 1
  obtain ⟨hC1, hfd, -⟩ := ForMathlib.bessel_regularity hn one_pos hu hv hfm hA hφG hvG
    (fun ζ hζ hζc w => Q.integral_gaugePhi_fderiv R Z hψ P hζ hζc w)
  set c : ℝ := Real.sqrt (1 / 2) / 2
  have hc0 : 0 < c := by positivity
  have hcl : c < Real.sqrt (1 / 2) := by
    have : 0 < Real.sqrt (1 / 2) := by positivity
    simp only [c]; linarith
  obtain ⟨C₀, hC₀, hbound⟩ := ForMathlib.weighted_bootstrap (le_trans (by norm_num) hn) hc0.le
    (ForMathlib.memLp_exp_mul_besselKernel hn one_pos hcl)
    (ForMathlib.memLp_exp_smul_besselGrad hn one_pos hcl) hu hv hfm hA hφG hvG
  set f := Q.gaugeSource R Z hψ P E 1
  set φ := f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ForMathlib.besselKernel 1
  set vt := f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] Space (N * 3) →L[ℝ] Space (N * 3))] ForMathlib.besselGrad 1
  have hD : fderiv ℝ φ = fun x => innerSL ℝ (vt x) := funext hfd
  have hDn : ∀ x, ‖fderiv ℝ φ x‖ = ‖vt x‖ := fun x => by rw [hD, innerSL_apply_norm]
  have hφ2 : MemLp φ 2 := hu.ae_eq hφG
  have hvt2 : MemLp vt 2 := hv.ae_eq hvG
  have hD2 : MemLp (fderiv ℝ φ) 2 := by
    rw [hD]; exact (innerSL ℝ).comp_memLp' hvt2
  refine ⟨φ, hC1, hφG.symm, hφ2, hD2, 2 * Real.exp (2 * c) * C₀.toReal ^ 2, 2 * c,
    by positivity, fun x₀ x hx => ?_⟩
  -- the weighted integrand
  set W : Space (N * 3) → ℝ := fun y =>
    Real.exp (-(2 * c * ‖y - x₀‖)) * (φ y ^ 2 + ‖fderiv ℝ φ y‖ ^ 2)
  have hWnn : ∀ y, 0 ≤ W y := fun y => by positivity
  have hWi : Integrable W := by
    refine (hφ2.integrable_sq.add (hD2.integrable_norm_pow two_ne_zero)).bdd_mul
      (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have : 0 ≤ 2 * c * ‖y - x₀‖ := by positivity
    linarith
  -- squared weighted norms
  set wt : Space (N * 3) → ℝ := fun y => Real.exp (-(c * ‖y - x₀‖))
  have hwt : Continuous wt := by fun_prop
  have hX : eLpNorm (fun y => wt y * gaugePhi R Z P (ψ := ψ) y) 2 ^ 2 +
      eLpNorm (fun y => wt y • Q.gaugeV R Z hψ P y) 2 ^ 2 = ENNReal.ofReal (∫ y, W y) := by
    have hm1 : AEMeasurable (fun x => ENNReal.ofReal (‖wt x * gaugePhi R Z P (ψ := ψ) x‖ ^ 2)) :=
      (((hwt.aestronglyMeasurable.mul hu.aestronglyMeasurable).aemeasurable.norm).pow_const
        2).ennreal_ofReal
    rw [sq_eLpNorm_two (g := fun y => wt y * gaugePhi R Z P (ψ := ψ) y)
        (hwt.aestronglyMeasurable.mul hu.aestronglyMeasurable),
      sq_eLpNorm_two (g := fun y => wt y • Q.gaugeV R Z hψ P y)
        (hwt.aestronglyMeasurable.smul hv.aestronglyMeasurable),
      ← lintegral_add_left' hm1, ofReal_integral_eq_lintegral_ofReal hWi
        (Filter.Eventually.of_forall hWnn)]
    refine lintegral_congr_ae ?_
    filter_upwards [hφG, hvG] with y h1 h2
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    simp only [W, wt, norm_mul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, h1, h2,
      ← hDn y, Real.norm_eq_abs, mul_pow, sq_abs, ← Real.exp_nat_mul (n := 2)]
    rw [show ((2 : ℕ) : ℝ) * -(c * ‖y - x₀‖) = -(2 * c * ‖y - x₀‖) by push_cast; ring]
    ring
  -- the bound at `x`
  set X := eLpNorm (fun y => wt y * gaugePhi R Z P (ψ := ψ) y) 2
  set Y := eLpNorm (fun y => wt y • Q.gaugeV R Z hψ P y) 2
  set S := |φ x| + ‖fderiv ℝ φ x‖
  have hSn : 0 ≤ S := by positivity
  have hS : ENNReal.ofReal S = ‖φ x‖ₑ + ‖vt x‖ₑ := by
    rw [ENNReal.ofReal_add (abs_nonneg _) (norm_nonneg _), hDn, ← Real.norm_eq_abs, ofReal_norm,
      ofReal_norm]
  have hexp : Real.exp (-c) ≤ Real.exp (-(c * ‖x - x₀‖)) := by
    rw [Real.exp_le_exp]; nlinarith
  have h1 : ENNReal.ofReal (Real.exp (-c) * S) ≤ C₀ * (X + Y) := by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, hS]
    exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hexp) le_rfl).trans (hbound x₀ x)
  have h2 : ENNReal.ofReal ((Real.exp (-c) * S) ^ 2) ≤
      ENNReal.ofReal (C₀.toReal ^ 2 * 2 * ∫ y, W y) := by
    rw [ENNReal.ofReal_pow (by positivity)]
    have hsq : (X + Y) ^ 2 ≤ 2 * (X ^ 2 + Y ^ 2) := by
      have := ENNReal.rpow_add_le_mul_rpow_add_rpow X Y (p := 2) one_le_two
      simp only [ENNReal.rpow_two] at this
      norm_num at this
      exact this
    calc ENNReal.ofReal (Real.exp (-c) * S) ^ 2 ≤ (C₀ * (X + Y)) ^ 2 := pow_le_pow_left' h1 2
      _ = C₀ ^ 2 * (X + Y) ^ 2 := mul_pow _ _ _
      _ ≤ C₀ ^ 2 * (2 * (X ^ 2 + Y ^ 2)) := mul_le_mul' le_rfl hsq
      _ = _ := by
          rw [hX, ← ENNReal.ofReal_toReal hC₀, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), mul_assoc, ENNReal.toReal_ofReal
              ENNReal.toReal_nonneg]
  have hWI : 0 ≤ ∫ y, W y := integral_nonneg hWnn
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  have he : Real.exp (2 * c) * Real.exp (-c) ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
  calc S ^ 2 = Real.exp (2 * c) * (Real.exp (-c) * S) ^ 2 := by
        rw [mul_pow, ← mul_assoc, he, one_mul]
    _ ≤ Real.exp (2 * c) * (C₀.toReal ^ 2 * 2 * ∫ y, W y) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = _ := by simp only [W]; ring

end QM.Schrodinger.Kato
