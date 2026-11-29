/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusSobolevWeak
import ForMathlib.Analysis.Fourier.TorusL1

/-!
# Test functions on the torus: Fourier coefficients and pairing with `L¹` functions

For a smooth `1`-periodic test function `ψ` on `ℝ^d` (`IsTorusTest`):
* its box Fourier coefficients are absolutely summable (for `d = Fin D`), by integrating by parts
  `2k` times in each direction (`summable_norm_boxCoeff`);
* the pairing of `ψ` with an integrable function `f` on the torus is given by the coefficients,
  `∫_box f ψ = ∑ₙ ψ̂(-n) f̂(n)` (`integral_box_mul_eq_tsum_of_integrable`), extending the
  `L²` statement `integral_box_mul_eq_tsum` of `TorusDeriv.lean` to `L¹`.

The second point rests on the box representative `boxRepr t ∈ (0,1]^d` of a point of the torus,
through which `ψ` is a bounded measurable function on the torus with Fourier coefficients
`boxCoeff ψ`.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

namespace ForMathlib

open MeasureTheory UnitAddTorus Complex
open scoped ComplexConjugate

variable {d : Type*} [Fintype d]

/-- The representative in the unit box `(0,1]^d` of a point of the torus. -/
noncomputable def boxRepr (t : UnitAddTorus d) : d → ℝ :=
  (measurableEquivPiIoc (0 : d → ℝ) t).1

omit [Fintype d] in
theorem measurable_boxRepr : Measurable (boxRepr (d := d)) :=
  measurable_subtype_coe.comp (measurableEquivPiIoc (0 : d → ℝ)).measurable

theorem boxRepr_mem (t : UnitAddTorus d) : boxRepr t ∈ torusBox d := by
  intro i
  have h := (measurableEquivPiIoc (0 : d → ℝ) t).2 i
  simp only [Pi.zero_apply, zero_add] at h
  exact h

theorem boxRepr_torusProj {x : d → ℝ} (hx : x ∈ torusBox d) : boxRepr (torusProj x) = x := by
  have h : torusProj x =
      (measurableEquivPiIoc (0 : d → ℝ)).symm ⟨x, by simpa [torusBox] using hx⟩ := rfl
  rw [boxRepr, h, MeasurableEquiv.apply_symm_apply]

/-- Box integrals of `F ∘ torusProj` against `ψ` are torus integrals against `ψ ∘ boxRepr`. -/
theorem integral_box_eq_torus (F : UnitAddTorus d → ℂ) (ψ : (d → ℝ) → ℂ) :
    ∫ x in torusBox d, F (torusProj x) * ψ x =
      ∫ t, F t * ψ (boxRepr t) ∂torusMeasure d := by
  rw [integral_torusMeasure_eq_box]
  refine setIntegral_congr_fun measurableSet_torusBox fun x hx => ?_
  change F (torusProj x) * ψ x = F (torusProj x) * ψ (boxRepr (torusProj x))
  rw [boxRepr_torusProj hx]

/-- `|f̂(n)| ≤ ‖f‖_{L¹}` on the torus. -/
theorem norm_mFourierCoeff_le (f : UnitAddTorus d → ℂ) (n : d → ℤ) :
    ‖mFourierCoeff f n‖ ≤ ∫ t, ‖f t‖ ∂torusMeasure d := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have h1 : ‖mFourier (-n) t‖ = 1 := by
    rw [mFourier_neg, RCLike.norm_conj]
    simp [mFourier, fourier_apply, Circle.norm_coe]
  simp only [smul_eq_mul, norm_mul, h1, one_mul]

/-- `|boxCoeff χ n| ≤ ∫_box |χ|`. -/
theorem norm_boxCoeff_le (χ : (d → ℝ) → ℂ) (n : d → ℤ) :
    ‖boxCoeff χ n‖ ≤ ∫ x in torusBox d, ‖χ x‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h1 : ‖mFourier (-n) (torusProj x)‖ = 1 := by
    rw [mFourier_neg, RCLike.norm_conj]
    simp [mFourier, fourier_apply, Circle.norm_coe]
  simp only [norm_mul, h1, one_mul]

/-- A continuous `ψ` on `ℝ^d` is, through `boxRepr`, a bounded measurable function on the torus
whose Fourier coefficients are `boxCoeff ψ`. -/
theorem mFourierCoeff_comp_boxRepr (ψ : (d → ℝ) → ℂ) (n : d → ℤ) :
    mFourierCoeff (fun t => ψ (boxRepr t)) n = boxCoeff ψ n := by
  rw [boxCoeff]
  have h := integral_box_eq_torus (fun t => mFourier (-n) t) ψ
  rw [h]
  rfl

/-- A continuous `ψ` on `ℝ^d`, through `boxRepr`, is integrable on the torus. -/
theorem integrable_comp_boxRepr {ψ : (d → ℝ) → ℂ} (hψ : Continuous ψ) :
    Integrable (fun t => ψ (boxRepr t)) (torusMeasure d) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : d => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  refine Integrable.of_bound (hψ.measurable.comp measurable_boxRepr).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun t => hC _ fun i _ => Set.Ioc_subset_Icc_self
      (boxRepr_mem t i))

/-- **Pairing with an integrable function**: for `ψ` continuous on `ℝ^d` with absolutely summable
box coefficients and `f ∈ L¹` of the torus, `∫_box f ψ = ∑ₙ ψ̂(-n) f̂(n)`. -/
theorem integral_box_mul_eq_tsum_of_integrable {f : UnitAddTorus d → ℂ}
    (hf : Integrable f (torusMeasure d)) {ψ : (d → ℝ) → ℂ} (hψ : Continuous ψ)
    (hs : Summable fun n => ‖boxCoeff ψ n‖) :
    ∫ x in torusBox d, f (torusProj x) * ψ x = ∑' n, boxCoeff ψ (-n) * mFourierCoeff f n := by
  have hsc : Summable (boxCoeff ψ) := hs.of_norm
  set F := contOfCoeff (boxCoeff ψ) hsc with hF
  have hae : (fun t => ψ (boxRepr t)) =ᵐ[torusMeasure d] F :=
    ae_eq_of_mFourierCoeff_eq (integrable_comp_boxRepr hψ)
      (F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun n => by
        rw [mFourierCoeff_comp_boxRepr, hF, mFourierCoeff_contOfCoeff]
  rw [integral_box_eq_torus]
  have h1 : ∫ t, f t * ψ (boxRepr t) ∂torusMeasure d = ∫ t, F t * f t ∂torusMeasure d :=
    integral_congr_ae (hae.mono fun t ht => by
      change f t * ψ (boxRepr t) = F t * f t
      rw [show ψ (boxRepr t) = F t from ht, mul_comm])
  rw [h1, ← integralMulCLM_apply f hf, hF, contOfCoeff, ContinuousLinearMap.map_tsum _
    (summable_smul_mFourier hsc)]
  rw [← (Equiv.neg (d → ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.neg_apply, map_smul, smul_eq_mul, integralMulCLM_apply]
  congr 1

end ForMathlib

namespace DFT.Continuum.Torus.TDDFT

open MeasureTheory UnitAddTorus ForMathlib Complex

variable {D : ℕ}

/-- `|(2πi nₐ)^{2k} ψ̂(n)| = kPow (k eₐ) n |ψ̂(n)|`. -/
theorem norm_boxCoeff_pderivList_replicate {φ : (Fin D → ℝ) → ℂ} (hφ : IsTorusTest φ)
    (a : Fin D) (k : ℕ) (n : Mom D) :
    ‖boxCoeff (pderivList (List.replicate (2 * k) a) φ) n‖ =
      kPow (Pi.single a k) n * ‖boxCoeff φ n‖ := by
  rw [boxCoeff_pderivList hφ, List.map_replicate, List.prod_replicate, norm_mul, norm_pow,
    kPow_single]
  congr 1
  rw [pow_mul]
  congr 1
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Complex.norm_intCast, Real.norm_eq_abs, Complex.norm_ofNat, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- **Coefficients of a test function are absolutely summable** on `ℤ^D`. -/
theorem summable_norm_boxCoeff {φ : (Fin D → ℝ) → ℂ} (hφ : IsTorusTest φ) :
    Summable fun n : Mom D => ‖boxCoeff φ n‖ := by
  set k : ℕ := D + 1 with hk
  have hk0 : 0 < k := Nat.succ_pos D
  set B0 : ℝ := ∫ x in torusBox (Fin D), ‖φ x‖ with hB0
  set Ba : Fin D → ℝ := fun a =>
    ∫ x in torusBox (Fin D), ‖pderivList (List.replicate (2 * k) a) φ x‖ with hBa
  set C : ℝ := 2 ^ k * (B0 + (D : ℝ) ^ k * ∑ a, Ba a) with hC
  have hbound : ∀ n : Mom D, ‖boxCoeff φ n‖ ≤ C * (1 + kSq n) ^ (-(k : ℝ)) := by
    intro n
    have h0 : ‖boxCoeff φ n‖ ≤ B0 := norm_boxCoeff_le φ n
    have ha : ∀ a, kPow (Pi.single a k) n * ‖boxCoeff φ n‖ ≤ Ba a := fun a => by
      rw [← norm_boxCoeff_pderivList_replicate hφ a k n]
      exact norm_boxCoeff_le _ n
    have hK := kSq_pow_le hk0 n
    have hKn := kSq_nonneg n
    have hnn := norm_nonneg (boxCoeff φ n)
    have hsum : kSq n ^ k * ‖boxCoeff φ n‖ ≤ (D : ℝ) ^ k * ∑ a, Ba a := by
      calc kSq n ^ k * ‖boxCoeff φ n‖
          ≤ ((D : ℝ) ^ k * ∑ a, kPow (Pi.single a k) n) * ‖boxCoeff φ n‖ :=
            mul_le_mul_of_nonneg_right hK hnn
        _ = (D : ℝ) ^ k * ∑ a, kPow (Pi.single a k) n * ‖boxCoeff φ n‖ := by
            rw [mul_assoc, Finset.sum_mul]
        _ ≤ (D : ℝ) ^ k * ∑ a, Ba a :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ha a) (by positivity)
    have hpos : 0 < (1 + kSq n) ^ k := by positivity
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ hpos]
    calc ‖boxCoeff φ n‖ * (1 + kSq n) ^ k
        ≤ ‖boxCoeff φ n‖ * (2 ^ k * (1 + kSq n ^ k)) :=
          mul_le_mul_of_nonneg_left (one_add_pow_le hKn k) hnn
      _ = 2 ^ k * (‖boxCoeff φ n‖ + kSq n ^ k * ‖boxCoeff φ n‖) := by ring
      _ ≤ C := by
          rw [hC]
          gcongr
  have hD : (D : ℝ) < 2 * (k : ℝ) := by
    rw [hk]
    push_cast
    linarith
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound
    ((summable_bracket_rpow_neg hD).mul_left C)

end DFT.Continuum.Torus.TDDFT
