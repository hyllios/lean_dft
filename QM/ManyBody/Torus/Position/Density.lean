/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Position.Phys
import ForMathlib.Analysis.Fourier.TorusL1
import ForMathlib.Analysis.Fourier.TorusSobolevWeakGen

/-!
# The one-body density as a function on `Λ`

The paper (arXiv:2611.22942, Sec. 2, before Theorem 2.6) defines
`ρ_Ψ(x) := N ∫_{Λ^{N-1}} |Ψ(x, x₂, …, x_N)|² dx₂ ⋯ dx_N`.
Here this marginal is constructed on `Λ = (ℝ/ℤ)^D` from a function on `Λ^N = (ℝ/ℤ)^{N×D}`, and
identified with the momentum-space density `density Ψ` of `QM/ManyBody/Torus/Defs.lean`
(`ρ̂_Ψ(k) = N ∑_{p⃗} conj Ψ̂(p⃗) Ψ̂(p⃗ + k e₁)`) by Fubini, `density_eq_integral` and uniqueness of
Fourier coefficients in `L¹`. So "`density (Ψ t) = ρ t` as coefficients" is "`ρ_{Ψ(t)} = ρ(t)` as
functions, almost everywhere".

The variables `x₂, …, x_N` are the coordinates `(j, a)` with `j ≠ 0` (`RestIdx N D`); `glue x z`
is the configuration `(x, x₂, …, x_N)` with `x₁ = x`. For `N = 1` the torus `Λ^{N-1}` is a point
and `ρ_Ψ(x) = |Ψ(x)|²`.

All definitions and statements here are *pending approval* (`docs/AGENTS.md` §4).

## Main definitions and results

* `RestIdx`, `glue`, `marginal`: the marginal `x ↦ ∫_{Λ^{N-1}} F(x, x₂, …, x_N)`.
* `mFourierCoeff_marginal`: its Fourier coefficients are `∫_{Λ^N} e^{-ik·y₁} F(y) dy` (Fubini).
* `densityFn`: `ρ_Ψ` as a function on `Λ`; `integrable_densityFn`, `integral_densityFn`
  (`∫ ρ_Ψ = N ‖Ψ‖²`), `mFourierCoeff_densityFn` (its coefficients are `density Ψ`),
  `density_eq_iff_ae` (coefficients ⇔ functions a.e.).
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open MeasureTheory UnitAddTorus ForMathlib

variable {N D : ℕ} [NeZero N]

/-- The coordinates `(j, a)`, `j ≠ 0`, of particles `2, …, N`: `Λ^{N-1} = (ℝ/ℤ)^{RestIdx N D}`. -/
abbrev RestIdx (N D : ℕ) [NeZero N] := {j : Fin N // j ≠ 0} × Fin D

/-- The configuration `(x, x₂, …, x_N) ∈ Λ^N` with first particle at `x ∈ Λ` and the others given
by `z ∈ Λ^{N-1}`. -/
def glue (x : UnitAddTorus (Fin D)) (z : UnitAddTorus (RestIdx N D)) :
    UnitAddTorus (Fin N × Fin D) :=
  fun ja => if h : ja.1 = 0 then x ja.2 else z (⟨ja.1, h⟩, ja.2)

/-- The index split `Fin D ⊕ RestIdx N D ≃ Fin N × Fin D`: particle `1` and particles `2, …, N`. -/
def glueEquiv : Fin D ⊕ RestIdx N D ≃ Fin N × Fin D where
  toFun := Sum.elim (fun a => (0, a)) (fun ja => (ja.1.1, ja.2))
  invFun ja := if h : ja.1 = 0 then Sum.inl ja.2 else Sum.inr (⟨ja.1, h⟩, ja.2)
  left_inv i := by
    rcases i with a | ⟨⟨j, hj⟩, a⟩
    · simp
    · simp [hj]
  right_inv ja := by
    rcases ja with ⟨j, a⟩
    by_cases h : j = 0 <;> simp [h]

/-- `glue` as a measurable equivalence `Λ × Λ^{N-1} ≃ᵐ Λ^N`. -/
def glueMeq : UnitAddTorus (Fin D) × UnitAddTorus (RestIdx N D) ≃ᵐ UnitAddTorus (Fin N × Fin D) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin D ⊕ RestIdx N D => UnitAddCircle).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin N × Fin D => UnitAddCircle) glueEquiv)

theorem glueMeq_apply (p : UnitAddTorus (Fin D) × UnitAddTorus (RestIdx N D)) :
    glueMeq p = glue p.1 p.2 := by
  funext ja
  rcases ja with ⟨j, a⟩
  simp only [glueMeq, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.piCongrLeft_apply_eq_cast, cast_eq, glue]
  by_cases h : j = 0
  · subst h; simp [glueEquiv]
  · simp [glueEquiv, h]

/-- `glueMeq` is measure preserving. -/
theorem measurePreserving_glueMeq :
    MeasurePreserving glueMeq ((torusMeasure (Fin D)).prod (torusMeasure (RestIdx N D)))
      (torusMeasure (Fin N × Fin D)) :=
  (measurePreserving_piCongrLeft (α := fun _ : Fin N × Fin D => UnitAddCircle)
    (fun _ => AddCircle.haarAddCircle) glueEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (X := fun _ : Fin D ⊕ RestIdx N D => UnitAddCircle)
      fun _ => AddCircle.haarAddCircle)

/-- `glue` identifies `Λ × Λ^{N-1}` with `Λ^N`, measure-preservingly. -/
theorem measurePreserving_glue :
    MeasurePreserving (fun p : UnitAddTorus (Fin D) × UnitAddTorus (RestIdx N D) => glue p.1 p.2)
      ((torusMeasure (Fin D)).prod (torusMeasure (RestIdx N D)))
      (torusMeasure (Fin N × Fin D)) := by
  have h : (fun p : UnitAddTorus (Fin D) × UnitAddTorus (RestIdx N D) => glue p.1 p.2) =
      glueMeq := funext fun p => (glueMeq_apply p).symm
  rw [h]
  exact measurePreserving_glueMeq

/-- The first particle of `glue x z` is at `x`. -/
theorem proj_zero_glue (x : UnitAddTorus (Fin D)) (z : UnitAddTorus (RestIdx N D)) :
    proj 0 (glue x z) = x := by
  funext a
  simp [proj, glue]

/-- The marginal `x ↦ ∫_{Λ^{N-1}} F(x, x₂, …, x_N) dx₂ ⋯ dx_N` of a function on `Λ^N`. -/
noncomputable def marginal (F : UnitAddTorus (Fin N × Fin D) → ℂ) (x : UnitAddTorus (Fin D)) : ℂ :=
  ∫ z, F (glue x z) ∂torusMeasure (RestIdx N D)

/-- An integrable function on `Λ^N`, pulled back to `Λ × Λ^{N-1}` by `glue`, is integrable. -/
theorem integrable_comp_glue {F : UnitAddTorus (Fin N × Fin D) → ℂ}
    (hF : Integrable F (torusMeasure (Fin N × Fin D))) :
    Integrable (fun p : UnitAddTorus (Fin D) × UnitAddTorus (RestIdx N D) => F (glue p.1 p.2))
      ((torusMeasure (Fin D)).prod (torusMeasure (RestIdx N D))) :=
  measurePreserving_glue.integrable_comp_of_integrable hF

/-- Change of variables `Λ × Λ^{N-1} → Λ^N`. -/
theorem integral_comp_glue (F : UnitAddTorus (Fin N × Fin D) → ℂ) :
    ∫ p, F (glue p.1 p.2) ∂(torusMeasure (Fin D)).prod (torusMeasure (RestIdx N D)) =
      ∫ y, F y ∂torusMeasure (Fin N × Fin D) := by
  simp only [← glueMeq_apply]
  exact measurePreserving_glueMeq.integral_comp' F

/-- The marginal of an integrable function is integrable on `Λ` (Fubini). -/
theorem integrable_marginal {F : UnitAddTorus (Fin N × Fin D) → ℂ}
    (hF : Integrable F (torusMeasure (Fin N × Fin D))) :
    Integrable (marginal F) (torusMeasure (Fin D)) := by
  exact (integrable_comp_glue hF).integral_prod_left

/-- `∫_Λ (∫_{Λ^{N-1}} F) = ∫_{Λ^N} F` (Fubini). -/
theorem integral_marginal {F : UnitAddTorus (Fin N × Fin D) → ℂ}
    (hF : Integrable F (torusMeasure (Fin N × Fin D))) :
    ∫ x, marginal F x ∂torusMeasure (Fin D) = ∫ y, F y ∂torusMeasure (Fin N × Fin D) := by
  rw [← integral_comp_glue, integral_prod _ (integrable_comp_glue hF)]
  rfl

/-- Marginals of a.e. equal functions are a.e. equal. -/
theorem marginal_congr_ae {F G : UnitAddTorus (Fin N × Fin D) → ℂ}
    (h : F =ᵐ[torusMeasure (Fin N × Fin D)] G) :
    marginal F =ᵐ[torusMeasure (Fin D)] marginal G := by
  have h1 := measurePreserving_glue.quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with x hx
  exact integral_congr_ae hx

/-- **Fourier coefficients of a marginal**: `(∫_{Λ^{N-1}} F)^(k) = ∫_{Λ^N} e^{-ik·y₁} F(y) dy`,
`k = 2πm`, `y₁ = proj 0 y` (Fubini). -/
theorem mFourierCoeff_marginal {F : UnitAddTorus (Fin N × Fin D) → ℂ}
    (hF : Integrable F (torusMeasure (Fin N × Fin D))) (m : Mom D) :
    mFourierCoeff (marginal F) m =
      ∫ y, mFourier (-m) (proj 0 y) * F y ∂torusMeasure (Fin N × Fin D) := by
  set E : C(UnitAddTorus (Fin N × Fin D), ℂ) :=
    (mFourier (-m)).comp ⟨proj 0, continuous_proj 0⟩ with hE
  have hEF : Integrable (fun y => E y * F y) (torusMeasure (Fin N × Fin D)) :=
    integrable_cont_mul E hF
  have h1 := integral_prod _ (integrable_comp_glue hEF)
  have h2 := integral_comp_glue (fun y => E y * F y)
  rw [h2] at h1
  rw [show (∫ y, mFourier (-m) (proj 0 y) * F y ∂torusMeasure (Fin N × Fin D)) =
    ∫ y, E y * F y ∂torusMeasure (Fin N × Fin D) from rfl, h1, mFourierCoeff]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [marginal, smul_eq_mul, hE, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    proj_zero_glue]
  exact (integral_const_mul _ _).symm

/-! ## The density -/

/-- **The one-body density as a function on `Λ`** (paper, before Theorem 2.6):
`ρ_Ψ(x) = N ∫_{Λ^{N-1}} |Ψ(x, x₂, …, x_N)|² dx₂ ⋯ dx_N`. Applied to an `L²` class through its
coercion to a function; changing the representative changes `ρ_Ψ` on a null set only
(`densityFn_congr_ae`). -/
noncomputable def densityFn (ψ : UnitAddTorus (Fin N × Fin D) → ℂ) (x : UnitAddTorus (Fin D)) :
    ℝ :=
  N * ∫ z, ‖ψ (glue x z)‖ ^ 2 ∂torusMeasure (RestIdx N D)

/-- `ρ_Ψ` through the complex marginal of `|Ψ|²`. -/
theorem ofReal_densityFn (ψ : UnitAddTorus (Fin N × Fin D) → ℂ) (x : UnitAddTorus (Fin D)) :
    (densityFn ψ x : ℂ) = N * marginal (fun y => ((‖ψ y‖ ^ 2 : ℝ) : ℂ)) x := by
  rw [densityFn, marginal, Complex.ofReal_mul, integral_complex_ofReal]
  rfl

omit [NeZero N] in
/-- `|Ψ|² ∈ L¹(Λ^N)` for `Ψ ∈ L²(Λ^N)`. -/
theorem integrable_normSq_torusL2 (ψ : TorusL2 (Fin N × Fin D)) :
    Integrable (fun y => ((‖ψ y‖ ^ 2 : ℝ) : ℂ)) (torusMeasure (Fin N × Fin D)) :=
  ((Lp.memLp ψ).integrable_norm_pow (p := 2) (by norm_num)).ofReal

/-- `ρ_Ψ ≥ 0`. -/
theorem densityFn_nonneg (ψ : UnitAddTorus (Fin N × Fin D) → ℂ) (x : UnitAddTorus (Fin D)) :
    0 ≤ densityFn ψ x :=
  mul_nonneg (Nat.cast_nonneg N) (integral_nonneg fun _ => sq_nonneg _)

/-- `ρ_Ψ` depends only on the `L²` class of `Ψ`, up to a null set. -/
theorem densityFn_congr_ae {ψ φ : UnitAddTorus (Fin N × Fin D) → ℂ}
    (h : ψ =ᵐ[torusMeasure (Fin N × Fin D)] φ) :
    densityFn ψ =ᵐ[torusMeasure (Fin D)] densityFn φ := by
  have h1 : (fun y => ((‖ψ y‖ ^ 2 : ℝ) : ℂ)) =ᵐ[torusMeasure (Fin N × Fin D)]
      fun y => ((‖φ y‖ ^ 2 : ℝ) : ℂ) := h.mono fun y hy => by simp only [hy]
  filter_upwards [marginal_congr_ae h1] with x hx
  have := ofReal_densityFn ψ x
  rw [hx, ← ofReal_densityFn φ x] at this
  exact_mod_cast this

/-- `ρ_Ψ ∈ L¹(Λ)` for `Ψ ∈ L²(Λ^N)`. -/
theorem integrable_densityFn (ψ : TorusL2 (Fin N × Fin D)) :
    Integrable (densityFn ψ) (torusMeasure (Fin D)) := by
  have h := ((integrable_marginal (integrable_normSq_torusL2 ψ)).const_mul (N : ℂ)).re
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  change (↑N * marginal (fun y => ((‖ψ y‖ ^ 2 : ℝ) : ℂ)) x).re = densityFn ψ x
  rw [← ofReal_densityFn, Complex.ofReal_re]

/-- `∫_Λ ρ_Ψ = N ‖Ψ‖²_{L²}`. -/
theorem integral_densityFn (ψ : TorusL2 (Fin N × Fin D)) :
    ∫ x, densityFn ψ x ∂torusMeasure (Fin D) = N * ‖ψ‖ ^ 2 := by
  have hL2 : ∫ y, ‖ψ y‖ ^ 2 ∂torusMeasure (Fin N × Fin D) = ‖ψ‖ ^ 2 := by
    conv_lhs => rw [← ofCoeff_mFourierCoeff ψ]
    rw [integral_norm_sq_ofCoeff, norm_sq_eq_tsum_mFourierCoeff]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [ofReal_densityFn]
  rw [integral_const_mul, integral_marginal (integrable_normSq_torusL2 ψ), integral_complex_ofReal,
    hL2]
  push_cast
  ring

/-- **The density function has Fourier coefficients `density Ψ`**:
`(ρ_Ψ)^(k) = N ∑_{p⃗} conj Ψ̂(p⃗) Ψ̂(p⃗ + k e₁)`. (Fubini, `mFourierCoeff_marginal`, and
`density_eq_integral`.) -/
theorem mFourierCoeff_densityFn (Ψ : Wf N D) (hΨ : MemL2N Ψ) (m : Mom D) :
    mFourierCoeff (fun x => (densityFn (wfToL2 Ψ hΨ) x : ℂ)) m = density Ψ m := by
  rw [density_eq_integral Ψ hΨ m, ← mFourierCoeff_marginal (integrable_normSq_torusL2 _) m,
    mFourierCoeff, mFourierCoeff, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [ofReal_densityFn, smul_eq_mul]
  ring

/-- **Coefficients versus functions**: for `Ψ ∈ L²(Λ^N)` and `ρ ∈ L²(Λ)` given by coefficients,
`density Ψ = ρ` iff `ρ_Ψ = ρ` almost everywhere on `Λ` (uniqueness of Fourier coefficients in
`L¹`; `ρ_Ψ` is only known to be in `L¹` here). -/
theorem density_eq_iff_ae (Ψ : Wf N D) (hΨ : MemL2N Ψ) (ρ : Fn D) (hρ : MemL2 ρ) :
    density Ψ = ρ ↔
      (fun x => (densityFn (wfToL2 Ψ hΨ) x : ℂ)) =ᵐ[torusMeasure (Fin D)] fnToL2 ρ hρ := by
  have hint : Integrable (fun x => (densityFn (wfToL2 Ψ hΨ) x : ℂ)) (torusMeasure (Fin D)) :=
    (integrable_densityFn _).ofReal
  constructor
  · intro h
    refine ae_eq_of_mFourierCoeff_eq hint (integrable_torusL2 _) fun m => ?_
    rw [mFourierCoeff_densityFn, h, mFourierCoeff_fnToL2]
  · intro h
    funext m
    rw [← mFourierCoeff_densityFn Ψ hΨ m, mFourierCoeff_congr_ae h, mFourierCoeff_fnToL2]

end QM.ManyBody.Torus
