/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TDDFT.RingPhaseDerivative
import DFT.Continuum.Torus.TDDFT.RingWeakProduct

/-!
# The physical current under a spatial gauge transformation

Differentiating the many-body phase gives a one-particle contribution to the
paramagnetic current. It is canceled by the change of the vector potential.
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open Complex ForMathlib UnitAddTorus MeasureTheory Filter Set
open scoped ComplexConjugate

variable {N : ℕ}

private noncomputable def phaseSlope (χ β : C(UnitAddTorus (Fin 1), ℝ)) (r : Fin N) :
    C(UnitAddTorus (Fin N × Fin 1), ℂ) :=
  ⟨fun y => phaseMultiplier χ y * (I * (β (proj r y) : ℂ)), (phaseMultiplier χ).continuous.mul
    (continuous_const.mul (continuous_ofReal.comp (β.continuous.comp (continuous_proj r))))⟩

private theorem derivativeMultiplier (χ β : C(UnitAddTorus (Fin 1), ℝ))
    (h : ∀ s, HasDerivAt (fun z => χ (coordinate z)) (β (coordinate s)) s) (j : Fin N) :
    let μ := torusMeasure (Fin N × Fin 1)
    HasWeakDeriv (j,0) ((phaseMultiplier χ).toLp 2 μ ℂ) ((phaseSlope χ β j).toLp 2 μ ℂ) := by
  intro μ
  let P r := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N × Fin 1 => ℝ) (r,0)
  let f s := χ (coordinate s)
  let S (y : Fin N × Fin 1 → ℝ) := ∑ r, f (P r y)
  let M := phaseMultiplier (N := N) χ
  let D := phaseSlope χ β j
  have cd : ContDiff ℝ 1 f := contDiff_one_iff_deriv.mpr
    ⟨fun s => (h s).differentiableAt, by
      change Continuous (deriv (fun s => χ (coordinate s)))
      simp_rw [funext fun s => (h s).deriv]
      exact β.continuous.comp continuous_coordinate⟩
  have cp (y : Fin N × Fin 1 → ℝ) r : coordinate (P r y) = proj r (torusProj y) := by
    funext i; fin_cases i; rfl
  have e : (fun y => exp ((S y : ℂ)*I)) = M ∘ torusProj := by
    funext y
    simp only [M,phaseMultiplier,Function.comp_apply,ContinuousMap.coe_mk,S,f,cp]
  have cs : ContDiff ℝ 1 S := ContDiff.sum fun r _ => cd.comp (P r).contDiff
  have cm : ContDiff ℝ 1 (M ∘ torusProj) := e ▸
    (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp cs).mul contDiff_const))
  have derivM : pderiv (j,0) (M ∘ torusProj) = D ∘ torusProj := by
    funext x
    have ds := HasFDerivAt.fun_sum (u := Finset.univ) (fun r _ =>
      (h (P r x)).hasFDerivAt.comp x (P r).hasFDerivAt)
    have der := (((Complex.ofRealCLM.hasFDerivAt.comp x ds).mul_const I).cexp)
    rw [← e, pderiv]
    change fderiv ℝ (fun y => exp ((S y : ℂ)*I)) x _ = _
    rw [show fderiv ℝ (fun y => exp ((S y : ℂ)*I)) x = _ from der.fderiv]
    simp [D,phaseSlope,phaseMultiplier,P,
      Pi.single_apply, Finset.sum_ite_eq', mul_comm]
    have cp' r : coordinate (x (r,0)) = proj r (torusProj x) := cp x r
    simp only [cp']
  rw [hasWeakDeriv_iff]
  intro k
  have law := boxCoeff_pderiv_of_contDiff_one cm (j,0) (fun x => congrArg M
    (torusProj_add_single x (j,0))) k
  rw [derivM] at law
  exact (mFourierCoeff_toLp D k).trans ((boxCoeff_comp_torusProj D k).symm.trans
    (law.trans (congrArg (_ * ·) ((boxCoeff_comp_torusProj M k).trans (mFourierCoeff_toLp M k).symm))))

private theorem cont_mul_mem (F : C(UnitAddTorus (Fin N × Fin 1), ℂ)) (ψ : State N) :
    MemLp (fun y => F y * ψ y) 2 (torusMeasure (Fin N × Fin 1)) := by
  apply (Lp.memLp ψ).of_le_mul (c := ‖F‖) (F.continuous.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable ψ))
  exact Eventually.of_forall fun y => (norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right (F.norm_coe_le_norm y) (norm_nonneg _))

/-- The weak first derivative of the transformed state, in actual particle coordinates. -/
theorem gaugeState_gradient (χ β : C(UnitAddTorus (Fin 1), ℝ))
    (h : ∀ s, HasDerivAt (fun z => χ (coordinate z)) (β (coordinate s)) s)
    (j : Fin N) {ψ g : State N} (hg : HasWeakDerivMulti (Pi.single (j,0) 1) ψ g) :
    ∃ v : State N, HasWeakDerivMulti (Pi.single (j,0) 1) (gaugeState χ ψ) v ∧
      ⇑v =ᵐ[torusMeasure (Fin N × Fin 1)] fun y =>
        phaseMultiplier χ y * (g y + I * (β (proj j y) : ℂ) * ψ y) := by
  let M := phaseMultiplier (N := N) χ
  let D := phaseSlope χ β j
  let μ := torusMeasure (Fin N × Fin 1)
  let u := gaugeState χ ψ
  have hd := (cont_mul_mem D ψ).add (cont_mul_mem M g)
  let v := hd.toLp _
  have eqM := ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) M
  have eqD := ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) D
  refine ⟨v, (hasWeakDerivMulti_single _ _ _).mpr (weak_product (j,0)
    (derivativeMultiplier χ β h j) ((hasWeakDerivMulti_single _ _ _).mp hg) ?_ ?_), ?_⟩
  · filter_upwards [gaugeState_ae χ ψ, eqM] with y hy hm
    rw [hm]; exact hy
  · filter_upwards [hd.coeFn_toLp, eqM, eqD] with y hy hm hD
    rw [hm,hD]; exact hy
  · filter_upwards [hd.coeFn_toLp] with y hy
    change v y = D y * ψ y + M y * g y at hy
    rw [hy]
    change M y * (I * (β (proj j y) : ℂ)) * ψ y + M y * g y = _
    dsimp only [M]
    ring

/-- A real periodic phase adds twice the density times its gradient to the
paramagnetic current. This equality holds at almost every point of the ring. -/
theorem gaugeState_paramagnetic [NeZero N] (χ β : C(UnitAddTorus (Fin 1), ℝ))
    (h : ∀ s, HasDerivAt (fun z => χ (coordinate z)) (β (coordinate s)) s)
    {ψ g : State N} (hg : HasWeakDerivMulti (Pi.single (0,0) 1) ψ g) :
    ∃ v : State N, HasWeakDerivMulti (Pi.single (0,0) 1) (gaugeState χ ψ) v ∧
      ∀ᵐ x ∂torusMeasure (Fin 1), currentFn (gaugeState χ ψ) (fun _ => ⇑v) 0 x =
        currentFn ψ (fun _ => ⇑g) 0 x + 2 * densityFn ψ x * β x := by
  obtain ⟨v, hv, ev⟩ := gaugeState_gradient χ β h 0 hg
  let φ := gaugeState χ ψ
  let F y := conj (ψ y) * g y
  let D y : ℂ := ((‖ψ y‖^2 : ℝ) : ℂ)
  have eqn : (fun y => conj (φ y) * v y) =ᵐ[torusMeasure (Fin N × Fin 1)]
      fun y => F y + (I * (β (proj 0 y) : ℂ))*D y := by
    filter_upwards [gaugeState_ae χ ψ, ev] with y he hd
    change φ y = phaseMultiplier χ y * ψ y at he
    rw [he, hd, map_mul]
    have hm : conj (phaseMultiplier χ y) * phaseMultiplier χ y = 1 := by
      simp [Complex.conj_mul', phaseMultiplier_norm]
    have hn : conj (ψ y) * ψ y = D y := by simp [Complex.conj_mul', D]
    dsimp only [F]
    linear_combination (conj (ψ y) * (g y + I * (β (proj 0 y) : ℂ) * ψ y)) * hm +
      (I * (β (proj 0 y) : ℂ)) * hn
  have hF := (integrable_comp_glue (integrable_conj_mul ψ g)).prod_right_ae
  have hD := (integrable_comp_glue (integrable_normSq_torusL2 ψ)).prod_right_ae
  refine ⟨v,hv,?_⟩
  filter_upwards [marginal_congr_ae eqn,hF,hD] with x hx hfx hdx
  change marginal (fun y => conj (φ y) * v y) x =
    ∫ z, F (glue x z) + (I * (β (proj 0 (glue x z)) : ℂ)) * D (glue x z)
      ∂torusMeasure (RestIdx N 1) at hx
  simp only [proj_zero_glue] at hx
  rw [integral_add hfx (hdx.const_mul _), integral_const_mul] at hx
  change 2*N*(marginal (fun y => conj (φ y)*v y) x).im =
    2*N*(marginal F x).im + 2*densityFn ψ x*β x
  rw [hx]
  change 2*N*((marginal F x) + (I * (β x : ℂ))*marginal D x).im = _
  have dens := ofReal_densityFn ψ x
  change (densityFn ψ x : ℂ) = (N : ℂ) * marginal D x at dens
  have den := congrArg Complex.re dens
  simp only [ofReal_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero] at den
  simp only [add_im, mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im]
  rw [den]
  ring

/-- Applying the same gradient to the vector potential leaves the prescribed
physical current unchanged. -/
theorem HasCurrent.gauge [NeZero N] {ψ : State N} {A B J : Field}
    (hj : HasCurrent ψ A J) (χ β : C(UnitAddTorus (Fin 1), ℝ))
    (h : ∀ s, HasDerivAt (fun z => χ (coordinate z)) (β (coordinate s)) s)
    (hB : ∀ᵐ x ∂torusMeasure (Fin 1), B x = A x + (β x : ℂ)) :
    HasCurrent (gaugeState χ ψ) B J := by
  obtain ⟨g,hg,cur⟩ := hj
  obtain ⟨v,hv,hvcur⟩ := gaugeState_paramagnetic χ β h hg
  refine ⟨v,hv,?_⟩
  filter_upwards [cur,hvcur,gaugeState_density χ ψ,hB] with x hx hy hn hb
  rw [hx,hy,hn,hb]
  push_cast
  ring

end DFT.Continuum.Torus.TDDFT.RingCurrent
