/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.RealVee
import QM.ManyBody.Torus.ForceBalance

/-!
# Solutions of the time-dependent Schrödinger equation in position space

The paper's equation (2.1), `i∂ₜΨ(t) = H_{V(t)} Ψ(t)`, `Ψ(0) = Ψ₀`, with
`H_V = ∑ⱼ -Δ_{x_j} + ∑ⱼ V(x_j) + ∑_{j<k} V_ee(x_j - x_k)`, solved in
`C⁰([0,T]; H²(Λ^N)) ∩ C¹([0,T]; L²(Λ^N))` (Remark 2.4), stated for a curve `Ψ` of `L²` functions
on `Λ^N`:

* `C¹([0,T]; L²)` is Mathlib's `HasDerivWithinAt` / `ContinuousOn` in the normed space
  `L²(Λ^N)` (position space, no Fourier coefficients);
* `C⁰([0,T]; H²)` is `ContHsN 2` of the coefficient curve: the paper defines the `H^s` norms by
  Fourier coefficients (Notation 2.2);
* the operator: `-Δ_{x_j}` through weak second derivatives (`HasWeakDerivMulti`), `V(t)(x_j)` and
  `V_ee(x_j - x_k)` as multiplication by functions on `Λ^N`, the equation holding a.e. on `Λ^N`
  for each `t ∈ [0,T]`.

`isPosSolution_iff` identifies this notion with the momentum-space `IsSolution`.

All definitions and statements here are *pending approval* (`docs/AGENTS.md` §4).

## Main definitions and results

* `toWf`: the coefficient function of an `L²` function on `Λ^N`; `wfToL2_toWf`, `toWf_wfToL2`.
* `contL2N_iff`, `hasDerivL2N_iff`: the coefficient-based time notions are the `L²` ones.
* `IsPosSolution`: solutions of (2.1) in position space; `isPosSolution_iff`;
  `IsPosSolution.unique`: uniqueness for real potentials in `H²`.
-/

namespace DFT.Continuum.Torus.TDDFT

open MeasureTheory UnitAddTorus ForMathlib Set Filter Topology

variable {N D : ℕ}

/-- The Fourier coefficients of an `L²` function on `Λ^N`, as an `N`-body coefficient function. -/
noncomputable def toWf (ψ : TorusL2 (Fin N × Fin D)) : Wf N D :=
  fun pv => mFourierCoeff ψ (Function.uncurry pv)

/-- The coefficients of an `L²` function are square summable. -/
theorem memL2N_toWf (ψ : TorusL2 (Fin N × Fin D)) : MemL2N (toWf ψ) :=
  (Equiv.summable_iff (Equiv.curry (Fin N) (Fin D) ℤ).symm).mpr (summable_sq_mFourierCoeff ψ)

/-- `wfToL2` inverts `toWf`. -/
theorem wfToL2_toWf (ψ : TorusL2 (Fin N × Fin D)) : wfToL2 (toWf ψ) (memL2N_toWf ψ) = ψ := by
  refine eq_of_mFourierCoeff_eq fun n => ?_
  rw [wfToL2, mFourierCoeff_ofCoeff, wfCoeff, toWf, Function.uncurry_curry]

/-- `toWf` inverts `wfToL2`. -/
theorem toWf_wfToL2 (Ψ : Wf N D) (hΨ : MemL2N Ψ) : toWf (wfToL2 Ψ hΨ) = Ψ :=
  funext fun pv => mFourierCoeff_wfToL2 Ψ hΨ pv

/-- `toWf` is additive. -/
theorem toWf_sub (ψ φ : TorusL2 (Fin N × Fin D)) : toWf (ψ - φ) = toWf ψ - toWf φ := by
  funext pv
  simp only [toWf, ← torusBasis_repr, map_sub, lp.coeFn_sub, Pi.sub_apply]

/-- `toWf` commutes with real scalars. -/
theorem toWf_smul (r : ℝ) (ψ : TorusL2 (Fin N × Fin D)) : toWf (r • ψ) = r • toWf ψ := by
  funext pv
  have h : r • ψ = (r : ℂ) • ψ := (RCLike.real_smul_eq_coe_smul r ψ)
  simp only [toWf, h, ← torusBasis_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul]

/-- `‖Ψ‖²_{L²}` in coefficients (Parseval). -/
theorem normL2SqN_toWf (ψ : TorusL2 (Fin N × Fin D)) : normL2SqN (toWf ψ) = ‖ψ‖ ^ 2 := by
  rw [norm_sq_eq_tsum_mFourierCoeff, normL2SqN]
  exact (Equiv.curry (Fin N) (Fin D) ℤ).symm.tsum_eq fun n => ‖mFourierCoeff ψ n‖ ^ 2

/-- For `f ≥ 0`: `f² → 0` iff `f → 0`. -/
theorem tendsto_sq_zero_iff {α : Type*} {l : Filter α} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    Tendsto (fun a => f a ^ 2) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  constructor
  · intro h
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h
    simp only [Function.comp_def, Real.sqrt_sq (hf _), Real.sqrt_zero] at h2
    exact h2
  · intro h
    simpa using h.pow 2

/-- **Continuity in `L²`**: the coefficient notion `ContL2N` is continuity of the curve of `L²`
functions on `[0,T]`. -/
theorem contL2N_iff (Ψ : ℝ → TorusL2 (Fin N × Fin D)) (T : ℝ) :
    ContL2N (fun t => toWf (Ψ t)) T ↔ ContinuousOn Ψ (Icc 0 T) := by
  simp only [ContL2N, ← toWf_sub, normL2SqN_toWf]
  rw [and_iff_right fun t _ => memL2N_toWf (Ψ t)]
  refine ⟨fun h t ht => ?_, fun h t ht => ?_⟩
  · exact tendsto_iff_norm_sub_tendsto_zero.2
      ((tendsto_sq_zero_iff fun _ => norm_nonneg _).1 (h t ht))
  · exact (tendsto_sq_zero_iff fun _ => norm_nonneg _).2
      (tendsto_iff_norm_sub_tendsto_zero.1 (h t ht))

/-- **Differentiability in `L²`**: the coefficient notion `HasDerivL2N` is the derivative of the
curve of `L²` functions within `[0,T]`. -/
theorem hasDerivL2N_iff (Ψ Ψ' : ℝ → TorusL2 (Fin N × Fin D)) (T : ℝ) :
    HasDerivL2N (fun t => toWf (Ψ t)) (fun t => toWf (Ψ' t)) T ↔
      ∀ t ∈ Icc 0 T, HasDerivWithinAt Ψ (Ψ' t) (Icc 0 T) t := by
  simp only [HasDerivL2N, ← toWf_sub, ← toWf_smul, normL2SqN_toWf]
  rw [and_iff_right fun t _ => memL2N_toWf (Ψ' t)]
  refine forall₂_congr fun t _ => ?_
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_sq_zero_iff fun _ => norm_nonneg _,
    ← tendsto_iff_norm_sub_tendsto_zero]
  rfl

/-- `toWf` is injective. -/
theorem toWf_injective : Function.Injective (toWf (N := N) (D := D)) := fun a b h =>
  eq_of_mFourierCoeff_eq fun n => by
    have := congrFun h (Function.curry n)
    simpa only [toWf, Function.uncurry_curry] using this

/-- Particle `j`'s coordinates as an additive homomorphism `Λ^N → Λ`. -/
def projHom (j : Fin N) : UnitAddTorus (Fin N × Fin D) →+ UnitAddTorus (Fin D) where
  toFun := proj j
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The coordinates of one particle are Haar distributed: `proj j` is measure preserving. -/
theorem measurePreserving_proj (j : Fin N) :
    MeasurePreserving (proj (D := D) j) (torusMeasure (Fin N × Fin D)) (torusMeasure (Fin D)) := by
  have hc : Continuous (projHom (D := D) j) := continuous_proj j
  have hsurj : Function.Surjective (projHom (D := D) j) := by
    intro x
    refine ⟨fun ja => if ja.1 = j then x ja.2 else 0, ?_⟩
    funext a
    show (if (j, a).1 = j then x (j, a).2 else 0) = x a
    simp
  have : (Measure.map (proj (D := D) j) (torusMeasure (Fin N × Fin D))).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map _ (projHom j) hc hsurj
      (by rw [cocompact_eq_bot]; exact tendsto_bot)
  have : IsProbabilityMeasure (Measure.map (proj (D := D) j)
      (torusMeasure (Fin N × Fin D))) := inferInstance
  exact ⟨(continuous_proj j).measurable, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

/-- Fourier coefficients of a sum of integrable functions. -/
theorem mFourierCoeff_add_of_integrable {d : Type*} [Fintype d] {f g : UnitAddTorus d → ℂ}
    (hf : Integrable f (torusMeasure d)) (hg : Integrable g (torusMeasure d)) (n : d → ℤ) :
    mFourierCoeff (fun y => f y + g y) n = mFourierCoeff f n + mFourierCoeff g n := by
  have hf' := integrable_cont_mul (mFourier (-n)) hf
  have hg' := integrable_cont_mul (mFourier (-n)) hg
  simp only [mFourierCoeff, smul_eq_mul, mul_add]
  exact integral_add hf' hg'

/-- Fourier coefficients of a constant multiple. -/
theorem mFourierCoeff_const_mul' {d : Type*} [Fintype d] (c : ℂ) (f : UnitAddTorus d → ℂ)
    (n : d → ℤ) : mFourierCoeff (fun y => c * f y) n = c * mFourierCoeff f n := by
  simp only [mFourierCoeff, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext y
  ring

/-- **The right-hand side of (2.1) in coefficients**: for `ψ ∈ H²(Λ^N)` with weak second
derivatives `g`, `V ∈ H²(Λ)` (`D ≤ 3`) and `V_ee` as in Assumption 2.1, the function
`-∑ ∂²ψ + (∑ⱼ V(y_j)) ψ + ∑_{j<k} v(y_j - y_k) ψ` is integrable with coefficients `H_V ψ`. -/
theorem rhs_coeff [NeZero N] (hD : D ≤ 3) {v : UnitAddTorus (Fin D) → ℂ} (hv : PosVee v)
    (W : TorusL2 (Fin D)) (hW : MemHs 2 (mFourierCoeff W)) (ψ : TorusL2 (Fin N × Fin D))
    (hψ : MemHsN 2 (toWf ψ)) (g : Fin N × Fin D → TorusL2 (Fin N × Fin D))
    (hg : ∀ ja, HasWeakDerivMulti (Pi.single ja 2) ψ (g ja)) :
    Integrable (fun y => -(∑ ja, g ja y) + (∑ j, W (proj j y)) * ψ y + pairPotFn v y * ψ y)
        (torusMeasure (Fin N × Fin D)) ∧
      ∀ n, mFourierCoeff
        (fun y => -(∑ ja, g ja y) + (∑ j, W (proj j y)) * ψ y + pairPotFn v y * ψ y) n =
        hamAct (mFourierCoeff v) (mFourierCoeff W) (toWf ψ) (Function.curry n) := by
  have hψ2 := memL2N_toWf ψ
  have hwψ : wfToL2 (toWf ψ) hψ2 = ψ := wfToL2_toWf ψ
  -- kinetic part
  have hKi : Integrable (fun y => -(∑ ja, g ja y)) (torusMeasure (Fin N × Fin D)) :=
    (integrable_finsetSum _ fun ja _ => integrable_torusL2 (g ja)).neg
  have hKc : ∀ n, mFourierCoeff (fun y => -(∑ ja, g ja y)) n =
      kinAct (toWf ψ) (Function.curry n) := by
    intro n
    have hk := wfToL2_kinAct hψ g (by rw [wfToL2_toWf]; exact hg)
    have h1 : mFourierCoeff (fun y => -(∑ ja, g ja y)) n = -∑ ja, mFourierCoeff (g ja) n := by
      simp only [mFourierCoeff, smul_eq_mul, mul_neg, Finset.mul_sum]
      rw [integral_neg]
      congr 1
      exact integral_finsetSum _ fun ja _ =>
        integrable_cont_mul (mFourier (-n)) (integrable_torusL2 (g ja))
    have h2 : mFourierCoeff (⇑(-∑ ja, g ja)) n = -∑ ja, mFourierCoeff (g ja) n := by
      simp only [← torusBasis_repr, map_neg, map_sum, lp.coeFn_neg, lp.coeFn_sum, Pi.neg_apply,
        Finset.sum_apply]
    rw [h1, ← h2, ← hk, mFourierCoeff_wfToL2_apply]
  -- potential part
  set c := mFourierCoeff W with hcdef
  have hc : Summable c := summable_of_memHs_two hD hW
  have hWae : ⇑W =ᵐ[torusMeasure (Fin D)] contOfCoeff c hc := by
    have h1 : ofCoeff c (summable_sq_of_summable hc) = W := ofCoeff_mFourierCoeff W
    rw [← h1, ← toLp_contOfCoeff c hc]
    exact ContinuousMap.coeFn_toLp (p := 2) (μ := torusMeasure (Fin D)) (𝕜 := ℂ) _
  set G : C(UnitAddTorus (Fin N × Fin D), ℂ) :=
    ∑ j, (contOfCoeff c hc).comp ⟨proj j, continuous_proj j⟩ with hG
  have hGapp : ∀ y, G y = ∑ j, contOfCoeff c hc (proj j y) := fun y => by
    simp [hG, ContinuousMap.sum_apply]
  have hPae : (fun y => (∑ j, W (proj j y)) * ψ y) =ᵐ[torusMeasure (Fin N × Fin D)]
      fun y => G y * ψ y := by
    have h := ae_all_iff.2 fun j : Fin N =>
      (measurePreserving_proj (D := D) j).quasiMeasurePreserving.ae_eq_comp hWae
    filter_upwards [h] with y hy
    rw [hGapp]
    congr 1
    exact Finset.sum_congr rfl fun j _ => hy j
  have hPi : Integrable (fun y => (∑ j, W (proj j y)) * ψ y) (torusMeasure (Fin N × Fin D)) :=
    (integrable_cont_mul G (integrable_torusL2 ψ)).congr hPae.symm
  have hPc : ∀ n, mFourierCoeff (fun y => (∑ j, W (proj j y)) * ψ y) n =
      potAct c (toWf ψ) (Function.curry n) := by
    intro n
    rw [mFourierCoeff_congr_ae hPae, potAct_eq_mFourierCoeff c hc (toWf ψ) hψ2,
      Function.uncurry_curry, hwψ]
    simp only [hGapp]
  -- interaction part
  have hVi := integrable_pairPotFn_mul hv.memLp ψ
  have hVc : ∀ n, mFourierCoeff (fun y => pairPotFn v y * ψ y) n =
      veeAct (mFourierCoeff v) (toWf ψ) (Function.curry n) := by
    intro n
    have h := veeAct_eq_mFourierCoeff hv.memLp (toWf ψ) hψ2 (Function.curry n)
    rw [Function.uncurry_curry, hwψ] at h
    exact h.symm
  have hKP : Integrable (fun y => -(∑ ja, g ja y) + (∑ j, W (proj j y)) * ψ y)
      (torusMeasure (Fin N × Fin D)) := hKi.add hPi
  refine ⟨hKP.add hVi, fun n => ?_⟩
  rw [mFourierCoeff_add_of_integrable hKP hVi, mFourierCoeff_add_of_integrable hKi hPi, hKc, hPc,
    hVc]
  rfl

/-- **Solutions of (2.1) in position space**: `Ψ ∈ C⁰([0,T]; H²) ∩ C¹([0,T]; L²)`, `Ψ(0) = ψ₀`,
and for each `t ∈ [0,T]`, with `g (j, a) = ∂²_{(j,a)} Ψ(t)` the weak second derivatives,
`i ∂ₜΨ(t)(y) = -∑_{j,a} ∂²_{(j,a)} Ψ(t)(y) + (∑ⱼ V(t)(y_j)) Ψ(t)(y) + ∑_{j<k} v(y_j - y_k) Ψ(t)(y)`
for almost every `y ∈ Λ^N`. `C⁰([0,T]; H²)` is taken in the paper's Fourier-defined `H²` norm. -/
def IsPosSolution (v : UnitAddTorus (Fin D) → ℂ) (V : ℝ → TorusL2 (Fin D))
    (ψ₀ : TorusL2 (Fin N × Fin D)) (T : ℝ) (Ψ : ℝ → TorusL2 (Fin N × Fin D)) : Prop :=
  ContHsN 2 (fun t => toWf (Ψ t)) T ∧ Ψ 0 = ψ₀ ∧
    ∃ Ψ' : ℝ → TorusL2 (Fin N × Fin D),
      (∀ t ∈ Icc 0 T, HasDerivWithinAt Ψ (Ψ' t) (Icc 0 T) t) ∧ ContinuousOn Ψ' (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∃ g : Fin N × Fin D → TorusL2 (Fin N × Fin D),
        (∀ ja, HasWeakDerivMulti (Pi.single ja 2) (Ψ t) (g ja)) ∧
        ∀ᵐ y ∂torusMeasure (Fin N × Fin D),
          Complex.I * Ψ' t y = -(∑ ja, g ja y) + (∑ j, V t (proj j y)) * Ψ t y +
            pairPotFn v y * Ψ t y

/-- **Position-space and momentum-space solutions agree**: for `D ≤ 3`, `V_ee` satisfying the
position-space Assumption 2.1 and `V(t) ∈ H²(Λ)` on `[0,T]`, a curve `Ψ` of `L²` functions solves
(2.1) in position space iff its coefficient curve solves it in momentum space (`IsSolution`, with
`V̂_ee = mFourierCoeff v` and `V̂(t) = mFourierCoeff (V t)`). -/
theorem isPosSolution_iff [NeZero N] (hD : D ≤ 3) {v : UnitAddTorus (Fin D) → ℂ} (hv : PosVee v)
    {V : ℝ → TorusL2 (Fin D)} {T : ℝ} (hV : ∀ t ∈ Icc 0 T, MemHs 2 (mFourierCoeff (V t)))
    (ψ₀ : TorusL2 (Fin N × Fin D)) (Ψ : ℝ → TorusL2 (Fin N × Fin D)) :
    IsPosSolution v V ψ₀ T Ψ ↔
      IsSolution (mFourierCoeff v) (fun t => mFourierCoeff (V t)) (toWf ψ₀) T
        (fun t => toWf (Ψ t)) := by
  have hI : ∀ (F : TorusL2 (Fin N × Fin D)) (n : Fin N × Fin D → ℤ),
      mFourierCoeff (fun y => Complex.I * F y) n = Complex.I * toWf F (Function.curry n) := by
    intro F n
    rw [mFourierCoeff_const_mul', toWf, Function.uncurry_curry]
  constructor
  · rintro ⟨hC, h0, Ψ', hd, hc, heq⟩
    refine ⟨hC, congrArg toWf h0, fun t => toWf (Ψ' t), (hasDerivL2N_iff _ _ _).2 hd,
      (contL2N_iff _ _).2 hc, fun t ht => ?_⟩
    obtain ⟨g, hg, hae⟩ := heq t ht
    obtain ⟨-, hcoef⟩ := rhs_coeff hD hv (V t) (hV t ht) (Ψ t) (hC.1 t ht) g hg
    funext pv
    have h := mFourierCoeff_congr_ae hae (Function.uncurry pv)
    rw [hI, hcoef, Function.curry_uncurry] at h
    simpa only [Pi.smul_apply, smul_eq_mul] using h
  · rintro ⟨hC, h0, Ψ'c, hd, hc, heq⟩
    classical
    set Ψ'p : ℝ → TorusL2 (Fin N × Fin D) := fun t =>
      if h : MemL2N (Ψ'c t) then wfToL2 (Ψ'c t) h else 0 with hΨ'pdef
    have hΨ'p : ∀ t ∈ Icc 0 T, toWf (Ψ'p t) = Ψ'c t := fun t ht => by
      simp only [hΨ'pdef, hd.1 t ht, ↓reduceDIte, toWf_wfToL2]
    refine ⟨hC, toWf_injective h0, Ψ'p, (hasDerivL2N_iff _ _ _).1 ?_,
      (contL2N_iff _ _).1 ?_, fun t ht => ?_⟩
    · refine ⟨fun t _ => memL2N_toWf _, fun t ht => ?_⟩
      simpa only [hΨ'p t ht] using hd.2 t ht
    · refine ⟨fun t _ => memL2N_toWf _, fun t ht => ?_⟩
      refine (hc.2 t ht).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [hΨ'p u hu, hΨ'p t ht]
    · have hW2 : MemWs 2 (Ψ t) := by
        have := (memHsN_iff_memWs 2 _ (memL2N_toWf (Ψ t))).1 (hC.1 t ht)
        rwa [wfToL2_toWf] at this
      have hex : ∀ ja : Fin N × Fin D, ∃ G, HasWeakDerivMulti (Pi.single ja 2) (Ψ t) G :=
        fun ja => hW2 _ (by simp)
      choose g hg using hex
      refine ⟨g, hg, ?_⟩
      obtain ⟨hint, hcoef⟩ := rhs_coeff hD hv (V t) (hV t ht) (Ψ t) (hC.1 t ht) g hg
      refine ae_eq_of_mFourierCoeff_eq ((integrable_torusL2 (Ψ'p t)).const_mul Complex.I) hint
        fun n => ?_
      rw [hI, hcoef, hΨ'p t ht]
      have := congrFun (heq t ht) (Function.curry n)
      simpa only [Pi.smul_apply, smul_eq_mul] using this

/-- **Uniqueness of position-space solutions**: for `D ≤ 3`, `V_ee` satisfying the position-space
Assumption 2.1 and real-valued `V(t) ∈ H²(Λ)` on `[0,T]`, two solutions of (2.1) with the same
initial state agree on `[0,T]`. So "the solution" in Theorem 2.6 is a definite description. -/
theorem IsPosSolution.unique [NeZero N] (hD : D ≤ 3) {v : UnitAddTorus (Fin D) → ℂ}
    (hv : PosVee v) {V : ℝ → TorusL2 (Fin D)} {T : ℝ}
    (hV : ∀ t ∈ Icc 0 T, MemHs 2 (mFourierCoeff (V t)) ∧
      ∀ᵐ x ∂torusMeasure (Fin D), (V t x).im = 0)
    {ψ₀ : TorusL2 (Fin N × Fin D)} {Ψ Φ : ℝ → TorusL2 (Fin N × Fin D)}
    (hΨ : IsPosSolution v V ψ₀ T Ψ) (hΦ : IsPosSolution v V ψ₀ T Φ) :
    ∀ t ∈ Icc 0 T, Ψ t = Φ t := by
  have hVee := posVee_veeAssumption hv
  have hW : ∀ t ∈ Icc 0 T, IsReal (mFourierCoeff (V t)) ∧ MemHs 0 (mFourierCoeff (V t)) := by
    intro t ht
    refine ⟨(isReal_iff_ae _ (hV t ht).1.memL2).2 ?_, memHs_mono (Nat.zero_le 2) (hV t ht).1⟩
    have he : fnToL2 (mFourierCoeff (V t)) (hV t ht).1.memL2 = V t := ofCoeff_mFourierCoeff (V t)
    rw [he]
    exact (hV t ht).2
  have hV2 : ∀ t ∈ Icc 0 T, MemHs 2 (mFourierCoeff (V t)) := fun t ht => (hV t ht).1
  have h1 := (isPosSolution_iff hD hv hV2 ψ₀ Ψ).1 hΨ
  have h2 := (isPosSolution_iff hD hv hV2 ψ₀ Φ).1 hΦ
  intro t ht
  exact toWf_injective (IsSolution.unique hD hVee hW h1 h2 t ht)

end DFT.Continuum.Torus.TDDFT
