/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Position.Density
import QM.ManyBody.Torus.Position.Sobolev
import QM.ManyBody.Torus.ForceBalance
import ForMathlib.Analysis.Fourier.TorusTestCoeff

/-!
# The current as a function on `Λ` and its divergence

The paper (arXiv:2611.22942, Sec. 2, before Theorem 2.6) defines
`j_Ψ(x) := 2N Im ∫_{Λ^{N-1}} conj Ψ(x, x₂, …, x_N) ∇_x Ψ(x, x₂, …, x_N) dx₂ ⋯ dx_N`.
Here `∇_x Ψ` is the weak gradient in the coordinates of the first particle: a family
`g a = ∂_{(0,a)} ψ ∈ L²(Λ^N)`, `a < D` (it exists for `Ψ ∈ H¹`, and is unique). `currentFn` is
the `a`-th component of `j_Ψ` as a real function on `Λ`.

Conventions (paper, Notation 2.2): `f̂(k) = ∫_Λ f(x) e^{-ik·x} dx`, `k = 2πm ∈ 2πℤ^D`; hence
`(∂ₐ f)^(k) = i kₐ f̂(k)` and `(∇·j)^(k) = i k·ĵ(k)`. The momentum-space `divCurrent` of
`QM/ManyBody/Torus/Defs.lean` is `∇·j_Ψ = -i (ρ_{Ψ, Δ₁Ψ} - ρ_{Δ₁Ψ, Ψ})`; direct computation gives
`ĵₐ(k) = N ∑_{p⃗} conj Ψ̂(p⃗) Ψ̂(p⃗ + k e₁) (2p₁ + k)ₐ` (momenta `2π`-scaled) and
`i k·ĵ(k) = i N ∑_{p⃗} conj Ψ̂(p⃗) Ψ̂(p⃗ + k e₁) (|p₁ + k|² - |p₁|²) = divCurrent Ψ k`.

All definitions and statements here are *pending approval* (`docs/AGENTS.md` §4).

## Main definitions and results

* `currentFn ψ g a`: the component `(j_Ψ)ₐ` on `Λ`, given the weak derivatives `g a = ∂_{(0,a)}ψ`.
* `mFourierCoeff_currentFn`: `(ĵ_Ψ)ₐ(k) = 2N ∫_{Λ^N} e^{-ik·y₁} Im(conj ψ(y) ∂_{(0,a)}ψ(y)) dy`.
* `divCurrent_eq_sum`: `divCurrent Ψ k = ∑ₐ i kₐ (ĵ_Ψ)ₐ(k)`, for `Ψ ∈ H²`.
* `neg_divCurrent_iff_weak`: `ρ̂' = -divCurrent Ψ` iff `ρ' = -∇·j_Ψ` in the sense of
  distributions, `∫_Λ ρ' φ = ∫_Λ j_Ψ·∇φ` for all smooth periodic `φ`.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open MeasureTheory UnitAddTorus ForMathlib
open scoped ComplexConjugate

variable {N D : ℕ} [NeZero N]

/-- **The current as a function on `Λ`** (paper, before Theorem 2.6), component `a`:
`(j_Ψ)ₐ(x) = 2N Im ∫_{Λ^{N-1}} conj ψ(x, x₂, …) (∂_{(0,a)}ψ)(x, x₂, …) dx₂ ⋯ dx_N`, where
`g a` is (a representative of) the weak derivative `∂_{(0,a)} ψ`, `(0, a)` being the `a`-th
coordinate of the first particle. -/
noncomputable def currentFn (ψ : UnitAddTorus (Fin N × Fin D) → ℂ)
    (g : Fin D → UnitAddTorus (Fin N × Fin D) → ℂ) (a : Fin D) (x : UnitAddTorus (Fin D)) : ℝ :=
  2 * N * (∫ z, conj (ψ (glue x z)) * g a (glue x z) ∂torusMeasure (RestIdx N D)).im

/-! ## Coefficient form of the current -/

/-- The coefficients `2πi (p₁)ₐ Ψ̂(p⃗)` of the weak derivative `∂_{(0,a)} ψ`. -/
noncomputable def derivCoeff (Ψ : Wf N D) (a : Fin D) : Wf N D :=
  fun pv => 2 * Real.pi * Complex.I * ((pv 0 a : ℤ) : ℂ) * Ψ pv

/-- `∂_{(0,a)} ψ ∈ L²` for `Ψ ∈ H¹`. -/
theorem memL2N_derivCoeff {Ψ : Wf N D} (hΨ : MemHsN 1 Ψ) (a : Fin D) :
    MemL2N (derivCoeff Ψ a) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun pv => ?_) hΨ
  have h1 : (2 * Real.pi) ^ 2 * ((pv 0 a : ℤ) : ℝ) ^ 2 ≤ kSq (pv 0) := by
    rw [kSq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun b => ((pv 0 b : ℤ) : ℝ) ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ a))
      (by positivity)
  have h2 : kSq (pv 0) ≤ kSqN pv :=
    Finset.single_le_sum (f := fun j => kSq (pv j)) (fun j _ => kSq_nonneg _)
      (Finset.mem_univ 0)
  have hn : ‖2 * (Real.pi : ℂ) * Complex.I * ((pv 0 a : ℤ) : ℂ)‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ((pv 0 a : ℤ) : ℝ) ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Complex.norm_intCast, Real.norm_eq_abs, Complex.norm_ofNat, mul_pow, mul_pow,
      sq_abs, sq_abs]
    ring
  simp only [derivCoeff, norm_mul (_ * _ : ℂ) (Ψ pv), mul_pow, hn, pow_one]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Weak derivatives `∂_{(0,a)}` in coefficients. -/
theorem mFourierCoeff_of_hasWeakDerivMulti_zero {Ψ : Wf N D} (hΨ : MemL2N Ψ) {a : Fin D}
    {g : TorusL2 (Fin N × Fin D)} (hg : HasWeakDerivMulti (Pi.single (0, a) 1) (wfToL2 Ψ hΨ) g)
    (n : Fin N × Fin D → ℤ) : mFourierCoeff g n = derivCoeff Ψ a (Function.curry n) := by
  rw [(hasWeakDerivMulti_iff _ _ _).mp hg n, mFourierCoeff_wfToL2_apply,
    Fintype.prod_eq_single (0, a) (fun b hb => by simp [hb])]
  simp [derivCoeff]

/-- `curry (n - e₁(-m)) = curry n + e₁ m`, `e₁` the label of particle `1`. -/
theorem curry_sub_blockMom_neg (n : Fin N × Fin D → ℤ) (m : Mom D) :
    Function.curry (n - blockMom 0 (-m)) = Function.curry n + Pi.single 0 m := by
  have h := curry_sub_blockMom (Function.curry n) 0 (-m)
  rw [Function.uncurry_curry, sub_neg_eq_add, update_zero_add] at h
  exact h

/-- Fourier coefficients of a multiple of a difference. -/
theorem mFourierCoeff_const_mul_sub {f₁ f₂ : UnitAddTorus (Fin D) → ℂ}
    (h₁ : Integrable f₁ (torusMeasure (Fin D))) (h₂ : Integrable f₂ (torusMeasure (Fin D)))
    (c : ℂ) (m : Mom D) :
    mFourierCoeff (fun x => c * (f₁ x - f₂ x)) m =
      c * (mFourierCoeff f₁ m - mFourierCoeff f₂ m) := by
  rw [← mFourierCoeff_sub h₁ h₂]
  simp only [mFourierCoeff, smul_eq_mul, Pi.sub_apply]
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

omit [NeZero N] in
/-- `ψ̄ g` is integrable for `ψ, g ∈ L²`. -/
theorem integrable_conj_mul (ψ g : TorusL2 (Fin N × Fin D)) :
    Integrable (fun y => conj (ψ y) * g y) (torusMeasure (Fin N × Fin D)) :=
  (L2.integrable_inner (𝕜 := ℂ) ψ g).congr
    (Filter.Eventually.of_forall fun y => by simp [RCLike.inner_apply, mul_comm])

/-- `(j_Ψ)ₐ = -iN (∫ ψ̄ ∂ψ - ∫ conj(∂ψ) ψ)` (marginals), from `Im z = (z - z̄)/(2i)`. -/
theorem ofReal_currentFn (ψ : UnitAddTorus (Fin N × Fin D) → ℂ)
    (g : Fin D → UnitAddTorus (Fin N × Fin D) → ℂ) (a : Fin D) (x : UnitAddTorus (Fin D)) :
    (currentFn ψ g a x : ℂ) = (-Complex.I * N) *
      (marginal (fun y => conj (ψ y) * g a y) x - marginal (fun y => conj (g a y) * ψ y) x) := by
  have hconj : conj (marginal (fun y => conj (ψ y) * g a y) x) =
      marginal (fun y => conj (g a y) * ψ y) x := by
    rw [marginal, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp [mul_comm]
  have alg : ∀ z w : ℂ, ((2 * (N : ℝ) : ℝ) : ℂ) * ((z - w) / (2 * Complex.I)) =
      -Complex.I * N * (z - w) := by
    intro z w
    rw [div_eq_mul_inv, mul_inv, Complex.inv_I]
    push_cast
    ring
  simp only [currentFn]
  rw [Complex.ofReal_mul, Complex.im_eq_sub_conj]
  have h2 : conj (∫ z, conj (ψ (glue x z)) * g a (glue x z) ∂torusMeasure (RestIdx N D)) =
      marginal (fun y => conj (g a y) * ψ y) x := hconj
  rw [h2]
  exact alg _ _

/-- **Coefficients of the current**: with `G` the coefficients of `g a = ∂_{(0,a)} ψ`,
`(ĵ_Ψ)ₐ(k) = -iN (⟨Ψ, S G⟩ - ⟨G, S Ψ⟩)`, `S` the shift of particle `1` by `k`. -/
theorem mFourierCoeff_currentFn_eq {Ψ : Wf N D} (hΨ : MemL2N Ψ)
    (g : Fin D → TorusL2 (Fin N × Fin D)) (a : Fin D) (G : Wf N D)
    (hG : ∀ n, mFourierCoeff (g a) n = G (Function.curry n)) (m : Mom D) :
    mFourierCoeff (fun x => (currentFn (wfToL2 Ψ hΨ) (fun b => g b) a x : ℂ)) m =
      -Complex.I * N * (pairS (Pi.single 0 m) Ψ G - pairS (Pi.single 0 m) G Ψ) := by
  set ψ := wfToL2 Ψ hΨ with hψ
  set P : UnitAddTorus (Fin N × Fin D) → ℂ := fun y => conj (ψ y) * g a y with hPdef
  set Pc : UnitAddTorus (Fin N × Fin D) → ℂ := fun y => conj (g a y) * ψ y with hPcdef
  have hP : Integrable P (torusMeasure (Fin N × Fin D)) := integrable_conj_mul ψ (g a)
  have hPc : Integrable Pc (torusMeasure (Fin N × Fin D)) :=
    (integrable_conj_mul (g a) ψ)
  have hpt : ∀ x, (currentFn ψ (fun b => g b) a x : ℂ) =
      (-Complex.I * N) * (marginal P x - marginal Pc x) := fun x => ofReal_currentFn _ _ a x
  simp only [hpt]
  rw [mFourierCoeff_const_mul_sub (integrable_marginal hP) (integrable_marginal hPc),
    mFourierCoeff_marginal hP, mFourierCoeff_marginal hPc]
  congr 1
  have e1 : ∫ y, mFourier (-m) (proj 0 y) * P y ∂torusMeasure (Fin N × Fin D) =
      ∫ y, conj (ψ y) * (mFourier (blockMom 0 (-m)) y * g a y) ∂torusMeasure (Fin N × Fin D) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hPdef, mFourier_blockMom]
    ring
  have e2 : ∫ y, mFourier (-m) (proj 0 y) * Pc y ∂torusMeasure (Fin N × Fin D) =
      ∫ y, conj (g a y) * (mFourier (blockMom 0 (-m)) y * ψ y) ∂torusMeasure (Fin N × Fin D) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hPcdef, mFourier_blockMom]
    ring
  rw [e1, e2, integral_conj_mul_mFourier_mul, integral_conj_mul_mFourier_mul]
  simp only [hG, hψ, mFourierCoeff_wfToL2_apply, curry_sub_blockMom_neg, pairS]
  have hcur : ∀ f : (Fin N → Mom D) → ℂ, ∑' n, f (Function.curry n) = ∑' pv, f pv :=
    fun f => (Equiv.curry (Fin N) (Fin D) ℤ).tsum_eq f
  rw [hcur (fun pv => conj (Ψ pv) * G (pv + (Pi.single (0 : Fin N) m : Fin N → Mom D))),
    hcur (fun pv => conj (G pv) * Ψ (pv + (Pi.single (0 : Fin N) m : Fin N → Mom D)))]

/-- `(j_Ψ)ₐ ∈ L¹(Λ)` for `ψ, ∂_{(0,a)} ψ ∈ L²(Λ^N)`. -/
theorem integrable_currentFn (ψ : TorusL2 (Fin N × Fin D))
    (g : Fin D → TorusL2 (Fin N × Fin D)) (a : Fin D) :
    Integrable (currentFn ψ (fun b => g b) a) (torusMeasure (Fin D)) := by
  refine ((integrable_marginal (integrable_conj_mul ψ (g a))).im.const_mul (2 * N : ℝ)).congr
    (Filter.Eventually.of_forall fun x => rfl)

/-- **Fourier coefficients of the current**, as integrals over `Λ^N` (cf. `density_eq_integral`):
`(ĵ_Ψ)ₐ(k) = 2N ∫_{Λ^N} e^{-ik·y₁} Im(conj ψ(y) ∂_{(0,a)}ψ(y)) dy`, `k = 2πm`. -/
theorem mFourierCoeff_currentFn (ψ : TorusL2 (Fin N × Fin D))
    (g : Fin D → TorusL2 (Fin N × Fin D)) (a : Fin D) (m : Mom D) :
    mFourierCoeff (fun x => (currentFn ψ (fun b => g b) a x : ℂ)) m =
      2 * N * ∫ y, mFourier (-m) (proj 0 y) * (((conj (ψ y) * g a y).im : ℝ) : ℂ)
        ∂torusMeasure (Fin N × Fin D) := by
  set P : UnitAddTorus (Fin N × Fin D) → ℂ := fun y => conj (ψ y) * g a y with hPdef
  set Pc : UnitAddTorus (Fin N × Fin D) → ℂ := fun y => conj (g a y) * ψ y with hPcdef
  have hP : Integrable P (torusMeasure (Fin N × Fin D)) := integrable_conj_mul ψ (g a)
  have hPc : Integrable Pc (torusMeasure (Fin N × Fin D)) := integrable_conj_mul (g a) ψ
  set E : C(UnitAddTorus (Fin N × Fin D), ℂ) :=
    (mFourier (-m)).comp ⟨proj 0, continuous_proj 0⟩ with hE
  have hpt : ∀ x, (currentFn ψ (fun b => g b) a x : ℂ) =
      (-Complex.I * N) * (marginal P x - marginal Pc x) := fun x => ofReal_currentFn _ _ a x
  simp only [hpt]
  rw [mFourierCoeff_const_mul_sub (integrable_marginal hP) (integrable_marginal hPc),
    mFourierCoeff_marginal hP, mFourierCoeff_marginal hPc]
  have him : ∀ y, mFourier (-m) (proj 0 y) * (((conj (ψ y) * g a y).im : ℝ) : ℂ) =
      (2 * Complex.I)⁻¹ * (E y * P y - E y * Pc y) := fun y => by
    rw [Complex.im_eq_sub_conj]
    simp only [hE, hPdef, hPcdef, ContinuousMap.comp_apply, ContinuousMap.coe_mk, map_mul,
      Complex.conj_conj]
    ring
  simp only [him]
  rw [integral_const_mul, integral_sub (integrable_cont_mul E hP) (integrable_cont_mul E hPc)]
  have alg : ∀ z w : ℂ, -Complex.I * N * (z - w) = 2 * N * ((2 * Complex.I)⁻¹ * (z - w)) := by
    intro z w
    rw [mul_inv, Complex.inv_I]
    ring
  exact alg _ _

/-- **`divCurrent` is the divergence of the current**: for `Ψ ∈ H²(Λ^N)` and the weak derivatives
`g a = ∂_{(0,a)} ψ` of `ψ = wfToL2 Ψ`, `divCurrent Ψ k = ∑ₐ i kₐ (ĵ_Ψ)ₐ(k)` with `kₐ = 2π mₐ`,
i.e. `divCurrent Ψ` is the coefficient sequence of the distribution `∇·j_Ψ`. -/
theorem divCurrent_eq_sum {Ψ : Wf N D} (hΨ : MemHsN 2 Ψ) (g : Fin D → TorusL2 (Fin N × Fin D))
    (hg : ∀ a, HasWeakDerivMulti (Pi.single (0, a) 1) (wfToL2 Ψ (memL2N_of_memHsN hΨ)) (g a))
    (m : Mom D) :
    divCurrent Ψ m = ∑ a, (2 * Real.pi * Complex.I * (m a : ℂ)) *
      mFourierCoeff (fun x => (currentFn (wfToL2 Ψ (memL2N_of_memHsN hΨ)) (fun b => g b) a x : ℂ))
        m := by
  have hΨ2 := memL2N_of_memHsN hΨ
  have h0 : ∀ pv : Fin N → Mom D, 0 ≤ kSqN pv := fun pv =>
    Finset.sum_nonneg fun j _ => kSq_nonneg (pv j)
  have hΨ1 : MemHsN 1 Ψ := Summable.of_nonneg_of_le
    (fun pv => mul_nonneg (by rw [pow_one]; linarith [h0 pv]) (sq_nonneg _))
    (fun pv => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [pow_one]; nlinarith [h0 pv, sq_nonneg (kSqN pv - 1)])
        (sq_nonneg _)) (hΨ.mul_left 2)
  set s : Fin N → Mom D := Pi.single 0 m with hs
  have hG : ∀ a, MemL2N (derivCoeff Ψ a) := memL2N_derivCoeff hΨ1
  simp only [fun a => mFourierCoeff_currentFn_eq hΨ2 g a (derivCoeff Ψ a)
    (mFourierCoeff_of_hasWeakDerivMulti_zero hΨ2 (hg a)) m]
  have hdiv := neg_divCurrent_eq_pairG m hΨ
  have key : ∑ a, (2 * Real.pi * Complex.I * (m a : ℂ)) *
      (pairS s Ψ (derivCoeff Ψ a) - pairS s (derivCoeff Ψ a) Ψ) = pairG m Ψ Ψ := by
    have hsub : ∀ a, pairS s Ψ (derivCoeff Ψ a) - pairS s (derivCoeff Ψ a) Ψ =
        ∑' p, (conj (Ψ p) * derivCoeff Ψ a (p + s) - conj (derivCoeff Ψ a p) * Ψ (p + s)) :=
      fun a => ((summable_pairS hΨ2 (hG a) s).tsum_sub (summable_pairS (hG a) hΨ2 s)).symm
    have hsum : ∀ a, Summable fun p => (2 * Real.pi * Complex.I * (m a : ℂ)) *
        (conj (Ψ p) * derivCoeff Ψ a (p + s) - conj (derivCoeff Ψ a p) * Ψ (p + s)) :=
      fun a => ((summable_pairS hΨ2 (hG a) s).sub (summable_pairS (hG a) hΨ2 s)).mul_left _
    simp only [hsub, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun a _ => hsum a, pairG]
    refine tsum_congr fun p => ?_
    have hp0 : (p + s) 0 = p 0 + m := by simp [hs]
    simp only [derivCoeff, hp0, fbG, kSq, Pi.add_apply, map_mul, Complex.conj_ofReal,
      Complex.conj_I, map_ofNat, map_intCast]
    push_cast
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    linear_combination ((2 * Real.pi) ^ 2 * (m a : ℂ) * (2 * (p 0 a : ℂ) + m a) *
      (conj (Ψ p) * Ψ (p + s))) * Complex.I_sq
  have e : divCurrent Ψ m = -(Complex.I * N * pairG m Ψ Ψ) := by rw [← hdiv, neg_neg]
  rw [e, ← key, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **`∂ₜρ = -∇·j` in the sense of distributions**: for `Ψ ∈ H²(Λ^N)` with weak derivatives
`g a = ∂_{(0,a)} ψ`, and `ρ' ∈ L²(Λ)`, the coefficient identity `ρ̂'(k) = -divCurrent Ψ k` holds
iff `∫_Λ ρ' φ = ∑ₐ ∫_Λ (j_Ψ)ₐ ∂ₐφ` for every smooth `1`-periodic test function `φ` on `ℝ^D`
(integrals over the unit box). -/
theorem neg_divCurrent_iff_weak {Ψ : Wf N D} (hΨ : MemHsN 2 Ψ)
    (g : Fin D → TorusL2 (Fin N × Fin D))
    (hg : ∀ a, HasWeakDerivMulti (Pi.single (0, a) 1) (wfToL2 Ψ (memL2N_of_memHsN hΨ)) (g a))
    (ρ' : TorusL2 (Fin D)) :
    (∀ m, mFourierCoeff ρ' m = -divCurrent Ψ m) ↔
      ∀ φ : (Fin D → ℝ) → ℂ, IsTorusTest φ →
        ∫ x in torusBox (Fin D), ρ' (torusProj x) * φ x =
          ∑ a, ∫ x in torusBox (Fin D),
            (currentFn (wfToL2 Ψ (memL2N_of_memHsN hΨ)) (fun b => g b) a (torusProj x) : ℂ) *
              pderiv a φ x := by
  set ψ := wfToL2 Ψ (memL2N_of_memHsN hΨ) with hψ
  set J : Fin D → UnitAddTorus (Fin D) → ℂ :=
    fun a x => (currentFn ψ (fun b => g b) a x : ℂ) with hJ
  have hJint : ∀ a, Integrable (J a) (torusMeasure (Fin D)) := fun a =>
    (integrable_currentFn ψ g a).ofReal
  have hdiv : ∀ m, divCurrent Ψ m =
      ∑ a, (2 * Real.pi * Complex.I * (m a : ℂ)) * mFourierCoeff (J a) m :=
    divCurrent_eq_sum hΨ g hg
  constructor
  · intro h φ hφ
    rw [integral_box_mul_eq_tsum ρ' hφ.1.continuous]
    have hterm : ∀ a, ∫ x in torusBox (Fin D), J a (torusProj x) * pderiv a φ x =
        ∑' n, boxCoeff (pderiv a φ) (-n) * mFourierCoeff (J a) n := fun a =>
      integral_box_mul_eq_tsum_of_integrable (hJint a) (hφ.pderiv a).1.continuous
        (summable_norm_boxCoeff (hφ.pderiv a))
    have hsum : ∀ a, Summable fun n => boxCoeff (pderiv a φ) (-n) * mFourierCoeff (J a) n :=
      fun a => by
        refine Summable.of_norm_bounded
          (((summable_norm_boxCoeff (hφ.pderiv a)).comp_injective neg_injective).mul_right
            (∫ t, ‖J a t‖ ∂torusMeasure (Fin D))) fun n => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_mFourierCoeff_le _ _) (norm_nonneg _)
    have hR : (∑ a, ∫ x in torusBox (Fin D), J a (torusProj x) * pderiv a φ x) =
        ∑ a, ∑' n, boxCoeff (pderiv a φ) (-n) * mFourierCoeff (J a) n :=
      Finset.sum_congr rfl fun a _ => hterm a
    refine Eq.trans ?_ hR.symm
    rw [← Summable.tsum_finsetSum fun a _ => hsum a]
    refine tsum_congr fun n => ?_
    rw [h n, hdiv n]
    simp only [boxCoeff_pderiv hφ, Pi.neg_apply, Int.cast_neg, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  · intro h m
    have h1 := h _ (isTorusTest_mFourier (-m))
    rw [integral_box_mul_mFourier] at h1
    rw [h1, hdiv m, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hp : (fun x => J a (torusProj x) * pderiv a (fun y => mFourier (-m) (torusProj y)) x) =
        fun x => (2 * Real.pi * Complex.I * (((-m) a : ℤ) : ℂ)) *
          (mFourier (-m) (torusProj x) * J a (torusProj x)) := funext fun x => by
      rw [pderiv_mFourier]
      ring
    have hc := boxCoeff_comp_torusProj (J a) m
    rw [boxCoeff] at hc
    rw [hp, integral_const_mul, hc]
    simp only [Pi.neg_apply, Int.cast_neg]
    ring

end QM.ManyBody.Torus
