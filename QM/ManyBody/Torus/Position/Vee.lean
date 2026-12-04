/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Position.Sobolev
import QM.ManyBody.Torus.Position.Phys
import QM.ManyBody.Torus.Operators
import QM.ManyBody.Torus.ContinuityEq
import ForMathlib.Analysis.Fourier.TorusL1
import ForMathlib.Analysis.Fourier.TorusReflect

/-!
# The interaction in position space

The paper's Hamiltonian contains `∑_{1 ≤ j < k ≤ N} V_ee(x_j - x_k)`, the operator of multiplication
by a function on `Λ^N`. The formalization uses its momentum-space form `veeAct`,
`(V_ee(x_j - x_k) Ψ)^(p⃗) = ∑_q V̂_ee(q) Ψ̂(p⃗ - q e_j + q e_k)`. This file states that the two
agree.

* **Assumption 2.1 in position space** (`PosVee`): `V_ee` a function on `Λ`,
  real and even a.e., with the form bound `V_ee² ≤ C (1 - Δ)` on trigonometric polynomials.
  It is equivalent to `VeeAssumption` for the Fourier coefficients (`posVee_veeAssumption`,
  `veeAssumption_posVee`).
* **The interaction as multiplication** (`veeAct_eq_mFourierCoeff`, `wfToL2_veeAct`): for
  `v ∈ L²(Λ)` and `Ψ ∈ L²(Λ^N)`, `y ↦ ∑_{j<k} v(y_j - y_k) ψ(y)` is integrable on `Λ^N` with Fourier
  coefficients `veeAct v̂ Ψ`; under Assumption 2.1 and `Ψ ∈ H¹` (the form domain, where
  `V_ee(x_j - x_k)` maps into `L²`), `wfToL2 (veeAct V̂_ee Ψ)` is that function almost everywhere.

All definitions and statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open MeasureTheory UnitAddTorus ForMathlib Set Filter
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## Assumption 2.1 in position space -/

/-- **Assumption 2.1 in position space** (without the normalization `H₀ ≥ 1`, see
`VeeAssumption`): `V_ee : Λ → ℂ` is real-valued and even almost everywhere, and satisfies the form
bound `V_ee² ≤ C (1 - Δ)`, tested on trigonometric polynomials `f` (a core of `1 - Δ`):
`‖V_ee f‖²_{L²} ≤ C ‖f‖²_{H¹}`, with `‖f‖²_{H¹} = ∑_k (1 + |k|²) |f̂(k)|²` (Notation 2.2). -/
structure PosVee (v : UnitAddTorus (Fin D) → ℂ) : Prop where
  real : ∀ᵐ y ∂torusMeasure (Fin D), (v y).im = 0
  even : ∀ᵐ y ∂torusMeasure (Fin D), v (-y) = v y
  form_bound : ∃ C : ℝ, ∀ (c : Fn D) (hc : (Function.support c).Finite),
    MemLp (fun y => v y * contOfCoeff c (summable_of_finite_support hc) y) 2
        (torusMeasure (Fin D)) ∧
      ∫ y, ‖v y * contOfCoeff c (summable_of_finite_support hc) y‖ ^ 2 ∂torusMeasure (Fin D) ≤
        C * ∑' m, (1 + kSq m) * ‖c m‖ ^ 2

/-- Position-space Assumption 2.1 implies `VeeAssumption` for the Fourier coefficients. -/
theorem posVee_veeAssumption {v : UnitAddTorus (Fin D) → ℂ} (h : PosVee v) :
    VeeAssumption (mFourierCoeff v) := by
  classical
  obtain ⟨C, hC⟩ := h.form_bound
  -- `v ∈ L²`, from the form bound at `f = 1`
  set δ : Fn D := Pi.single 0 1 with hδ
  have hδfin : (Function.support δ).Finite :=
    (Set.finite_singleton 0).subset fun m hm => by
      by_contra h0
      exact hm (by simp only [Set.mem_singleton_iff] at h0; simp [hδ, h0])
  have hone : ∀ y, contOfCoeff δ (summable_of_finite_support hδfin) y = 1 := fun y => by
    rw [contOfCoeff_apply, tsum_eq_single 0 (fun n hn => by simp [hδ, hn])]
    simp [hδ, mFourier_zero]
  have hv : MemLp v 2 (torusMeasure (Fin D)) := by
    have := (hC δ hδfin).1
    simpa only [hone, mul_one] using this
  set g : TorusL2 (Fin D) := hv.toLp v with hg
  have hgv : (g : UnitAddTorus (Fin D) → ℂ) =ᵐ[torusMeasure (Fin D)] v := hv.coeFn_toLp
  have hcoef : ∀ n, mFourierCoeff g n = mFourierCoeff v n := fun n =>
    mFourierCoeff_congr_ae hgv n
  -- evenness
  have heven : ∀ q, mFourierCoeff v (-q) = mFourierCoeff v q := by
    intro q
    have h1 : mFourierCoeff v q = ∫ y, mFourier (-q) (-y) • v (-y) ∂torusMeasure (Fin D) :=
      (integral_neg_eq_self (fun y => mFourier (-q) y • v y) (torusMeasure (Fin D))).symm
    rw [h1, mFourierCoeff]
    refine integral_congr_ae (h.even.mono fun y hy => ?_)
    simp only [neg_neg, mFourier_neg_neg, hy]
  -- reality
  have hreal : ∀ q, mFourierCoeff v (-q) = conj (mFourierCoeff v q) := by
    intro q
    have h2 := (forall_mFourierCoeff_neg_iff_ae_im g).2
      ((hgv.and h.real).mono fun y hy => by rw [hy.1]; exact hy.2) q
    rwa [hcoef, hcoef] at h2
  refine ⟨heven, fun q => by rw [← hreal, heven], C, fun c hc => ?_⟩
  have hcs := summable_of_finite_support hc
  obtain ⟨hP, hPb⟩ := hC c hc
  set P : TorusL2 (Fin D) := hP.toLp _ with hPdef
  have hPv : (P : UnitAddTorus (Fin D) → ℂ) =ᵐ[torusMeasure (Fin D)]
      fun y => v y * contOfCoeff c hcs y := hP.coeFn_toLp
  -- the Fourier coefficients of `V_ee f` are the convolution `V̂_ee ⋆ f̂`
  have hconv : ∀ m, mFourierCoeff P m = ∑' q, mFourierCoeff v q * c (m - q) := by
    intro m
    have e1 : mFourierCoeff P m = mFourierCoeff (fun t => contOfCoeff c hcs t * g t) m := by
      refine mFourierCoeff_congr_ae ((hPv.and hgv).mono fun y hy => ?_) m
      rw [hy.1, hy.2, mul_comm]
    rw [e1, mFourierCoeff_contOfCoeff_mul]
    rw [← (Equiv.subLeft m).tsum_eq]
    refine tsum_congr fun q => ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel, hcoef, mul_comm]
  -- Parseval
  have hpars : ∑' m, ‖mFourierCoeff P m‖ ^ 2 =
      ∫ y, ‖v y * contOfCoeff c hcs y‖ ^ 2 ∂torusMeasure (Fin D) := by
    rw [← integral_norm_sq_ofCoeff _ (summable_sq_mFourierCoeff P), ofCoeff_mFourierCoeff]
    exact integral_congr_ae (hPv.mono fun y hy => by simp only [hy])
  have hsum := summable_sq_mFourierCoeff P
  simp only [hconv] at hsum hpars
  exact ⟨hsum, hpars ▸ hPb⟩


/-- Converse of `posVee_veeAssumption`: the function on `Λ` with coefficients `V̂_ee` satisfies the
position-space Assumption 2.1. So the two formulations are equivalent. -/
theorem veeAssumption_posVee {Vee : Fn D} (h : VeeAssumption Vee) :
    PosVee (fnToL2 Vee (h.summable_sq)) := by
  classical
  set hL2 := h.summable_sq
  set v : TorusL2 (Fin D) := fnToL2 Vee hL2 with hvdef
  have hcv : ∀ n, mFourierCoeff v n = Vee n := mFourierCoeff_fnToL2 Vee hL2
  have hconjneg : ∀ n, mFourierCoeff v (-n) = conj (mFourierCoeff v n) := fun n => by
    rw [hcv, hcv, h.even, h.real]
  refine ⟨(forall_mFourierCoeff_neg_iff_ae_im v).1 hconjneg, ?_, ?_⟩
  · -- evenness: `v ∘ neg` has the same coefficients as `v`
    have hmp : MeasurePreserving (fun y : UnitAddTorus (Fin D) => -y) (torusMeasure (Fin D))
        (torusMeasure (Fin D)) := Measure.measurePreserving_neg _
    set w : TorusL2 (Fin D) := Lp.compMeasurePreserving _ hmp v with hw
    have hwv : (w : UnitAddTorus (Fin D) → ℂ) =ᵐ[torusMeasure (Fin D)] fun y => v (-y) :=
      Lp.coeFn_compMeasurePreserving v hmp
    have hcw : ∀ n, mFourierCoeff w n = mFourierCoeff v n := by
      intro n
      rw [mFourierCoeff_congr_ae hwv n]
      have h1 : mFourierCoeff (fun y => v (-y)) n =
          ∫ y, mFourier (-n) (-y) • v y ∂torusMeasure (Fin D) := by
        have := integral_neg_eq_self (fun y => mFourier (-n) (-y) • v y) (torusMeasure (Fin D))
        simp only [neg_neg] at this
        exact this
      have h2 : mFourierCoeff v (-n) = ∫ y, mFourier (-n) (-y) • v y ∂torusMeasure (Fin D) := by
        rw [mFourierCoeff]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [neg_neg, mFourier_neg_neg]
      rw [h1, ← h2, hcv, hcv, h.even]
    have hweq : w = v := eq_of_mFourierCoeff_eq hcw
    filter_upwards [hwv] with y hy
    rw [← hy, hweq]
  · obtain ⟨C, hC⟩ := h.form_bound
    refine ⟨C, fun c hc => ?_⟩
    have hcs := summable_of_finite_support hc
    set f := contOfCoeff c hcs with hf
    have hfinf : MemLp (f : UnitAddTorus (Fin D) → ℂ) ⊤ (torusMeasure (Fin D)) :=
      MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
        (Filter.Eventually.of_forall fun y => f.norm_coe_le_norm y)
    have hP : MemLp (fun y => v y * f y) 2 (torusMeasure (Fin D)) :=
      (Lp.memLp v).fun_mul hfinf
    refine ⟨hP, ?_⟩
    set P : TorusL2 (Fin D) := hP.toLp _ with hPdef
    have hPv : (P : UnitAddTorus (Fin D) → ℂ) =ᵐ[torusMeasure (Fin D)]
        fun y => v y * f y := hP.coeFn_toLp
    have hconv : ∀ m, mFourierCoeff P m = ∑' q, Vee q * c (m - q) := by
      intro m
      have e1 : mFourierCoeff P m = mFourierCoeff (fun t => f t * v t) m := by
        refine mFourierCoeff_congr_ae (hPv.mono fun y hy => ?_) m
        rw [hy, mul_comm]
      rw [e1, hf, mFourierCoeff_contOfCoeff_mul, ← (Equiv.subLeft m).tsum_eq]
      refine tsum_congr fun q => ?_
      simp only [Equiv.subLeft_apply, sub_sub_cancel, hcv, mul_comm]
    have hpars : ∑' m, ‖mFourierCoeff P m‖ ^ 2 =
        ∫ y, ‖v y * f y‖ ^ 2 ∂torusMeasure (Fin D) := by
      rw [← integral_norm_sq_ofCoeff _ (summable_sq_mFourierCoeff P), ofCoeff_mFourierCoeff]
      exact integral_congr_ae (hPv.mono fun y hy => by simp only [hy])
    simp only [hconv] at hpars
    rw [← hpars]
    exact (hC c hc).2

/-! ## The interaction as a multiplication operator -/

/-- The interaction potential on `Λ^N`: `y ↦ ∑_{1 ≤ j < k ≤ N} v(y_j - y_k)`, `y_j = proj j y`. -/
noncomputable def pairPotFn (v : UnitAddTorus (Fin D) → ℂ) (y : UnitAddTorus (Fin N × Fin D)) : ℂ :=
  ∑ j, ∑ k, if j < k then v (proj j y - proj k y) else 0

/-- The pair difference `y ↦ y_j - y_k` as an additive homomorphism `Λ^N → Λ`. -/
def pairDiffHom (j k : Fin N) : UnitAddTorus (Fin N × Fin D) →+ UnitAddTorus (Fin D) where
  toFun y := proj j y - proj k y
  map_zero' := by
    funext a
    simp [proj]
  map_add' y z := by
    funext a
    simp only [proj, Pi.add_apply, Pi.sub_apply]
    abel

theorem continuous_pairDiff (j k : Fin N) :
    Continuous fun y : UnitAddTorus (Fin N × Fin D) => proj j y - proj k y :=
  (continuous_proj j).sub (continuous_proj k)

/-- For `j ≠ k`, `y ↦ y_j - y_k` maps the Haar measure of `Λ^N` to that of `Λ`. -/
theorem measurePreserving_pairDiff {j k : Fin N} (hjk : j ≠ k) :
    MeasurePreserving (fun y : UnitAddTorus (Fin N × Fin D) => proj j y - proj k y)
      (torusMeasure (Fin N × Fin D)) (torusMeasure (Fin D)) := by
  have hc := continuous_pairDiff (D := D) j k
  have hc' : Continuous (pairDiffHom (D := D) j k) := hc
  have hsurj : Function.Surjective (pairDiffHom (D := D) j k) := by
    intro x
    refine ⟨fun ja => if ja.1 = j then x ja.2 else 0, ?_⟩
    funext a
    simp [pairDiffHom, proj, Ne.symm hjk]
  have : (Measure.map (fun y : UnitAddTorus (Fin N × Fin D) => proj j y - proj k y)
      (torusMeasure (Fin N × Fin D))).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map _ (pairDiffHom j k) hc' hsurj
      (by rw [cocompact_eq_bot]; exact tendsto_bot)
  have : IsProbabilityMeasure (Measure.map
      (fun y : UnitAddTorus (Fin N × Fin D) => proj j y - proj k y)
      (torusMeasure (Fin N × Fin D))) := inferInstance
  exact ⟨hc.measurable, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

/-- `pairPotFn v` depends only on the a.e. class of `v`: the pair differences `y ↦ y_j - y_k`
(`j ≠ k`) preserve measure (`measurePreserving_pairDiff`). -/
theorem pairPotFn_congr_ae {v w : UnitAddTorus (Fin D) → ℂ} (h : v =ᵐ[torusMeasure (Fin D)] w) :
    pairPotFn (N := N) v =ᵐ[torusMeasure (Fin N × Fin D)] pairPotFn w := by
  have hjk : ∀ j k : Fin N, j < k → ∀ᵐ y ∂torusMeasure (Fin N × Fin D),
      v (proj j y - proj k y) = w (proj j y - proj k y) := fun j k hlt =>
    (measurePreserving_pairDiff (D := D) hlt.ne).quasiMeasurePreserving.ae_eq_comp h
  have hall : ∀ᵐ y ∂torusMeasure (Fin N × Fin D), ∀ j k : Fin N, j < k →
      v (proj j y - proj k y) = w (proj j y - proj k y) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun k => ?_
    by_cases hlt : j < k
    · exact (hjk j k hlt).mono fun y hy _ => hy
    · exact Eventually.of_forall fun y h' => absurd h' hlt
  filter_upwards [hall] with y hy
  simp only [pairPotFn]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hlt
  · exact hy j k hlt
  · rfl

/-- The momentum transfer of the pair `(j, k)`, uncurried: `q e_j - q e_k`. -/
def pairMom (j k : Fin N) (q : Mom D) : Fin N × Fin D → ℤ := blockMom j q + blockMom k (-q)

theorem pairMom_injective {j k : Fin N} (hjk : j ≠ k) :
    Function.Injective (pairMom (D := D) j k) := by
  intro q q' h
  funext a
  have := congrFun h (j, a)
  simpa [pairMom, blockMom, hjk] using this

/-- `e^{2πi q·(y_j - y_k)}` is the plane wave `pairMom j k q` on `Λ^N`. -/
theorem mFourier_pairDiff (j k : Fin N) (q : Mom D) (y : UnitAddTorus (Fin N × Fin D)) :
    mFourier q (proj j y - proj k y) = mFourier (pairMom j k q) y := by
  rw [pairMom, mFourier_add, mFourier_blockMom, mFourier_blockMom, sub_eq_add_neg,
    mFourier_add_apply]
  congr 1
  have := mFourier_neg_neg (-q) (proj k y)
  rwa [neg_neg] at this

/-- Shifting by `pairMom j k q`, curried. -/
theorem curry_sub_pairMom {j k : Fin N} (hjk : j ≠ k) (pv : Fin N → Mom D) (q : Mom D) :
    Function.curry (Function.uncurry pv - pairMom j k q) =
      Function.update (Function.update pv j (pv j - q)) k (pv k + q) := by
  funext i a
  by_cases hik : i = k
  · subst hik
    simp [pairMom, blockMom, Ne.symm hjk]
  · by_cases hij : i = j
    · subst hij
      simp [pairMom, blockMom, hik]
    · simp [pairMom, blockMom, hik, hij]

/-- **Fourier coefficients of `v(y_j - y_k)`**: for `v ∈ L²(Λ)` and `j ≠ k`, the coefficients on
`Λ^N` are `v̂(q)` at `q e_j - q e_k` and zero elsewhere. -/
theorem mFourierCoeff_comp_pairDiff {v : UnitAddTorus (Fin D) → ℂ}
    (hv : MemLp v 2 (torusMeasure (Fin D))) {j k : Fin N} (hjk : j ≠ k)
    (r : Fin N × Fin D → ℤ) :
    mFourierCoeff (fun y => v (proj j y - proj k y)) r =
      Function.extend (pairMom j k) (mFourierCoeff v) 0 r := by
  classical
  have hmp := measurePreserving_pairDiff (D := D) hjk
  set V : TorusL2 (Fin D) := hv.toLp v with hVdef
  set T : TorusL2 (Fin D) →ₗᵢ[ℂ] TorusL2 (Fin N × Fin D) := Lp.compMeasurePreservingₗᵢ ℂ
    (fun y : UnitAddTorus (Fin N × Fin D) => proj j y - proj k y) hmp with hT
  have hTapp : ∀ W : TorusL2 (Fin D), ⇑(T W) =ᵐ[torusMeasure (Fin N × Fin D)]
      fun y => W (proj j y - proj k y) := fun W => Lp.coeFn_compMeasurePreserving W hmp
  have hTV : ⇑(T V) =ᵐ[torusMeasure (Fin N × Fin D)] fun y => v (proj j y - proj k y) :=
    (hTapp V).trans (hmp.quasiMeasurePreserving.ae_eq_comp hv.coeFn_toLp)
  have hTb : ∀ q, T (torusBasis q) = torusBasis (pairMom j k q) := by
    intro q
    refine Lp.ext ?_
    have h1 := hmp.quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := 2) (μ := torusMeasure (Fin D)) (𝕜 := ℂ) (mFourier q))
    rw [torusBasis_apply, torusBasis_apply]
    filter_upwards [hTapp (ContinuousMap.toLp 2 (torusMeasure (Fin D)) ℂ (mFourier q)), h1,
      ContinuousMap.coeFn_toLp (p := 2) (μ := torusMeasure (Fin N × Fin D)) (𝕜 := ℂ)
        (mFourier (pairMom j k q))] with y hy1 hy2 hy3
    rw [hy1, hy3]
    simp only [Function.comp_apply] at hy2
    rw [hy2, mFourier_pairDiff]
  have hS := ((torusBasis.hasSum_repr V).mapL T.toContinuousLinearMap).mapL
    (innerSL ℂ (torusBasis r))
  have hval : ∀ q, (innerSL ℂ (torusBasis r)) (T.toContinuousLinearMap
      (torusBasis.repr V q • torusBasis q)) =
      mFourierCoeff v q * (if r = pairMom j k q then 1 else 0) := by
    intro q
    simp only [LinearIsometry.coe_toContinuousLinearMap, map_smul, hTb, innerSL_apply_apply,
      orthonormal_iff_ite.mp torusBasis.orthonormal, torusBasis_repr, smul_eq_mul]
    rw [mFourierCoeff_congr_ae hv.coeFn_toLp]
  simp only [hval] at hS
  have hlhs : (innerSL ℂ (torusBasis r)) (T.toContinuousLinearMap V) =
      mFourierCoeff (fun y => v (proj j y - proj k y)) r := by
    simp only [innerSL_apply_apply, LinearIsometry.coe_toContinuousLinearMap]
    rw [← HilbertBasis.repr_apply_apply, torusBasis_repr, mFourierCoeff_congr_ae hTV]
  rw [← hlhs]
  by_cases hr : ∃ q, pairMom j k q = r
  · obtain ⟨q₀, rfl⟩ := hr
    rw [(pairMom_injective hjk).extend_apply]
    refine hS.unique ?_
    convert hasSum_single (f := fun q => mFourierCoeff v q *
      (if pairMom j k q₀ = pairMom j k q then 1 else 0)) q₀ (fun q hq => ?_) using 1
    · simp
    · simp [(pairMom_injective hjk).ne (Ne.symm hq)]
  · rw [Function.extend_apply' _ _ _ hr]
    refine hS.unique ?_
    convert hasSum_zero using 1
    funext q
    have : ¬ r = pairMom j k q := fun h => hr ⟨q, h.symm⟩
    simp [this]

/-- Coefficients of `v(y_j - y_k) ψ(y)`: `∑_q v̂(q) ψ̂(n - q e_j + q e_k)`. -/
theorem mFourierCoeff_pairDiff_mul {v : UnitAddTorus (Fin D) → ℂ}
    (hv : MemLp v 2 (torusMeasure (Fin D))) {j k : Fin N} (hjk : j ≠ k)
    (ψ : TorusL2 (Fin N × Fin D)) (n : Fin N × Fin D → ℤ) :
    mFourierCoeff (fun y => v (proj j y - proj k y) * ψ y) n =
      ∑' q, mFourierCoeff v q * mFourierCoeff ψ (n - pairMom j k q) := by
  have hmp := measurePreserving_pairDiff (D := D) hjk
  have hW : MemLp (fun y => v (proj j y - proj k y)) 2 (torusMeasure (Fin N × Fin D)) :=
    hv.comp_measurePreserving hmp
  set W : TorusL2 (Fin N × Fin D) := hW.toLp _ with hWdef
  have hWae : ⇑W =ᵐ[torusMeasure (Fin N × Fin D)] fun y => v (proj j y - proj k y) :=
    hW.coeFn_toLp
  have hF : MemLp (fun y => conj (W y)) 2 (torusMeasure (Fin N × Fin D)) := (Lp.memLp W).star
  set F : TorusL2 (Fin N × Fin D) := hF.toLp _ with hFdef
  have hFae : ⇑F =ᵐ[torusMeasure (Fin N × Fin D)] fun y => conj (W y) := hF.coeFn_toLp
  have h1 : mFourierCoeff (fun y => v (proj j y - proj k y) * ψ y) n =
      ∫ y, conj (F y) * (mFourier (-n) y * ψ y) ∂torusMeasure (Fin N × Fin D) := by
    rw [mFourierCoeff]
    refine integral_congr_ae ?_
    filter_upwards [hWae, hFae] with y hy1 hy2
    rw [hy2, Complex.conj_conj, hy1, smul_eq_mul]
    ring
  have hFc : ∀ l, conj (mFourierCoeff F l) =
      Function.extend (pairMom j k) (mFourierCoeff v) 0 (-l) := by
    intro l
    rw [mFourierCoeff_congr_ae hFae, mFourierCoeff_conj, Complex.conj_conj,
      mFourierCoeff_congr_ae hWae, mFourierCoeff_comp_pairDiff hv hjk]
  rw [h1, integral_conj_mul_mFourier_mul]
  simp only [hFc, sub_neg_eq_add]
  rw [← (Equiv.neg (Fin N × Fin D → ℤ)).tsum_eq]
  simp only [Equiv.neg_apply, neg_neg, neg_add_eq_sub]
  rw [extend_zero_mul (pairMom_injective hjk) (mFourierCoeff v)
    (fun l => mFourierCoeff ψ (n - l)), tsum_extend_zero (pairMom_injective hjk)]

/-- `y ↦ ∑_{j<k} v(y_j - y_k)` is in `L²(Λ^N)` for `v ∈ L²(Λ)`. -/
theorem memLp_pairPotFn {v : UnitAddTorus (Fin D) → ℂ} (hv : MemLp v 2 (torusMeasure (Fin D))) :
    MemLp (pairPotFn (N := N) v) 2 (torusMeasure (Fin N × Fin D)) := by
  have h : ∀ j k : Fin N, MemLp (fun y : UnitAddTorus (Fin N × Fin D) =>
      if j < k then v (proj j y - proj k y) else 0) 2 (torusMeasure (Fin N × Fin D)) := by
    intro j k
    by_cases hjk : j < k
    · simp only [hjk, ite_true]
      exact hv.comp_measurePreserving (measurePreserving_pairDiff hjk.ne)
    · simp only [hjk, ite_false]
      exact MemLp.zero
  exact memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun k _ => h j k

/-- `y ↦ ∑_{j<k} v(y_j - y_k) ψ(y)` is integrable on `Λ^N` for `v ∈ L²(Λ)`, `ψ ∈ L²(Λ^N)`. -/
theorem integrable_pairPotFn_mul {v : UnitAddTorus (Fin D) → ℂ}
    (hv : MemLp v 2 (torusMeasure (Fin D))) (ψ : TorusL2 (Fin N × Fin D)) :
    Integrable (fun y => pairPotFn v y * ψ y) (torusMeasure (Fin N × Fin D)) := by
  exact (memLp_pairPotFn hv).integrable_mul (Lp.memLp ψ)

/-- **The interaction in position space, `L²` level**: for `v ∈ L²(Λ)` and `Ψ ∈ L²(Λ^N)`, the
function `y ↦ ∑_{j<k} v(y_j - y_k) ψ(y)` (in `L¹(Λ^N)`, `ψ = wfToL2 Ψ`) has Fourier coefficients
`veeAct v̂ Ψ`, i.e. `∑_{j<k} ∑_q v̂(q) Ψ̂(p⃗ - q e_j + q e_k)`. -/
theorem veeAct_eq_mFourierCoeff {v : UnitAddTorus (Fin D) → ℂ}
    (hv : MemLp v 2 (torusMeasure (Fin D))) (Ψ : Wf N D) (hΨ : MemL2N Ψ) (pv : Fin N → Mom D) :
    veeAct (mFourierCoeff v) Ψ pv =
      mFourierCoeff (fun y => pairPotFn v y * wfToL2 Ψ hΨ y) (Function.uncurry pv) := by
  classical
  set ψ := wfToL2 Ψ hΨ with hψ
  have hterm : ∀ j k : Fin N, Integrable
      (fun y => (if j < k then v (proj j y - proj k y) else 0) * ψ y)
      (torusMeasure (Fin N × Fin D)) := by
    intro j k
    by_cases hjk : j < k
    · simp only [hjk, ite_true]
      exact (hv.comp_measurePreserving (measurePreserving_pairDiff hjk.ne)).integrable_mul
        (Lp.memLp ψ)
    · simp only [hjk, ite_false, zero_mul]
      exact integrable_zero _ _ _
  have hsplit : (fun y => pairPotFn v y * ψ y) =
      fun y => ∑ j, ∑ k, (if j < k then v (proj j y - proj k y) else 0) * ψ y := by
    funext y
    simp only [pairPotFn, Finset.sum_mul]
  rw [hsplit, mFourierCoeff]
  show _ = ∫ t, _ ∂torusMeasure (Fin N × Fin D)
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_cont_mul (mFourier _) (hterm j k)]
  simp only [veeAct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => integrable_cont_mul (mFourier _) (hterm j k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hjk : j < k
  · simp only [hjk, ite_true]
    have h := mFourierCoeff_pairDiff_mul hv hjk.ne ψ (Function.uncurry pv)
    rw [mFourierCoeff] at h
    simp only [smul_eq_mul] at h
    refine Eq.trans ?_ h.symm
    refine tsum_congr fun q => ?_
    rw [hψ, mFourierCoeff_wfToL2_apply, curry_sub_pairMom hjk.ne]
  · simp [hjk]

/-- Under Assumption 2.1, `veeAct V̂_ee` maps `H¹(Λ^N)` into `L²(Λ^N)`. -/
theorem memL2N_veeAct [NeZero N] {Vee : Fn D} (hVee : VeeAssumption Vee) {Ψ : Wf N D}
    (hΨ : MemHsN 1 Ψ) :
    MemL2N (veeAct Vee Ψ) := by
  obtain ⟨C, -, h⟩ := ne_veeAct_bound (N := N) hVee
  exact (h Ψ hΨ).1

/-- Position-space Assumption 2.1 gives `V_ee ∈ L²(Λ)` (test the form bound on `f = 1`). -/
theorem PosVee.memLp {v : UnitAddTorus (Fin D) → ℂ} (h : PosVee v) :
    MemLp v 2 (torusMeasure (Fin D)) := by
  classical
  obtain ⟨C, hC⟩ := h.form_bound
  set δ : Fn D := Pi.single 0 1 with hδ
  have hδfin : (Function.support δ).Finite :=
    (Set.finite_singleton 0).subset fun m hm => by
      by_contra h0
      exact hm (by simp only [Set.mem_singleton_iff] at h0; simp [hδ, h0])
  have hone : ∀ y, contOfCoeff δ (summable_of_finite_support hδfin) y = 1 := fun y => by
    rw [contOfCoeff_apply, tsum_eq_single 0 (fun n hn => by simp [hδ, hn])]
    simp [hδ, mFourier_zero]
  have := (hC δ hδfin).1
  simpa only [hone, mul_one] using this

/-- **The interaction in position space**: for `V̂_ee` satisfying Assumption 2.1, with
`v = fnToL2 V̂_ee` its `L²` function on `Λ`, and `Ψ ∈ H¹(Λ^N)`,
`wfToL2 (veeAct V̂_ee Ψ) = ∑_{j<k} v(x_j - x_k) ψ(x)` almost everywhere on `Λ^N`. -/
theorem wfToL2_veeAct [NeZero N] {Vee : Fn D} (hVee : VeeAssumption Vee) {Ψ : Wf N D}
    (hΨ : MemHsN 1 Ψ) :
    ⇑(wfToL2 (veeAct Vee Ψ) (memL2N_veeAct hVee hΨ)) =ᵐ[torusMeasure (Fin N × Fin D)]
      fun y => pairPotFn (fnToL2 Vee hVee.summable_sq) y * wfToL2 Ψ (memL2N_of_memHsN hΨ) y := by
  set v := fnToL2 Vee hVee.summable_sq with hvdef
  have hv : MemLp (⇑v) 2 (torusMeasure (Fin D)) := Lp.memLp v
  have hcv : mFourierCoeff (⇑v) = Vee := funext (mFourierCoeff_fnToL2 Vee _)
  refine (ae_eq_of_mFourierCoeff_eq (integrable_torusL2 _)
    (integrable_pairPotFn_mul hv _) fun n => ?_)
  have h := veeAct_eq_mFourierCoeff hv Ψ (memL2N_of_memHsN hΨ) (Function.curry n)
  rw [Function.uncurry_curry, hcv] at h
  rw [mFourierCoeff_wfToL2_apply, h]

/-- `wfToL2_veeAct` for an interaction given as a function on `Λ` (position-space
Assumption 2.1): `wfToL2 (veeAct v̂ Ψ) = ∑_{j<k} v(x_j - x_k) ψ(x)` a.e., for `Ψ ∈ H¹(Λ^N)`. -/
theorem wfToL2_veeAct_posVee [NeZero N] {v : UnitAddTorus (Fin D) → ℂ} (hv : PosVee v) {Ψ : Wf N D}
    (hΨ : MemHsN 1 Ψ) :
    ⇑(wfToL2 (veeAct (mFourierCoeff v) Ψ) (memL2N_veeAct (posVee_veeAssumption hv) hΨ))
      =ᵐ[torusMeasure (Fin N × Fin D)]
        fun y => pairPotFn v y * wfToL2 Ψ (memL2N_of_memHsN hΨ) y := by
  refine (ae_eq_of_mFourierCoeff_eq (integrable_torusL2 _)
    (integrable_pairPotFn_mul hv.memLp _) fun n => ?_)
  have h := veeAct_eq_mFourierCoeff hv.memLp Ψ (memL2N_of_memHsN hΨ) (Function.curry n)
  rw [Function.uncurry_curry] at h
  rw [mFourierCoeff_wfToL2_apply, h]

end QM.ManyBody.Torus
