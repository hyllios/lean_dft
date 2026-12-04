/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Position.N
import ForMathlib.Analysis.Fourier.TorusSobolevWeakGen

/-!
# `N`-body Sobolev spaces, the kinetic energy and `H¹₂` in position space

Under `wfToL2`, an `N`-body coefficient function `Ψ` is a function on `Λ^N = (ℝ/ℤ)^{N×D}`, the
coordinate `(j, a)` being the `a`-th Cartesian coordinate of particle `j`. This file states:

* **`H^s(Λ^N) = W^{s,2}(Λ^N)`** (`memHsN_iff_memWs`, `normHsSqN_equiv`): the paper's
  Fourier-weighted norm `‖Ψ‖²_{H^s} = ∑_{p⃗} (1 + |p⃗|^{2s}) |Ψ̂(p⃗)|²` (Notation 2.2, "the
  many-body Sobolev spaces, whose norm is defined analogously") defines the space of `L²`
  functions all of whose weak derivatives of order `≤ s` are in `L²`, with equivalent norms. This is
  the one-body theorem on the torus of dimension `N·D` (`kSqN_curry`: `|p⃗|²` is `|k|²` of the
  flattened label).
* **The kinetic energy** (`wfToL2_kinAct`): for `Ψ ∈ H²`, `kinAct Ψ` is `∑ⱼ -Δ_{x_j} ψ`, with
  `Δ_{x_j} = ∑ₐ ∂²_{(j,a)}` the sum of the weak second derivatives.
* **`|𝒫|²` and `H¹₂` in position space** (`HasTotalMomSq`, `MemH12Pos`, `memH12Pos_iff`): the
  total momentum `𝒫 = ∑ⱼ -i∇_{x_j}` gives `|𝒫|² = -∑ₐ (∑ⱼ ∂_{(j,a)})²`, taken in the sense of
  distributions; `MemH12Pos ψ` says `ψ ∈ H¹` and `|𝒫|²ψ ∈ H¹`, which is the paper's
  equivalent norm `‖(1 + |𝒫|²) ·‖_{H¹}` (Definition 2.5). The paper's boxed definition
  `D(H₀^{1/2}(1 + |𝒫|)²)` and the energy form are related to it in
  `DFT/Continuum/Torus/TimeDependent/Density/Momentum/Regularity/H12.lean` and `memH12Pos_iff_paper`.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open MeasureTheory UnitAddTorus ForMathlib

variable {N D : ℕ}

/-- `H^s ⊆ L²` for `N`-body coefficient functions. -/
theorem memL2N_of_memHsN {s : ℕ} {Ψ : Wf N D} (h : MemHsN s Ψ) : MemL2N Ψ :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun p => le_mul_of_one_le_left (sq_nonneg _) (by
      have := pow_nonneg (show 0 ≤ kSqN p from Finset.sum_nonneg fun j _ => kSq_nonneg (p j)) s
      linarith)) h

/-- `|p⃗|² = ∑ⱼ |pⱼ|²` is `|k|²` of the flattened label `(j, a) ↦ pⱼ a` on the torus of dimension
`N·D`. -/
theorem kSqN_curry (n : Fin N × Fin D → ℤ) : kSqN (Function.curry n) = torusKSq n := by
  simp only [kSqN, kSq, torusKSq, Fintype.sum_prod_type, Finset.mul_sum, Function.curry_apply]

/-! ## `H^s(Λ^N) = W^{s,2}(Λ^N)` -/

/-- The coefficients of `wfToL2 Ψ` at an uncurried label. -/
theorem mFourierCoeff_wfToL2_apply (Ψ : Wf N D) (hΨ : MemL2N Ψ) (n : Fin N × Fin D → ℤ) :
    mFourierCoeff (wfToL2 Ψ hΨ) n = Ψ (Function.curry n) := by
  rw [wfToL2, mFourierCoeff_ofCoeff, wfCoeff]

/-- The `H^s` weight sum of `wfToL2 Ψ` is the `N`-body one, reindexed by currying. -/
theorem sobolev_weight_wfToL2 (s : ℕ) (Ψ : Wf N D) (hΨ : MemL2N Ψ) :
    (fun n : Fin N × Fin D → ℤ => (1 + torusKSq n ^ s) * ‖mFourierCoeff (wfToL2 Ψ hΨ) n‖ ^ 2) =
      (fun pv => (1 + kSqN pv ^ s) * ‖Ψ pv‖ ^ 2) ∘ Equiv.curry (Fin N) (Fin D) ℤ := by
  funext n
  simp only [Function.comp_apply, mFourierCoeff_wfToL2_apply, ← kSqN_curry]
  rfl


/-- **`N`-body `H^s` is the Sobolev space of weak derivatives**: for `Ψ ∈ L²(Λ^N)`,
`∑_{p⃗} (1 + |p⃗|^{2s}) |Ψ̂(p⃗)|² < ∞` iff every weak derivative `∂^α ψ` (`α` a multi-index over
the `N·D` coordinates, `|α| ≤ s`) of `ψ = wfToL2 Ψ` exists in `L²(Λ^N)`. -/
theorem memHsN_iff_memWs (s : ℕ) (Ψ : Wf N D) (hΨ : MemL2N Ψ) :
    MemHsN s Ψ ↔ MemWs s (wfToL2 Ψ hΨ) := by
  rw [← summable_sobolev_iff_hasWeakDerivMulti, sobolev_weight_wfToL2, Equiv.summable_iff]
  rfl

/-- **Norm equivalence** for `N`-body `H^s`:
`c ‖Ψ‖²_{H^s} ≤ ∑_{|α| ≤ s} ‖∂^α ψ‖²_{L²(Λ^N)} ≤ C ‖Ψ‖²_{H^s}` for any family `g α` of weak
derivatives of `ψ = wfToL2 Ψ`, with constants depending only on `N`, `D`, `s`. -/
theorem normHsSqN_equiv (N D s : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (Ψ : Wf N D) (hΨ : MemL2N Ψ) (g : (Fin N × Fin D → ℕ) → TorusL2 (Fin N × Fin D)),
      (∀ α ∈ multiIdxLeOn (Fin N × Fin D) s, HasWeakDerivMulti α (wfToL2 Ψ hΨ) (g α)) →
        c * normHsSqN s Ψ ≤ ∑ α ∈ multiIdxLeOn (Fin N × Fin D) s, ‖g α‖ ^ 2 ∧
          ∑ α ∈ multiIdxLeOn (Fin N × Fin D) s, ‖g α‖ ^ 2 ≤ C * normHsSqN s Ψ := by
  obtain ⟨c, C, hc, hC, h⟩ := sobolev_norm_equiv (Fin N × Fin D) s
  refine ⟨c, C, hc, hC, fun Ψ hΨ g hg => ?_⟩
  obtain ⟨-, h1, h2⟩ := h (wfToL2 Ψ hΨ) g hg
  have e : ∑' n, (1 + torusKSq n ^ s) * ‖mFourierCoeff (wfToL2 Ψ hΨ) n‖ ^ 2 = normHsSqN s Ψ := by
    rw [sobolev_weight_wfToL2]
    exact (Equiv.curry (Fin N) (Fin D) ℤ).tsum_eq fun pv => (1 + kSqN pv ^ s) * ‖Ψ pv‖ ^ 2
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

/-! ## The kinetic energy -/

/-- `kinAct Ψ ∈ L²` for `Ψ ∈ H²`. -/
theorem memL2N_kinAct {Ψ : Wf N D} (hΨ : MemHsN 2 Ψ) : MemL2N (kinAct Ψ) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => by
    simp only [kinAct, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hΨ

/-- **The kinetic energy in position space**: for `Ψ ∈ H²(Λ^N)` and any family `g (j, a)` of weak
second derivatives `∂²_{(j,a)} ψ` of `ψ = wfToL2 Ψ` (they exist, by `memHsN_iff_memWs`),
`wfToL2 (kinAct Ψ) = -∑_{j,a} ∂²_{(j,a)} ψ = ∑ⱼ -Δ_{x_j} ψ`. -/
theorem wfToL2_kinAct {Ψ : Wf N D} (hΨ : MemHsN 2 Ψ) (g : Fin N × Fin D → TorusL2 (Fin N × Fin D))
    (hg : ∀ ja, HasWeakDerivMulti (Pi.single ja 2) (wfToL2 Ψ (memL2N_of_memHsN hΨ)) (g ja)) :
    wfToL2 (kinAct Ψ) (memL2N_kinAct hΨ) = -∑ ja, g ja := by
  refine eq_of_mFourierCoeff_eq fun n => ?_
  have hlin : mFourierCoeff (⇑(-∑ ja, g ja)) n = -∑ ja, mFourierCoeff (g ja) n := by
    simp only [← torusBasis_repr, map_neg, map_sum, lp.coeFn_neg, lp.coeFn_sum, Pi.neg_apply,
      Finset.sum_apply]
  rw [hlin, mFourierCoeff_wfToL2_apply, kinAct, kSqN_curry, torusKSq]
  have hg' : ∀ ja, mFourierCoeff (g ja) n =
      (2 * Real.pi * Complex.I * (n ja : ℂ)) ^ 2 * Ψ (Function.curry n) := fun ja => by
    rw [(hasWeakDerivMulti_iff _ _ _).mp (hg ja) n, mFourierCoeff_wfToL2_apply,
      Fintype.prod_eq_single ja (fun b hb => by simp [hb])]
    simp
  simp only [hg', ← Finset.sum_mul, ← neg_mul]
  congr 1
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ja _ => ?_
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ## The total momentum and `H¹₂` in position space -/

/-- The action of `|𝒫|² = -∑ₐ (∑ⱼ ∂_{(j,a)})²` on a test function on `ℝ^{N×D}`:
`|𝒫|²φ = -∑ₐ ∑ⱼ ∑ₖ ∂_{(j,a)} ∂_{(k,a)} φ`. -/
noncomputable def totalMomSqTest (φ : (Fin N × Fin D → ℝ) → ℂ) : (Fin N × Fin D → ℝ) → ℂ :=
  fun x => -∑ a, ∑ j, ∑ k, pderiv (j, a) (pderiv (k, a) φ) x

/-- `G = |𝒫|²ψ` in the sense of distributions: `∫ ψ |𝒫|²φ = ∫ G φ` for every smooth periodic
test function `φ` (`|𝒫|²` is a real, even constant-coefficient operator, so it is its own
transpose for the bilinear pairing used by `HasWeakDerivMulti`). -/
def HasTotalMomSq (ψ G : TorusL2 (Fin N × Fin D)) : Prop :=
  ∀ φ : (Fin N × Fin D → ℝ) → ℂ, IsTorusTest φ →
    ∫ x in torusBox (Fin N × Fin D), ψ (torusProj x) * totalMomSqTest φ x =
      ∫ x in torusBox (Fin N × Fin D), G (torusProj x) * φ x

/-- `ψ ∈ H¹₂` in position space: `ψ ∈ H¹ = W^{1,2}(Λ^N)` and `|𝒫|²ψ` (distributional) is an
`L²` function in `H¹`. This is "`‖(1 + |𝒫|²) ψ‖_{H¹} < ∞`", the norm the paper states to be
equivalent to `‖·‖_{H¹₂}` (Definition 2.5). The paper's boxed definition
`D(H₀^{1/2}(1 + |𝒫|)²)` (the primary match) and its energy form `E₂(ψ) < ∞` are shown equivalent to
it in `memH12Pos_iff_paper` (`DFT/Continuum/Torus/TimeDependent/Density/Position/Main.lean`). -/
def MemH12Pos (ψ : TorusL2 (Fin N × Fin D)) : Prop :=
  MemWs 1 ψ ∧ ∃ G : TorusL2 (Fin N × Fin D), HasTotalMomSq ψ G ∧ MemWs 1 G

/-- The symbol `|P|² = (2π)² ∑ₐ (∑ⱼ n(j,a))²` of `|𝒫|²` at an uncurried label. -/
noncomputable def pSymN (n : Fin N × Fin D → ℤ) : ℝ :=
  (2 * Real.pi) ^ 2 * ∑ a, (∑ j, ((n (j, a) : ℤ) : ℝ)) ^ 2

/-- `|P|²` of the curried label is `pSymN`. -/
theorem kSq_totalMom_curry (n : Fin N × Fin D → ℤ) :
    kSq (totalMom (Function.curry n)) = pSymN n := by
  simp only [kSq, totalMom, pSymN, Finset.sum_apply, Function.curry_apply, Int.cast_sum]

/-- `pSymN` is even. -/
theorem pSymN_neg (n : Fin N × Fin D → ℤ) : pSymN (-n) = pSymN n := by
  simp only [pSymN, Pi.neg_apply, Int.cast_neg, Finset.sum_neg_distrib, neg_sq]

/-- `|P|² = -∑ₐ ∑ⱼ ∑ₖ (2πi n(j,a)) (2πi n(k,a))`. -/
theorem pSymN_eq_sum (n : Fin N × Fin D → ℤ) :
    ((pSymN n : ℝ) : ℂ) = -∑ a, ∑ j, ∑ k,
      (2 * Real.pi * Complex.I * (n (j, a) : ℂ)) * (2 * Real.pi * Complex.I * (n (k, a) : ℂ)) := by
  have h : ∀ x y : ℂ, (2 * Real.pi * Complex.I * x) * (2 * Real.pi * Complex.I * y) =
      -((2 * Real.pi) ^ 2 * (x * y)) := by
    intro x y
    ring_nf
    rw [Complex.I_sq]
    ring
  simp only [h, Finset.sum_neg_distrib, neg_neg, ← Finset.mul_sum, pSymN]
  push_cast
  simp only [sq, Finset.sum_mul]

/-- `|𝒫|² e^{2πi m·x} = |P|² e^{2πi m·x}`. -/
theorem totalMomSqTest_mFourier (m : Fin N × Fin D → ℤ) (x : Fin N × Fin D → ℝ) :
    totalMomSqTest (fun y => mFourier m (torusProj y)) x =
      (pSymN m : ℂ) * mFourier m (torusProj x) := by
  have h : ∀ a j k, pderiv (j, a) (pderiv (k, a) fun y => mFourier m (torusProj y)) x =
      (2 * Real.pi * Complex.I * (m (j, a) : ℂ)) * (2 * Real.pi * Complex.I * (m (k, a) : ℂ)) *
        mFourier m (torusProj x) := by
    intro a j k
    have := pderivList_mFourier m [(j, a), (k, a)] x
    simpa [pderivList, mul_assoc] using this
  simp only [totalMomSqTest, h, pSymN_eq_sum, ← Finset.sum_mul, neg_mul]

/-- `|𝒫|²φ` is continuous for a test function `φ`. -/
theorem continuous_totalMomSqTest {φ : (Fin N × Fin D → ℝ) → ℂ} (hφ : IsTorusTest φ) :
    Continuous (totalMomSqTest φ) := by
  have hc : ∀ a j k, Continuous (pderiv (j, a) (pderiv (k, a) φ)) := fun a j k =>
    (hφ.pderivList [(j, a), (k, a)]).1.continuous
  exact (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ => hc a j k).neg

/-- Integration by parts: the box coefficient of `|𝒫|²φ` is `|P|²` times that of `φ`. -/
theorem boxCoeff_totalMomSqTest {φ : (Fin N × Fin D → ℝ) → ℂ} (hφ : IsTorusTest φ)
    (m : Fin N × Fin D → ℤ) : boxCoeff (totalMomSqTest φ) m = (pSymN m : ℂ) * boxCoeff φ m := by
  have hint : ∀ a j k, Integrable
      (fun x => mFourier (-m) (torusProj x) * pderiv (j, a) (pderiv (k, a) φ) x)
      (volume.restrict (torusBox (Fin N × Fin D))) := fun a j k =>
    integrableOn_torusBox ((isTorusTest_mFourier (-m)).1.continuous.mul
      (hφ.pderivList [(j, a), (k, a)]).1.continuous)
  have hterm : ∀ a j k, boxCoeff (pderiv (j, a) (pderiv (k, a) φ)) m =
      (2 * Real.pi * Complex.I * (m (j, a) : ℂ)) * (2 * Real.pi * Complex.I * (m (k, a) : ℂ)) *
        boxCoeff φ m := fun a j k => by
    have := boxCoeff_pderivList hφ [(j, a), (k, a)] m
    simpa [pderivList, mul_assoc] using this
  have hsum : boxCoeff (totalMomSqTest φ) m =
      -∑ a, ∑ j, ∑ k, boxCoeff (pderiv (j, a) (pderiv (k, a) φ)) m := by
    simp only [boxCoeff, totalMomSqTest, mul_neg, Finset.mul_sum]
    rw [integral_neg, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => hint a j k]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint a j k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hint a j k]
  rw [hsum]
  simp only [hterm, pSymN_eq_sum, ← Finset.sum_mul, neg_mul]

/-- **`|𝒫|²` in coefficients**: `G = |𝒫|²ψ` in the sense of distributions iff
`Ĝ(n) = |P|² ψ̂(n)` for all `n`. -/
theorem hasTotalMomSq_iff (ψ G : TorusL2 (Fin N × Fin D)) :
    HasTotalMomSq ψ G ↔ ∀ n, mFourierCoeff G n = (pSymN n : ℂ) * mFourierCoeff ψ n := by
  constructor
  · intro h n
    have h1 := h _ (isTorusTest_mFourier (-n))
    have hfun : (fun x => ψ (torusProj x) *
        totalMomSqTest (fun y => mFourier (-n) (torusProj y)) x) =
        fun x => (pSymN n : ℂ) * (ψ (torusProj x) * mFourier (-n) (torusProj x)) := by
      funext x
      rw [totalMomSqTest_mFourier, pSymN_neg]
      ring
    rw [hfun, integral_const_mul, integral_box_mul_mFourier, integral_box_mul_mFourier] at h1
    exact h1.symm
  · intro h φ hφ
    rw [integral_box_mul_eq_tsum ψ (continuous_totalMomSqTest hφ),
      integral_box_mul_eq_tsum G hφ.1.continuous]
    refine tsum_congr fun n => ?_
    rw [boxCoeff_totalMomSqTest hφ, h, pSymN_neg]
    ring

/-- `|𝒫|²Ψ` in coefficients: `Ψ̂(p⃗) ↦ |P|² Ψ̂(p⃗)`. -/
noncomputable def pSqN (Ψ : Wf N D) : Wf N D := fun pv => (kSq (totalMom pv) : ℂ) * Ψ pv

/-- `MemH12 Ψ` iff `Ψ ∈ H¹` and `|𝒫|²Ψ ∈ H¹`. -/
theorem memH12_iff_memHsN_one_pSqN (Ψ : Wf N D) :
    MemH12 Ψ ↔ MemHsN 1 Ψ ∧ MemHsN 1 (pSqN Ψ) := by
  have h0 : ∀ pv : Fin N → Mom D, 0 ≤ kSqN pv := fun pv =>
    Finset.sum_nonneg fun j _ => kSq_nonneg (pv j)
  have e : ∀ pv, (1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv) * ‖Ψ pv‖ ^ 2 =
      (1 + kSqN pv ^ 1) * ‖Ψ pv‖ ^ 2 + (1 + kSqN pv ^ 1) * ‖pSqN Ψ pv‖ ^ 2 := by
    intro pv
    simp only [pSqN, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, pow_one]
    ring
  have hA : ∀ pv, 0 ≤ (1 + kSqN pv ^ 1) * ‖Ψ pv‖ ^ 2 := fun pv =>
    mul_nonneg (by rw [pow_one]; linarith [h0 pv]) (sq_nonneg _)
  have hB : ∀ pv, 0 ≤ (1 + kSqN pv ^ 1) * ‖pSqN Ψ pv‖ ^ 2 := fun pv =>
    mul_nonneg (by rw [pow_one]; linarith [h0 pv]) (sq_nonneg _)
  unfold MemH12 MemHsN
  simp only [e]
  constructor
  · intro h
    exact ⟨h.of_nonneg_of_le hA fun pv => le_add_of_nonneg_right (hB pv),
      h.of_nonneg_of_le hB fun pv => le_add_of_nonneg_left (hA pv)⟩
  · rintro ⟨h1, h2⟩
    exact h1.add h2

/-- **`H¹₂` in position space**: for `Ψ ∈ L²(Λ^N)`, the coefficient condition `MemH12 Ψ`
(`∑ (1 + |P|⁴)(1 + |p⃗|²) |Ψ̂(p⃗)|² < ∞`) holds iff `ψ = wfToL2 Ψ` and `|𝒫|²ψ` are in
`W^{1,2}(Λ^N)`. -/
theorem memH12Pos_iff (Ψ : Wf N D) (hΨ : MemL2N Ψ) : MemH12Pos (wfToL2 Ψ hΨ) ↔ MemH12 Ψ := by
  rw [memH12_iff_memHsN_one_pSqN, MemH12Pos, ← memHsN_iff_memWs 1 Ψ hΨ]
  refine and_congr_right fun _ => ?_
  have hcoef : ∀ G, HasTotalMomSq (wfToL2 Ψ hΨ) G ↔
      ∀ n, mFourierCoeff G n = pSqN Ψ (Function.curry n) := fun G => by
    rw [hasTotalMomSq_iff]
    simp only [mFourierCoeff_wfToL2_apply, pSqN, kSq_totalMom_curry]
  constructor
  · rintro ⟨G, hG, hG1⟩
    rw [hcoef] at hG
    have hP : MemL2N (pSqN Ψ) := by
      have := summable_sq_mFourierCoeff G
      simp only [hG] at this
      exact (Equiv.summable_iff (Equiv.curry (Fin N) (Fin D) ℤ)).mp this
    have hGe : G = wfToL2 (pSqN Ψ) hP :=
      eq_of_mFourierCoeff_eq fun n => by rw [hG, mFourierCoeff_wfToL2_apply]
    rw [memHsN_iff_memWs 1 _ hP, ← hGe]
    exact hG1
  · intro h2
    have hP := memL2N_of_memHsN h2
    exact ⟨wfToL2 _ hP, (hcoef _).2 fun n => mFourierCoeff_wfToL2_apply _ _ n,
      (memHsN_iff_memWs 1 _ hP).1 h2⟩

end QM.ManyBody.Torus
