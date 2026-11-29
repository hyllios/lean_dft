/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TDDFT.NonlinearPotential
import DFT.Continuum.Torus.TDDFT.PositionPoint
import ForMathlib.Analysis.Fourier.TorusMul

/-!
# Lemma 3.2 of Lauritsen–Lewin–Oldenburg, uniqueness: `K_ρ` is injective on mean-zero functions

For a density `ρ` with `Re ρ ≥ c > 0` everywhere on the torus, the operator
`K_ρ f = -∇·(ρ∇f)` (`kAct`, `(K_ρ f)^(k) = ∑_q (k·q) ρ̂(k - q) f̂(q)`) is injective on mean-zero
functions in `H¹` (in particular on mean-zero `H²`, the uniqueness part of Lemma 3.2 of
arXiv:2611.22942). The proof is the energy identity
`∑_k conj f̂(k) (K_ρ f)^(k) = ∫_Λ ρ |∇f|²`, together with `∫ Re ρ |∇f|² ≥ c ∫ |∇f|²` and
Parseval `∫ |∇f|² = ∑_k |k|² |f̂(k)|²`.

`ρ` enters only through its continuous representative `contOfCoeff ρ` (absolutely summable
coefficients; for `ρ ∈ H²` and `D ≤ 3` by `summable_of_memHs_two`), whose point values are
`pointValue ρ` (`pointValue_eq_contOfCoeff`). Reality of `ρ` is not needed: only `Re ρ ≥ c`.

## Main definitions and results

* `kComp`, `kGradCoeff`: the components `kₐ` of `k = 2πm` and the coefficients `i kₐ f̂(k)` of
  `∂ₐ f`.
* `tsum_conj_mul_kAct`: the energy identity `∑_k conj f̂(k) (K_ρ f)^(k) = ∑ₐ ∫_Λ ρ |∂ₐ f|²`.
* `kAct_coercive`: `c ∑_k |k|² |f̂(k)|² ≤ Re ∑_k conj f̂(k) (K_ρ f)^(k)`.
* `kAct_injective`: `K_ρ` is injective on mean-zero `H¹`.
* `DensityData.invert_K_unique`: for the data of Theorem 2.6 (`D ≤ 3`), `K_{ρ(t)}` is injective on
  mean-zero `H²` for every `t ∈ [0,T]`.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

namespace DFT.Continuum.Torus.TDDFT

open MeasureTheory UnitAddTorus ForMathlib Set Complex
open scoped ComplexConjugate

variable {D : ℕ}

/-! ## Gradients in momentum space -/

/-- The component `kₐ = 2π mₐ` of the momentum `k = 2πm`. -/
noncomputable def kComp (m : Mom D) (a : Fin D) : ℝ := 2 * Real.pi * (m a : ℝ)

/-- The Fourier coefficients `(∂ₐ f)^(k) = i kₐ f̂(k)` of the partial derivative `∂ₐ f`. -/
noncomputable def kGradCoeff (a : Fin D) (f : Fn D) : Fn D := fun m => I * (kComp m a : ℂ) * f m

/-- `∑ₐ kₐ² = |k|²`. -/
theorem sum_kComp_sq (m : Mom D) : ∑ a, kComp m a ^ 2 = kSq m := by
  simp only [kComp, kSq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- `∑ₐ kₐ k'ₐ = k · k'`. -/
theorem sum_kComp_mul (m m' : Mom D) : ∑ a, kComp m a * kComp m' a = kDot m m' := by
  simp only [kComp, kDot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- `|(∂ₐ f)^(k)|² = kₐ² |f̂(k)|²`. -/
theorem norm_kGradCoeff_sq (a : Fin D) (f : Fn D) (m : Mom D) :
    ‖kGradCoeff a f m‖ ^ 2 = kComp m a ^ 2 * ‖f m‖ ^ 2 := by
  rw [kGradCoeff, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]

/-- For `f ∈ H¹`, each `∂ₐ f` is in `L²`. -/
theorem MemHs.memL2_kGradCoeff {f : Fn D} (hf : MemHs 1 f) (a : Fin D) :
    MemL2 (kGradCoeff a f) := by
  refine Summable.of_nonneg_of_le (fun m => sq_nonneg _) (fun m => ?_) hf
  have hle : kComp m a ^ 2 ≤ kSq m := by
    rw [← sum_kComp_sq]
    exact Finset.single_le_sum (fun b _ => sq_nonneg (kComp m b)) (Finset.mem_univ a)
  rw [norm_kGradCoeff_sq, pow_one]
  nlinarith [sq_nonneg ‖f m‖]

/-- `|k|² > 0` for `k ≠ 0`. -/
theorem kSq_pos_of_ne_zero {m : Mom D} (hm : m ≠ 0) : 0 < kSq m := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hm
  have h1 := sq_le_kSq m a
  have h2 : ((m a : ℤ) : ℝ) ≠ 0 := by exact_mod_cast ha
  have h3 : 0 < ((m a : ℤ) : ℝ) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h2).symm
  linarith

/-! ## The energy identity -/

/-- The series defining `(K_ρ f)^(k)` converges absolutely when `ρ` has absolutely summable
coefficients and `f ∈ H¹`. -/
theorem summable_kAct_of_summable {ρ f : Fn D} (hρ : Summable ρ) (hf : MemHs 1 f) (m : Mom D) :
    Summable fun q => (kDot m q : ℂ) * ρ (m - q) * f q := by
  have hf1 : Summable fun q => kSq q * ‖f q‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun q => mul_nonneg (kSq_nonneg q) (sq_nonneg _))
      (fun q => by rw [pow_one]; nlinarith [sq_nonneg ‖f q‖]) hf
  set S := ∑' q, kSq q * ‖f q‖ ^ 2 with hS
  have hρs : Summable fun q => ‖ρ (m - q)‖ := by
    have := (Equiv.subLeft m).summable_iff.mpr (summable_norm_iff.mpr hρ)
    simpa [Function.comp_def] using this
  refine Summable.of_norm_bounded (hρs.mul_left (√(kSq m) * (1 + S))) (fun q => ?_)
  have h1 := abs_kDot_le m q
  have h2 : √(kSq q) * ‖f q‖ ≤ 1 + S := by
    have hy : (√(kSq q) * ‖f q‖) ^ 2 = kSq q * ‖f q‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (kSq_nonneg q)]
    have hle : kSq q * ‖f q‖ ^ 2 ≤ S :=
      hf1.le_tsum q (fun _ _ => mul_nonneg (kSq_nonneg _) (sq_nonneg _))
    nlinarith [sq_nonneg (√(kSq q) * ‖f q‖ - 1),
      mul_nonneg (Real.sqrt_nonneg (kSq q)) (norm_nonneg (f q))]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |kDot m q| * ‖ρ (m - q)‖ * ‖f q‖
      ≤ (√(kSq m) * √(kSq q)) * ‖ρ (m - q)‖ * ‖f q‖ := by gcongr
    _ = √(kSq m) * (√(kSq q) * ‖f q‖) * ‖ρ (m - q)‖ := by ring
    _ ≤ √(kSq m) * (1 + S) * ‖ρ (m - q)‖ := by gcongr

/-- A square-summable coefficient sequence is bounded: `|ĝ(m)| ≤ 1 + ∑ₙ |ĝ(n)|²`. -/
theorem norm_le_one_add_tsum {g : Fn D} (hg : MemL2 g) (m : Mom D) :
    ‖g m‖ ≤ 1 + ∑' n, ‖g n‖ ^ 2 := by
  have h1 : ‖g m‖ ^ 2 ≤ ∑' n, ‖g n‖ ^ 2 :=
    (show Summable fun n => ‖g n‖ ^ 2 from hg).le_tsum m (fun n _ => sq_nonneg _)
  nlinarith [sq_nonneg (‖g m‖ - 1), norm_nonneg (g m)]

/-- `∑_q ρ̂(q) ĝ(n - q)` converges absolutely for summable `ρ̂` and square-summable `ĝ`. -/
theorem summable_mul_sub {ρ g : Fn D} (hρ : Summable ρ) (hg : MemL2 g) (n : Mom D) :
    Summable fun q => ρ q * g (n - q) := by
  refine Summable.of_norm_bounded
    ((summable_norm_iff.mpr hρ).mul_right (1 + ∑' n, ‖g n‖ ^ 2)) (fun q => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_one_add_tsum hg _) (norm_nonneg _)

/-- Parseval for `∫ conj g · (ρ g)`: for `ρ̂` summable and `ĝ` square summable,
`∑ₙ conj ĝ(n) ∑_q ρ̂(q) ĝ(n - q) = ∫_Λ ρ |g|²`. -/
theorem hasSum_conj_mul_conv {ρ : Fn D} (hρ : Summable ρ) {g : Fn D} (hg : MemL2 g) :
    HasSum (fun n => conj (g n) * ∑' q, ρ q * g (n - q))
      (∫ x, contOfCoeff ρ hρ x * ((‖fnToL2 g hg x‖ ^ 2 : ℝ) : ℂ) ∂torusMeasure (Fin D)) := by
  have hF : MemLp (fun t => contOfCoeff ρ hρ t * fnToL2 g hg t) 2 (torusMeasure (Fin D)) := by
    refine (Lp.memLp (fnToL2 g hg)).of_le_mul (c := ‖contOfCoeff ρ hρ‖)
      ((contOfCoeff ρ hρ).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((contOfCoeff ρ hρ).norm_coe_le_norm t) (norm_nonneg _)
  have h : HasSum (fun n => conj (mFourierCoeff (fnToL2 g hg) n) * mFourierCoeff (hF.toLp _) n)
      (∫ t, conj (fnToL2 g hg t) * hF.toLp _ t ∂torusMeasure (Fin D)) :=
    hasSum_prod_mFourierCoeff _ _
  have hcoeff : ∀ n, mFourierCoeff (hF.toLp _) n = ∑' q, ρ q * g (n - q) := fun n => by
    rw [mFourierCoeff_congr_ae hF.coeFn_toLp, mFourierCoeff_contOfCoeff_mul]
    simp only [mFourierCoeff_fnToL2]
  have hint : ∫ t, conj (fnToL2 g hg t) * hF.toLp _ t ∂torusMeasure (Fin D) =
      ∫ t, contOfCoeff ρ hρ t * ((‖fnToL2 g hg t‖ ^ 2 : ℝ) : ℂ) ∂torusMeasure (Fin D) := by
    refine integral_congr_ae (hF.coeFn_toLp.mono fun t ht => ?_)
    simp only [ht]
    rw [ofReal_pow, ← Complex.conj_mul']
    ring
  simp only [mFourierCoeff_fnToL2, hcoeff, hint] at h
  exact h

/-- **Energy identity**: for `ρ` with absolutely summable coefficients and `f ∈ H¹`,
`∑_k conj f̂(k) (K_ρ f)^(k) = ∑ₐ ∫_Λ ρ |∂ₐ f|² = ∫_Λ ρ |∇f|²`, with `ρ` its continuous
representative and `∂ₐ f` the `L²` function with coefficients `i kₐ f̂(k)`. -/
theorem tsum_conj_mul_kAct {ρ : Fn D} (hρ : Summable ρ) {f : Fn D} (hf : MemHs 1 f) :
    ∑' m, conj (f m) * kAct ρ f m =
      ∑ a, ∫ x, contOfCoeff ρ hρ x *
        ((‖fnToL2 (kGradCoeff a f) (hf.memL2_kGradCoeff a) x‖ ^ 2 : ℝ) : ℂ)
          ∂torusMeasure (Fin D) := by
  have hs := fun a => hasSum_conj_mul_conv hρ (hf.memL2_kGradCoeff a)
  rw [Finset.sum_congr rfl fun a _ => (hs a).tsum_eq.symm,
    ← Summable.tsum_finsetSum fun a _ => (hs a).summable]
  refine tsum_congr fun n => ?_
  have hpt : ∀ a q, conj (kGradCoeff a f n) * (ρ q * kGradCoeff a f (n - q)) =
      conj (f n) * ((kComp n a * kComp (n - q) a : ℝ) : ℂ) * ρ q * f (n - q) := by
    intro a q
    simp only [kGradCoeff, map_mul, conj_I, conj_ofReal]
    push_cast
    linear_combination
      (-(kComp n a : ℂ) * kComp (n - q) a * conj (f n) * ρ q * f (n - q)) * I_sq
  have hsa : ∀ a, Summable fun q =>
      conj (f n) * ((kComp n a * kComp (n - q) a : ℝ) : ℂ) * ρ q * f (n - q) := fun a =>
    ((summable_mul_sub hρ (hf.memL2_kGradCoeff a) n).mul_left
      (conj (kGradCoeff a f n))).congr (hpt a)
  calc conj (f n) * kAct ρ f n
      = ∑' q, conj (f n) * (kDot n q : ℂ) * ρ (n - q) * f q := by
        rw [kAct, ← tsum_mul_left]
        simp only [mul_assoc]
    _ = ∑' q, conj (f n) * (kDot n (n - q) : ℂ) * ρ q * f (n - q) := by
        rw [← (Equiv.subLeft n).tsum_eq]
        simp only [Equiv.subLeft_apply, sub_sub_cancel]
    _ = ∑' q, ∑ a, conj (f n) * ((kComp n a * kComp (n - q) a : ℝ) : ℂ) * ρ q * f (n - q) := by
        refine tsum_congr fun q => ?_
        rw [← sum_kComp_mul]
        push_cast
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ a, ∑' q, conj (f n) * ((kComp n a * kComp (n - q) a : ℝ) : ℂ) * ρ q * f (n - q) :=
        Summable.tsum_finsetSum fun a _ => hsa a
    _ = ∑ a, conj (kGradCoeff a f n) * ∑' q, ρ q * kGradCoeff a f (n - q) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← tsum_mul_left]
        exact tsum_congr fun q => (hpt a q).symm

/-- If `Re ρ ≥ c` everywhere, then `c ∫_Λ |g|² ≤ Re ∫_Λ ρ |g|²` for `g ∈ L²`. -/
theorem le_re_integral_mul_norm_sq {ρ : Fn D} (hρ : Summable ρ) {c : ℝ}
    (hpos : ∀ x, c ≤ (pointValue ρ x).re) {g : Fn D} (hg : MemL2 g) :
    c * ∑' n, ‖g n‖ ^ 2 ≤
      (∫ x, contOfCoeff ρ hρ x * ((‖fnToL2 g hg x‖ ^ 2 : ℝ) : ℂ) ∂torusMeasure (Fin D)).re := by
  have hre : ∀ t, c ≤ (contOfCoeff ρ hρ t).re := by
    intro t
    obtain ⟨x, rfl⟩ := exists_coe_eq t
    rw [← pointValue_eq_contOfCoeff ρ hρ]
    exact hpos x
  have hsq : Integrable (fun t => ‖fnToL2 g hg t‖ ^ 2) (torusMeasure (Fin D)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hint : Integrable (fun t => contOfCoeff ρ hρ t * ((‖fnToL2 g hg t‖ ^ 2 : ℝ) : ℂ))
      (torusMeasure (Fin D)) :=
    integrable_cont_mul _ hsq.ofReal
  rw [show ∑' n, ‖g n‖ ^ 2 = _ from normL2Sq_eq_integral g hg, ← integral_const_mul]
  have hre_int := integral_re hint
  simp only [RCLike.re_to_complex] at hre_int
  rw [← hre_int]
  refine integral_mono (hsq.const_mul c) ?_ fun t => ?_
  · simpa only [RCLike.re_to_complex] using hint.re
  · simp only [re_mul_ofReal]
    exact mul_le_mul_of_nonneg_right (hre t) (sq_nonneg _)

/-- **Coercivity**: if `Re ρ ≥ c` everywhere, then
`c ∑_k |k|² |f̂(k)|² ≤ Re ∑_k conj f̂(k) (K_ρ f)^(k)` for `f ∈ H¹`. -/
theorem kAct_coercive {ρ : Fn D} (hρ : Summable ρ) {c : ℝ}
    (hpos : ∀ x, c ≤ (pointValue ρ x).re) {f : Fn D} (hf : MemHs 1 f) :
    c * ∑' m, kSq m * ‖f m‖ ^ 2 ≤ (∑' m, conj (f m) * kAct ρ f m).re := by
  rw [tsum_conj_mul_kAct hρ hf, Complex.re_sum]
  have hsum : ∑' m, kSq m * ‖f m‖ ^ 2 = ∑ a, ∑' m, ‖kGradCoeff a f m‖ ^ 2 := by
    rw [← Summable.tsum_finsetSum fun a _ => hf.memL2_kGradCoeff a]
    refine tsum_congr fun m => ?_
    simp only [norm_kGradCoeff_sq, ← Finset.sum_mul, sum_kComp_sq]
  rw [hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => le_re_integral_mul_norm_sq hρ hpos (hf.memL2_kGradCoeff a)

/-- **Lemma 3.2, uniqueness** (general form): if `ρ` has absolutely summable coefficients and
`Re ρ ≥ c > 0` everywhere, then `K_ρ` is injective on mean-zero functions in `H¹`. -/
theorem kAct_injective {ρ : Fn D} (hρ : Summable ρ) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ x, c ≤ (pointValue ρ x).re) {V V' : Fn D} (hV : MemHs 1 V) (hV' : MemHs 1 V')
    (h0 : V 0 = 0) (h0' : V' 0 = 0) (hK : kAct ρ V = kAct ρ V') : V = V' := by
  have hW : MemHs 1 (V - V') := hV.sub hV'
  have hKW : kAct ρ (V - V') = 0 := by
    funext m
    have hm := congrFun hK m
    simp only [kAct] at hm
    simp only [kAct, Pi.sub_apply, Pi.zero_apply, mul_sub]
    rw [(summable_kAct_of_summable hρ hV m).tsum_sub (summable_kAct_of_summable hρ hV' m), hm,
      sub_self]
  have hcoer := kAct_coercive hρ hpos hW
  simp only [hKW, Pi.zero_apply, mul_zero, tsum_zero, zero_re] at hcoer
  have hnn : ∀ m, 0 ≤ kSq m * ‖(V - V') m‖ ^ 2 :=
    fun m => mul_nonneg (kSq_nonneg m) (sq_nonneg _)
  have hs : Summable fun m => kSq m * ‖(V - V') m‖ ^ 2 :=
    Summable.of_nonneg_of_le hnn
      (fun m => by rw [pow_one]; nlinarith [sq_nonneg ‖(V - V') m‖]) hW
  have hS0 : ∑' m, kSq m * ‖(V - V') m‖ ^ 2 = 0 := by
    have : 0 ≤ ∑' m, kSq m * ‖(V - V') m‖ ^ 2 := tsum_nonneg hnn
    nlinarith
  have hz := (hasSum_zero_iff_of_nonneg hnn).mp (hS0 ▸ hs.hasSum)
  funext m
  by_cases hm : m = 0
  · rw [hm, h0, h0']
  · have hk := kSq_pos_of_ne_zero hm
    have hm0 := congrFun hz m
    simp only [Pi.zero_apply, mul_eq_zero, hk.ne', false_or, pow_eq_zero_iff, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, norm_eq_zero, Pi.sub_apply] at hm0
    exact sub_eq_zero.mp hm0

variable {N : ℕ} [NeZero N]

/-- **Lemma 3.2, uniqueness**, for the data of Theorem 2.6: for `D ≤ 3` and every `t ∈ [0,T]`,
`K_{ρ(t)}` is injective on mean-zero `H²`. -/
theorem DensityData.invert_K_unique (hD : D ≤ 3) {fermionic : Bool} {Ψ₀ : Wf N D}
    {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ} (h : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∀ t ∈ Icc 0 T, ∀ V V' : Fn D, MemHs 2 V → MemHs 2 V' → V 0 = 0 → V' 0 = 0 →
      kAct (ρ t) V = kAct (ρ t) V' → V = V' := by
  intro t ht V V' hV hV' h0 h0' hK
  have hs := summable_of_memHs_two hD (memHs_two_of_memHs_four (h.mem_D.1.1 t ht))
  exact kAct_injective hs h.c_pos (h.positivity t ht) (memHs_mono (by norm_num) hV)
    (memHs_mono (by norm_num) hV') h0 h0' hK

end DFT.Continuum.Torus.TDDFT
