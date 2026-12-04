/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.BesselBootstrap

/-!
# The weighted bootstrap (K6.0, abstract form)

Stage K6.0 of the Kato regularity proposal (`git show
8f005a9:docs/proposals/kato-regularity-2026-11.md`). In the setting of
`ForMathlib.bootstrap_convolution`, if the kernels stay in `L^q` after multiplication by
`e^{c|z|}`, the bootstrap runs with the weight `e^{-c|y - x₀|}` and gives a bound on `f ⋆ G` and
`f ⋆ K` near `x₀` by weighted `L²` norms of `u` and `v`, with a constant independent of `x₀`.

The key inequality is `e^{-c|x-x₀|} ≤ e^{-c|y-x₀|} e^{c|x-y|}`.

## Main results

* `ForMathlib.weighted_bootstrap`.
-/

namespace ForMathlib

open MeasureTheory ENNReal Filter Topology Module
open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section Pointwise

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The weight inequality `e^{-c|x-x₀|} ≤ e^{-c|y-x₀|} e^{c|x-y|}`. -/
lemma exp_neg_le_exp_neg_mul_exp {c : ℝ} (hc : 0 ≤ c) (x₀ x y : E) :
    Real.exp (-(c * ‖x - x₀‖)) ≤ Real.exp (-(c * ‖y - x₀‖)) * Real.exp (c * ‖x - y‖) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h : ‖y - x₀‖ ≤ ‖x - x₀‖ + ‖x - y‖ := by
    calc ‖y - x₀‖ = ‖(x - x₀) - (x - y)‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖x - y‖ := norm_sub_le _ _
  nlinarith

/-- **Weighted pointwise bound** for a convolution:
`e^{-c|x-x₀|} ‖(f ⋆ G)(x)‖ ≤ ∫⁻ ‖e^{-c|y-x₀|} f(y)‖ ‖e^{c|x-y|} G(x-y)‖ dy`. -/
lemma weighted_convolution_le {c : ℝ} (hc : 0 ≤ c) (x₀ x : E) (f : E → ℝ) (G : E → E'') :
    ENNReal.ofReal (Real.exp (-(c * ‖x - x₀‖))) *
        ‖(f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E'' →L[ℝ] E'')] G) x‖ₑ ≤
      ∫⁻ y, ‖Real.exp (-(c * ‖y - x₀‖)) * f y‖ₑ *
        ‖Real.exp (c * ‖x - y‖) • G (x - y)‖ₑ := by
  have h1 := enorm_convolution_le_lintegral
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E'' →L[ℝ] E'') (μ := volume) f G x
  have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E'' →L[ℝ] E'')‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le
  calc _ ≤ ENNReal.ofReal (Real.exp (-(c * ‖x - x₀‖))) *
          (1 * ∫⁻ y, ‖f y‖ₑ * ‖G (x - y)‖ₑ) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = ∫⁻ y, ENNReal.ofReal (Real.exp (-(c * ‖x - x₀‖))) * (‖f y‖ₑ * ‖G (x - y)‖ₑ) := by
        rw [one_mul, lintegral_const_mul' _ _ ofReal_ne_top]
    _ ≤ _ := by
        refine lintegral_mono fun y => ?_
        rw [eNorm_mul, eNorm_smul, Real.eNorm_of_nonneg (Real.exp_pos _).le,
          Real.eNorm_of_nonneg (Real.exp_pos _).le]
        calc ENNReal.ofReal (Real.exp (-(c * ‖x - x₀‖))) * (‖f y‖ₑ * ‖G (x - y)‖ₑ)
            ≤ ENNReal.ofReal (Real.exp (-(c * ‖y - x₀‖)) * Real.exp (c * ‖x - y‖)) *
                (‖f y‖ₑ * ‖G (x - y)‖ₑ) := by
              gcongr; exact exp_neg_le_exp_neg_mul_exp hc x₀ x y
          _ = _ := by
              rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; ring

/-- **Endpoint**: at Hölder-conjugate exponents the weighted integral is bounded. -/
lemma lintegral_mul_le_of_holderConjugate {p q : ℝ} (hpq : p.HolderConjugate q) {a : E → ℝ}
    {b : E → E''} (ha : AEStronglyMeasurable a) (hb : AEStronglyMeasurable b) (x : E) :
    ∫⁻ y, ‖a y‖ₑ * ‖b (x - y)‖ₑ ≤
      eLpNorm a (ENNReal.ofReal p) * eLpNorm b (ENNReal.ofReal q) := by
  have := hpq.ennrealOfReal
  have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E'' →L[ℝ] E'')‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le
  have h := eLpNorm_convolution_integrand_le (p := ENNReal.ofReal p) (q := ENNReal.ofReal q)
    (r := 1) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E'' →L[ℝ] E'') ha hb x
  have h2 : ∫⁻ y, ‖a y‖ₑ * ‖b (x - y)‖ₑ = ∫⁻ y,
      ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E'' →L[ℝ] E'') (a y) (b (x - y))‖ₑ := by
    simp only [ContinuousLinearMap.lsmul_apply, eNorm_smul]
  rw [h2]
  refine lintegral_eNorm_le_eLpNorm_one.trans (h.trans ?_)
  calc _ ≤ 1 * eLpNorm a (ENNReal.ofReal p) * eLpNorm b (ENNReal.ofReal q) := by gcongr
    _ = _ := by rw [one_mul]

end Pointwise

/-- **The weighted bootstrap** (K6.0, abstract form). -/
theorem weighted_bootstrap (hn : 2 ≤ finrank ℝ E) {c : ℝ} (hc : 0 ≤ c) {G : E → ℝ} {K : E → E}
    (hG : ∀ q : ℝ, 1 ≤ q → q < finrank ℝ E / (finrank ℝ E - 1) →
      MemLp (fun z => Real.exp (c * ‖z‖) * G z) (ENNReal.ofReal q))
    (hK : ∀ q : ℝ, 1 ≤ q → q < finrank ℝ E / (finrank ℝ E - 1) →
      MemLp (fun z => Real.exp (c * ‖z‖) • K z) (ENNReal.ofReal q))
    {u : E → ℝ} {v : E → E} {f : E → ℝ} {A : ℝ} (hu : MemLp u 2) (hv : MemLp v 2)
    (hf : AEStronglyMeasurable f) (hfb : ∀ᵐ x, ‖f x‖ ≤ A * (‖u x‖ + ‖v x‖))
    (huG : u =ᵐ[volume] f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] G)
    (hvK : v =ᵐ[volume] f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)] K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x₀ x : E,
      ENNReal.ofReal (Real.exp (-(c * ‖x - x₀‖))) *
          (‖(f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] G) x‖ₑ +
            ‖(f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)] K) x‖ₑ) ≤
        C * (eLpNorm (fun y => Real.exp (-(c * ‖y - x₀‖)) * u y) 2 +
          eLpNorm (fun y => Real.exp (-(c * ‖y - x₀‖)) • v y) 2) := by
  set n := finrank ℝ E
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set q₀ := kernelExp n
  set Gw : E → ℝ := fun z => Real.exp (c * ‖z‖) * G z
  set Kw : E → E := fun z => Real.exp (c * ‖z‖) • K z
  have hG₀ : MemLp Gw (ENNReal.ofReal q₀) := hG q₀ (one_le_kernelExp hn) (kernelExp_lt hn)
  have hK₀ : MemLp Kw (ENNReal.ofReal q₀) := hK q₀ (one_le_kernelExp hn) (kernelExp_lt hn)
  set MG := eLpNorm Gw (ENNReal.ofReal q₀)
  set MK := eLpNorm Kw (ENNReal.ofReal q₀)
  set M := (MG + MK) * ‖A‖ₑ
  have hMG : MG ≠ ⊤ := hG₀.eLpNorm_ne_top
  have hMK : MK ≠ ⊤ := hK₀.eLpNorm_ne_top
  have hM : M ≠ ⊤ := mul_ne_top (add_ne_top.mpr ⟨hMG, hMK⟩) eNorm_ne_top
  refine ⟨(MG + MK) * ‖A‖ₑ * M ^ (n - 1),
    mul_ne_top (mul_ne_top (add_ne_top.mpr ⟨hMG, hMK⟩) eNorm_ne_top) (pow_ne_top hM),
    fun x₀ x => ?_⟩
  set w : E → ℝ := fun y => Real.exp (-(c * ‖y - x₀‖))
  have hw : Continuous w := by fun_prop
  have hw0 : ∀ y, 0 ≤ w y := fun y => (Real.exp_pos _).le
  set Uw : E → ℝ := fun y => w y * u y
  set Vw : E → E := fun y => w y • v y
  set Fw : E → ℝ := fun y => w y * f y
  have hUm : AEStronglyMeasurable Uw := hw.aestronglyMeasurable.mul hu.aestronglyMeasurable
  have hVm : AEStronglyMeasurable Vw := hw.aestronglyMeasurable.smul hv.aestronglyMeasurable
  have hFm : AEStronglyMeasurable Fw := hw.aestronglyMeasurable.mul hf
  -- the source is controlled by the data
  have hFp : ∀ p : ℝ≥0∞, 1 ≤ p →
      eLpNorm Fw p ≤ ‖A‖ₑ * (eLpNorm Uw p + eLpNorm Vw p) := by
    intro p hp
    have hle : eLpNorm Fw p ≤ eLpNorm (fun y => |A| * (‖Uw y‖ + ‖Vw y‖)) p := by
      refine eLpNorm_mono_ae_real hFm (hfb.mono fun y hy => ?_)
      have e1 : ‖Fw y‖ = w y * ‖f y‖ := by
        simp only [Fw, norm_mul, Real.norm_of_nonneg (hw0 y)]
      have e2 : ‖Uw y‖ = w y * ‖u y‖ := by
        simp only [Uw, norm_mul, Real.norm_of_nonneg (hw0 y)]
      have e3 : ‖Vw y‖ = w y * ‖v y‖ := by
        simp only [Vw, norm_smul, Real.norm_of_nonneg (hw0 y)]
      rw [e1, e2, e3]
      have h0 : 0 ≤ ‖u y‖ + ‖v y‖ := by positivity
      calc w y * ‖f y‖ ≤ w y * (A * (‖u y‖ + ‖v y‖)) := mul_le_mul_of_nonneg_left hy (hw0 y)
        _ ≤ w y * (|A| * (‖u y‖ + ‖v y‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self A) h0) (hw0 y)
        _ = _ := by ring
    refine hle.trans ?_
    change eLpNorm (|A| • ((fun y => ‖Uw y‖) + fun y => ‖Vw y‖)) p volume ≤ _
    rw [eLpNorm_const_smul]
    have hA : ‖|A|‖ₑ = ‖A‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    rw [hA]
    refine mul_le_mul' le_rfl ?_
    refine (eLpNorm_add_le hp).trans ?_
    rw [eLpNorm_norm, eLpNorm_norm]
    all_goals first | exact hUm | exact hVm
  -- one Young step
  have hstep : ∀ {p r : ℝ}, 1 ≤ p → 0 < r → 1 / p + 1 / q₀ = 1 + 1 / r →
      eLpNorm Uw (ENNReal.ofReal r) + eLpNorm Vw (ENNReal.ofReal r) ≤
        (MG + MK) * eLpNorm Fw (ENNReal.ofReal p) := by
    intro p r hp hr hpqr
    have hU : eLpNorm Uw (ENNReal.ofReal r) ≤ 1 * eLpNorm Fw (ENNReal.ofReal p) * MG := by
      refine eLpNorm_le_young_of_le hUm hFm hG₀.aestronglyMeasurable ?_ hp
        (one_le_kernelExp hn) hr hpqr
      filter_upwards [huG] with y hy
      have := weighted_convolution_le hc x₀ y f G
      rw [one_mul]
      simp only [Uw, eNorm_mul, Real.eNorm_of_nonneg (hw0 y), hy]
      exact this
    have hV : eLpNorm Vw (ENNReal.ofReal r) ≤ 1 * eLpNorm Fw (ENNReal.ofReal p) * MK := by
      refine eLpNorm_le_young_of_le hVm hFm hK₀.aestronglyMeasurable ?_ hp
        (one_le_kernelExp hn) hr hpqr
      filter_upwards [hvK] with y hy
      have := weighted_convolution_le hc x₀ y f K
      rw [one_mul]
      simp only [Vw, eNorm_smul, Real.eNorm_of_nonneg (hw0 y), hy]
      exact this
    refine (add_le_add hU hV).trans (le_of_eq ?_)
    simp only [one_mul, add_mul]
    ac_rfl
  -- the ladder
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ≥0∞, ∀ k, a k = eLpNorm Uw (ENNReal.ofReal (ladderExp n k)) +
      eLpNorm Vw (ENNReal.ofReal (ladderExp n k)) := ⟨_, fun _ => rfl⟩
  have hp1 : ∀ k : ℕ, k < n → 1 ≤ ladderExp n k := by
    intro k hk
    unfold ladderExp
    have hkn : (k : ℝ) < n := by exact_mod_cast hk
    rw [le_div_iff₀ (by linarith)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hladder : ∀ k : ℕ, k ≤ n - 1 → a k ≤ M ^ k * a 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' := ih (by omega)
      have hnk : (0 : ℝ) < n - (k + 1) := by
        have : k + 1 < n := by omega
        have : ((k + 1 : ℕ) : ℝ) < n := by exact_mod_cast this
        push_cast at this; linarith
      have hr : 0 < ladderExp n (k + 1) := by
        unfold ladderExp; push_cast; positivity
      have hexp : 1 / ladderExp n k + 1 / q₀ = 1 + 1 / ladderExp n (k + 1) := by
        simp only [ladderExp, q₀, kernelExp]; push_cast
        field_simp
        ring
      calc a (k + 1) ≤ (MG + MK) * eLpNorm Fw (ENNReal.ofReal (ladderExp n k)) := by
            rw [ha]
            exact hstep (p := ladderExp n k) (r := ladderExp n (k + 1)) (hp1 k (by omega)) hr
              hexp
        _ ≤ (MG + MK) * (‖A‖ₑ * a k) := by
            rw [ha k]
            exact mul_le_mul' le_rfl (hFp _ (ENNReal.one_le_ofReal.mpr (hp1 k (by omega))))
        _ = M * a k := by rw [← mul_assoc]
        _ ≤ M * (M ^ k * a 0) := mul_le_mul' le_rfl hk'
        _ = M ^ (k + 1) * a 0 := by rw [pow_succ']; exact (mul_assoc M (M ^ k) (a 0)).symm
  have ha0 : a 0 = eLpNorm (fun y => Real.exp (-(c * ‖y - x₀‖)) * u y) 2 +
      eLpNorm (fun y => Real.exp (-(c * ‖y - x₀‖)) • v y) 2 := by
    have : ENNReal.ofReal (ladderExp n 0) = 2 := by
      unfold ladderExp; simp only [Nat.cast_zero, sub_zero]
      rw [mul_div_assoc, div_self (by linarith), mul_one]; simp
    rw [ha, this]
  -- the endpoint
  have hconj := holderConjugate_ladder_last hn
  set pL := ladderExp n (n - 1)
  have hGx := lintegral_mul_le_of_holderConjugate hconj hFm hG₀.aestronglyMeasurable x
  have hKx := lintegral_mul_le_of_holderConjugate hconj hFm hK₀.aestronglyMeasurable x
  have h1 := weighted_convolution_le hc x₀ x f G
  have h2 := weighted_convolution_le hc x₀ x f K
  have hfin : ENNReal.ofReal (w x) * ‖(f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] G) x‖ₑ +
      ENNReal.ofReal (w x) *
        ‖(f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)] K) x‖ₑ ≤
      (MG + MK) * ‖A‖ₑ * M ^ (n - 1) * a 0 := by
    have hF : eLpNorm Fw (ENNReal.ofReal pL) ≤
        ‖A‖ₑ * (eLpNorm Uw (ENNReal.ofReal pL) + eLpNorm Vw (ENNReal.ofReal pL)) :=
      hFp _ (ENNReal.one_le_ofReal.mpr (hp1 (n - 1) (by omega)))
    have hL : eLpNorm Uw (ENNReal.ofReal pL) + eLpNorm Vw (ENNReal.ofReal pL) ≤
        M ^ (n - 1) * a 0 := by
      rw [← ha (n - 1)]; exact hladder (n - 1) le_rfl
    have hA1 : ENNReal.ofReal (w x) * ‖(f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] G) x‖ₑ ≤
        eLpNorm Fw (ENNReal.ofReal pL) * MG := h1.trans hGx
    have hA2 : ENNReal.ofReal (w x) *
        ‖(f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)] K) x‖ₑ ≤
        eLpNorm Fw (ENNReal.ofReal pL) * MK := h2.trans hKx
    refine (add_le_add hA1 hA2).trans ?_
    rw [← mul_add]
    have hB : eLpNorm Fw (ENNReal.ofReal pL) ≤ ‖A‖ₑ * (M ^ (n - 1) * a 0) :=
      hF.trans (mul_le_mul' le_rfl hL)
    refine (mul_le_mul' hB (le_refl (MG + MK))).trans (le_of_eq ?_)
    rw [mul_comm _ (MG + MK)]
    simp only [mul_assoc]
  rw [mul_add, ← ha0]
  exact hfin

end ForMathlib
