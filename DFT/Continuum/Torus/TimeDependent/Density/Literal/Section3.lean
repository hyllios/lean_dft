/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Main
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.H12

/-!
# Section 3 of arXiv:2611.22942 in the paper's literal form

The lemmas of Sec. 3 of Lauritsen–Lewin–Oldenburg (numbering of the PDF, Lemmas 3.2–3.13), stated
as close to the TeX source as the coefficient encoding allows. Each statement is derived from the
existing (often stronger, or differently shaped) results of this folder; the audit
`tddft_vrep/reviews/lemma_audit/` compares them.

All statements are in momentum space (Fourier coefficients, D14): the objects `K_ρ`, `Q_Ψ`, `V_Ψ`,
`U_Ψ`, `ρ_{Ψ₁,Ψ₂}`, `⟨𝒫⟩^s` and the product `fΨ` with `f ∈ L²` have no position-space bridge yet.
Norms are written as `√` of the squared coefficient norms, with the paper's convention
`‖f‖²_{H^s} = ∑ (1 + |k|^{2s}) |f̂(k)|²` (TeX l.322–327); `‖·‖_{H¹₂}` is the equivalent norm of
`normH12Sq` (D10). Constants `C` are existential and are chosen after the data are fixed: in the
lemmas that assume the data of Theorem 2.6 they may depend on `ρ` (through `‖ρ‖_𝒟` and `c`),
`V_ee`, `N`, `D` (audit question 3).

All statements here are *pending approval* (repository rule `docs/AGENTS.md` §4).

## Not stated literally here, and why

* Lemma 3.2 (labels (a)/(b)/(c) ours), read as decided in D33(a) (reading B: `K_ρ` maps
  `H^{s,⊥}` to `H^{s-2,⊥}`, so `K_{ρ}^{-1}(1-Δ)` acts on `H^{s,⊥}`; the paper's proof of the case
  `s = 2` is companion arXiv:2609.08984v2, Lemma 6.7 at `σ = 0`, TeX l.1904–1928 there, proof
  l.1932–2038, which gives
  `K_ρ^{-1} : L^{2,⊥} → H^{2,⊥}`). `paper_lemma_3_2_a` is the case `s = 2` (invertibility and the
  operator bound); `paper_lemma_3_2_b` is the `s = 0` operator bound on the dense subspace
  `H^{2,⊥}`. Not stated: the invertibility for `s = 0` (`L^{2,⊥} → H^{-2,⊥}`) and the extension of
  the `s = 0` bound to all of `L^{2,⊥}` (both need an `H⁻²` coefficient space). The difference
  bounds in `‖ρ(t) - ρ(t')‖_{H³}` are proved in `Differences.lean` (`paper_lemma_3_2_c`, `s = 2`;
  `paper_lemma_3_2_c_zero`, `s = 0` on `H^{2,⊥}`).
* Lemma 3.5 (3.3) with `‖Ψ₁ - Ψ₂‖_{H¹_s} ‖Ψ₁ + Ψ₂‖_{H¹₂}`: proved in `Differences.lean`
  (`paper_lemma_3_5_eq_3_3`); the earlier, weaker forms are
  `DensityData.ne_vpsi_lip`, `qPsi_lipschitz`.
* Lemmas 3.6, 3.7 and 3.9 in the paper's `Π_L = 1(H₀ ≤ L)` form (estimates items 1, 2, 4): the
  formalization regularizes with a momentum cutoff `P_S` instead (D23), and D34 records these
  three lemmas as matched up to the regularizer; `DensityData.nls_exists` is the Lemma 3.9
  counterpart, and Lemma 3.6 for the `P_S` equation is proved in `Differences.lean`
  (`paper_lemma_3_6`).
* Lemma 3.8 (it has no `Π_L`): the proved variant `nx_rgD_split` has a different error term
  `‖V‖_{H²}(‖Ψ‖_{H²} Ē^{1/2} + Ē)` (neither it nor the paper's bounds the other); the paper's
  error term is proved in `CutoffEnergyError.lean` (`paper_lemma_3_8`, still for `Ψ ∈ H²`).

## Main statements

* `paper_lemma_3_2_a`: `K_{ρ(t)}` is a bijection from mean-zero `H²` onto mean-zero `L²`, and
  `‖K_{ρ(t)}^{-1}(1-Δ)‖_{op,2} ≤ C` uniformly in `t`.
* `paper_lemma_3_2_b`: `‖K_{ρ(t)}^{-1}(1-Δ)F‖₂ ≤ C ‖F‖₂` on the dense subspace `H^{2,⊥}`.
* `paper_lemma_3_3_real`, `paper_lemma_3_4_real`: the density and product bounds for real exponents.
* `paper_lemma_3_3`, `paper_lemma_3_3_special`: the asymmetric bilinear density bound (`s ∈ ℕ`).
* `paper_lemma_3_4`, `paper_lemma_3_4_special_L2`, `paper_lemma_3_4_special_Hs`: one-body products.
* `paper_VPsi_wellDefined`: (2.4) defines `V_Ψ(t)` uniquely (TeX l.477).
* `paper_lemma_3_5_eq_3_2`, `paper_lemma_3_5_eq_3_4`: the bound (3.2) and the time modulus (3.4).
* `paper_lemma_3_10`, `paper_lemma_3_11`: equality of densities and uniqueness for solutions of
  (2.8).
* `paper_lemma_3_12`: regularity of density-reproducing states (`V(t)` real, as in Lemma 3.8;
  D33(b)).
* `paper_lemma_3_13`: upgraded continuity of the solution of (2.8).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## Auxiliary facts for the proofs

The `paper_aux_*` lemmas are proof-internal helpers, not statements of the paper. -/

theorem paper_aux_sqrt_le {x C a b : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (h : x ≤ C * a * b) :
    √x ≤ √C * √a * √b := by
  calc √x ≤ √(C * a * b) := Real.sqrt_le_sqrt h
    _ = √C * √a * √b := by rw [Real.sqrt_mul (mul_nonneg hC ha), Real.sqrt_mul hC]

theorem paper_aux_uniform_l1 (hD : D ≤ 3) {ρ ρ' ρ'' : ℝ → Fn D} {T : ℝ}
    (hρ : InD ρ ρ' ρ'' T) :
    ∃ A : ℝ, ∀ t ∈ Icc 0 T, Summable (fun m => (1 + kSq m) * ‖ρ t m‖) ∧
      ∑' m, (1 + kSq m) * ‖ρ t m‖ ≤ A := by
  obtain ⟨C₄, hC₄, hl1⟩ := ke_l1_le_H4 (D := D) hD
  obtain ⟨B, hB⟩ := hρ.1.bdd
  refine ⟨√(C₄ * B), fun t ht => ⟨(hl1 _ (hB t ht).1).1, ?_⟩⟩
  have h0 : 0 ≤ ∑' m, (1 + kSq m) * ‖ρ t m‖ :=
    tsum_nonneg fun m => mul_nonneg (bracket_pos m).le (norm_nonneg _)
  rw [← Real.sqrt_sq h0]
  exact Real.sqrt_le_sqrt (((hl1 _ (hB t ht).1).2).trans
    (mul_le_mul_of_nonneg_left (hB t ht).2 hC₄))

theorem paper_aux_oneSubLap {F : Fn D} (hF : MemHs 2 F) :
    MemL2 (fun m => ((1 + kSq m : ℝ) : ℂ) * F m) ∧
      normL2Sq (fun m => ((1 + kSq m : ℝ) : ℂ) * F m) ≤ 2 * normHsSq 2 F := by
  have hle : ∀ m, ‖((1 + kSq m : ℝ) : ℂ) * F m‖ ^ 2 ≤ 2 * ((1 + kSq m ^ 2) * ‖F m‖ ^ 2) := by
    intro m
    have hk := kSq_nonneg m
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bracket_pos m).le, mul_pow]
    have h2 : (1 + kSq m) ^ 2 ≤ 2 * (1 + kSq m ^ 2) := by nlinarith [sq_nonneg (kSq m - 1)]
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖F m‖)]
  have hs : Summable fun m => ‖((1 + kSq m : ℝ) : ℂ) * F m‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle (hF.mul_left 2)
  refine ⟨hs, ?_⟩
  unfold normL2Sq normHsSq
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum hle hs (hF.mul_left 2)

theorem paper_aux_memHs_zero {f : Fn D} (hf : MemL2 f) : MemHs 0 f :=
  (qb_memHs_zero hf).1

theorem paper_aux_kAct_zero (ρ V : Fn D) : kAct ρ V 0 = 0 := by simp [kAct, kDot]

theorem paper_aux_bilap_zero (f : Fn D) : bilap f 0 = 0 := by simp [bilap, kSq]

/-! ## Lemma 3.2: invertibility of `K_ρ` -/

-- `hreal` is the paper's hypothesis (`ρ ≥ c` presupposes `ρ` real); the proof does not use it.
set_option linter.unusedVariables false in
/-- **Lemma 3.2 (a) (paper l.598–613; labels (a)/(b)/(c) ours), literal form.** Let `ρ ∈ 𝒟` with
`ρ ≥ c > 0`. Then `K_{ρ(t)}` is invertible on mean-zero functions, and uniformly in `t ∈ [0,T]`,
`‖K_{ρ(t)}^{-1}(1-Δ)‖_{op,2} ≤ C` (operator norm on `H^{2,⊥}`).

Conjuncts 1–2: `K_{ρ(t)}` maps mean-zero `H²` bijectively onto mean-zero `L²`. This is the case
`s = 2` of "invertible on `H^{s,⊥}`, `s ∈ {0,2}`" in the reading decided in D33(a) (reading B:
`K_ρ : H^{s,⊥} → H^{s-2,⊥}`, so that `K_{ρ}^{-1}(1-Δ)` acts on `H^{s,⊥}`); the paper proves this
case by companion arXiv:2609.08984v2, Lemma 6.7 at `σ = 0` (TeX l.1904–1928 there, proof
l.1932–2038:
`K_ρ^{-1} : L^{2,⊥} → H^{2,⊥}`). The case `s = 0` (`L^{2,⊥} → H^{-2,⊥}`) is not stated (no `H⁻²`
coefficient space yet); its operator bound on the dense `H^{2,⊥}` is `paper_lemma_3_2_b`, and the
difference bounds are `paper_lemma_3_2_c`, `paper_lemma_3_2_c_zero` (`Differences.lean`).
Conjunct 3 is the `s = 2` operator bound:
`K_{ρ(t)}^{-1}(1-Δ)` maps `H^{2,⊥}` to itself, and `‖V‖_{H²} ≤ C ‖F‖_{H²}` whenever
`F, V ∈ H^{2,⊥}` and `K_{ρ(t)} V = (1-Δ) F`. `K_ρ` is `kAct`, `(1-Δ)` is the multiplier
`1 + |k|²`, mean zero is `f̂(0) = 0`. `ρ ≥ c` is the paper's hypothesis: `ρ(t)` real-valued
(`IsReal`) and `c ≤ Re ρ(t, x)` (pointwise values of the Fourier series); the proof does not use
the reality.
`D ≤ 3` is the paper's global assumption (TeX l.295). `C` depends on `ρ` (and `c`, `D`).
(statement pending approval) -/
theorem paper_lemma_3_2_a (hD : D ≤ 3) {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}
    (hρ : InD ρ ρ' ρ'' T) (hreal : ∀ t ∈ Icc 0 T, IsReal (ρ t)) (hc : 0 < c)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x, c ≤ (pointValue (ρ t) x).re) :
    (∀ t ∈ Icc 0 T, ∀ V : Fn D, MemHs 2 V → V 0 = 0 →
      MemL2 (kAct (ρ t) V) ∧ kAct (ρ t) V 0 = 0) ∧
    (∀ t ∈ Icc 0 T, ∀ F : Fn D, MemL2 F → F 0 = 0 →
      ∃! V : Fn D, MemHs 2 V ∧ V 0 = 0 ∧ kAct (ρ t) V = F) ∧
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ F V : Fn D, MemHs 2 F → F 0 = 0 → MemHs 2 V → V 0 = 0 →
      kAct (ρ t) V = (fun m => ((1 + kSq m : ℝ) : ℂ) * F m) →
      √(normHsSq 2 V) ≤ C * √(normHsSq 2 F) := by
  obtain ⟨A, hA⟩ := paper_aux_uniform_l1 hD hρ
  have hsumρ : ∀ t ∈ Icc 0 T, Summable (ρ t) := fun t ht =>
    (Summable.of_nonneg_of_le (fun m => norm_nonneg _)
      (fun m => le_mul_of_one_le_left (norm_nonneg _) (by linarith [kSq_nonneg m]))
      (hA t ht).1).of_norm
  refine ⟨fun t ht V hV _ => ⟨(ke_kAct_bound (hA t ht).1 hV).1, paper_aux_kAct_zero _ _⟩,
    fun t ht F hF hF0 => ?_, ?_⟩
  · obtain ⟨C, -, hex⟩ := kAct_exists (D := D) hc A
    obtain ⟨V, hV2, hV0, hKV, -⟩ := hex (ρ t) (hA t ht).1 (hA t ht).2 (hpos t ht) F hF hF0
    exact ⟨V, ⟨hV2, hV0, hKV⟩, fun V' hV' => kAct_injective (hsumρ t ht) hc (hpos t ht)
      (memHs_mono (by norm_num) hV'.1) (memHs_mono (by norm_num) hV2) hV'.2.1 hV0
      (hV'.2.2.trans hKV.symm)⟩
  · obtain ⟨C, hC, hest⟩ := kAct_H2_estimate (D := D) hc A
    refine ⟨√(C * 2), Real.sqrt_nonneg _, fun t ht F V hF _ hV hV0 hK => ?_⟩
    obtain ⟨-, hle⟩ := hest (ρ t) (hA t ht).1 (hA t ht).2 (hpos t ht) V hV hV0
    rw [hK] at hle
    have h2 := mul_le_mul_of_nonneg_left (paper_aux_oneSubLap hF).2 hC
    calc √(normHsSq 2 V) ≤ √(C * 2 * normHsSq 2 F) := Real.sqrt_le_sqrt (by linarith)
      _ = √(C * 2) * √(normHsSq 2 F) := Real.sqrt_mul (mul_nonneg hC zero_le_two) _

/-- **Lemma 3.2 (b) (paper l.601–607, case `s = 0`, with the duality argument l.617–625; labels
ours), on the dense subspace.** Let `ρ ∈ 𝒟` be real-valued with `ρ ≥ c > 0`. Then, uniformly in
`t ∈ [0,T]`, `‖K_{ρ(t)}^{-1}(1-Δ)F‖₂ ≤ C ‖F‖₂` for every `F ∈ H^{2,⊥}`.

The paper's operator norm on `H^{0,⊥} = L^{2,⊥}` is tested here on the dense subspace `H^{2,⊥}`,
where `K_{ρ(t)}^{-1}(1-Δ)F` is the mean-zero `V ∈ H²` with `K_{ρ(t)} V = (1-Δ)F` (unique by
`paper_lemma_3_2_a`). In the reading of D33(a) (reading B) this covers the `s = 0` operator bound
except its extension to all of `L^{2,⊥}`, which is not stated (no `H⁻²` space yet), nor is the
`s = 0` invertibility `L^{2,⊥} → H^{-2,⊥}`. Here the reality of `ρ(t)` is
used (the duality argument needs `K_ρ` symmetric). (statement pending approval) -/
theorem paper_lemma_3_2_b (hD : D ≤ 3) {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}
    (hρ : InD ρ ρ' ρ'' T) (hreal : ∀ t ∈ Icc 0 T, IsReal (ρ t)) (hc : 0 < c)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x, c ≤ (pointValue (ρ t) x).re) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ F V : Fn D, MemHs 2 F → F 0 = 0 → MemHs 2 V → V 0 = 0 →
      kAct (ρ t) V = (fun m => ((1 + kSq m : ℝ) : ℂ) * F m) →
      √(normL2Sq V) ≤ C * √(normL2Sq F) := by
  obtain ⟨A, hA⟩ := paper_aux_uniform_l1 hD hρ
  obtain ⟨C, hC, hex⟩ := kAct_exists (D := D) hc A
  refine ⟨√(2 * C), Real.sqrt_nonneg _, fun t ht F V hF _ hV hV0 hK => ?_⟩
  obtain ⟨w, hw2, -, hKw, hwb⟩ :=
    hex (ρ t) (hA t ht).1 (hA t ht).2 (hpos t ht) V hV.memL2 hV0
  obtain ⟨-, hle⟩ := ne_dual_bound (hA t ht).1 (hreal t ht) hV hw2 hKw hC hwb
  have heq : ∑' m, ((1 + kSq m) ^ 2)⁻¹ * ‖kAct (ρ t) V m‖ ^ 2 = normL2Sq F := by
    unfold normL2Sq
    refine tsum_congr fun m => ?_
    rw [hK]
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bracket_pos m).le,
      mul_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 (bracket_pos m).ne')]
  rw [heq] at hle
  calc √(normL2Sq V) ≤ √(2 * C * normL2Sq F) := Real.sqrt_le_sqrt hle
    _ = √(2 * C) * √(normL2Sq F) := Real.sqrt_mul (mul_nonneg zero_le_two hC) _

/-! ## Lemmas 3.3 and 3.4: bilinear densities and one-body products -/

section ManyBody

variable [NeZero N]

omit [NeZero N] in
theorem paper_aux_totNormSq_nonneg (σ : ℝ) (a : (Fin N → Mom D) → ℝ) : 0 ≤ totNormSq σ a :=
  tsum_nonneg fun _ => mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (sq_nonneg _)

theorem paper_aux_qPsi_zero (Vee : Fn D) (Ψ : Wf N D) : qPsi Vee Ψ 0 = 0 := by
  simp [qPsi, kDot]

/-- **Lemma 3.3 (paper l.630–640), literal form, real `s`.** For any `Ψ₁, Ψ₂ ∈ L²` and any real
`0 ≤ s ≤ s₁, s₂` with `s₁ + s₂ > s + D/2`,
`‖ρ_{Ψ₁,Ψ₂}‖_{H^s} ≤ C ‖⟨𝒫⟩^{s₁}Ψ₁‖₂ ‖⟨𝒫⟩^{s₂}Ψ₂‖₂`.

Encoding as in `paper_lemma_3_3`: `ρ_{Ψ₁,Ψ₂}` is `rhoBil`, `‖⟨𝒫⟩^σ Ψ‖₂²` is
`totNormSq σ |Ψ̂| = ∑ (1 + |P|²)^σ |Ψ̂|²`; `‖·‖²_{H^s}` is the paper's norm with real `s`
(`normHsRSq`, weight `1 + |k|^{2s}`). The first conjunct says that the series defining
`ρ̂_{Ψ₁,Ψ₂}(k)` (TeX l.645) converges absolutely. Same unavoidable finiteness hypotheses as the
`ℕ` version. `D ≤ 3` is not needed (a strengthening). At `s = n ∈ ℕ` this gives
`paper_lemma_3_3` (`memHsR_natCast_iff`, `normHsRSq_natCast`). `C` depends on `s, s₁, s₂, N, D`.
(statement pending approval) -/
theorem paper_lemma_3_3_real {s s₁ s₂ : ℝ} (hs : 0 ≤ s) (h₁ : s ≤ s₁) (h₂ : s ≤ s₂)
    (hsum : s + D / 2 < s₁ + s₂) :
    ∃ C ≥ 0, ∀ Ψ₁ Ψ₂ : Wf N D, MemL2N Ψ₁ → MemL2N Ψ₂ →
      Summable (fun pv => totWeight s₁ pv * ‖Ψ₁ pv‖ ^ 2) →
      Summable (fun pv => totWeight s₂ pv * ‖Ψ₂ pv‖ ^ 2) →
      (∀ m, Summable fun pv => ‖conj (Ψ₁ pv) * Ψ₂ (Function.update pv 0 (pv 0 + m))‖) ∧
      MemHsR s (rhoBil Ψ₁ Ψ₂) ∧
      √(normHsRSq s (rhoBil Ψ₁ Ψ₂))
        ≤ C * √(totNormSq s₁ (fun pv => ‖Ψ₁ pv‖)) * √(totNormSq s₂ (fun pv => ‖Ψ₂ pv‖)) := by
  obtain ⟨C, hC, hb⟩ := paper_aux_rhoAbs_bound_real (N := N) (D := D) hs h₁ h₂ hsum
  refine ⟨√C, Real.sqrt_nonneg _, fun Ψ₁ Ψ₂ _ _ hΨ₁ hΨ₂ => ?_⟩
  obtain ⟨hpt, hsm, hle⟩ := hb (fun pv => ‖Ψ₁ pv‖) (fun pv => ‖Ψ₂ pv‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hΨ₁ hΨ₂
  have habs : ∀ m, Summable fun pv => ‖conj (Ψ₁ pv) * Ψ₂ (Function.update pv 0 (pv 0 + m))‖ :=
    fun m => by simpa only [norm_mul, Complex.norm_conj] using hpt m
  have hnorm : ∀ m, ‖rhoBil Ψ₁ Ψ₂ m‖ ≤ rhoAbs (fun pv => ‖Ψ₁ pv‖) (fun pv => ‖Ψ₂ pv‖) m := by
    intro m
    simp only [rhoBil, rhoAbs]
    rw [norm_mul, Complex.norm_natCast]
    gcongr
    refine (norm_tsum_le_tsum_norm (habs m)).trans_eq ?_
    simp only [norm_mul, Complex.norm_conj]
  have hw : ∀ m : Mom D, 0 ≤ 1 + kSq m ^ s := fun m =>
    add_nonneg zero_le_one (Real.rpow_nonneg (kSq_nonneg m) s)
  have hle' : ∀ m, (1 + kSq m ^ s) * ‖rhoBil Ψ₁ Ψ₂ m‖ ^ 2
      ≤ (1 + kSq m ^ s) * rhoAbs (fun pv => ‖Ψ₁ pv‖) (fun pv => ‖Ψ₂ pv‖) m ^ 2 := fun m => by
    have := hw m
    gcongr
    exact hnorm m
  have hmem : MemHsR s (rhoBil Ψ₁ Ψ₂) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (hw m) (sq_nonneg _)) hle' hsm
  exact ⟨habs, hmem, paper_aux_sqrt_le hC (paper_aux_totNormSq_nonneg _ _)
    ((Summable.tsum_le_tsum hle' hmem hsm).trans hle)⟩

/-- **Lemma 3.3 (paper l.630–640), literal form, `s ∈ ℕ`.** For any `Ψ₁, Ψ₂ ∈ L²` and any
`0 ≤ s ≤ s₁, s₂` with `s₁ + s₂ > s + D/2`,
`‖ρ_{Ψ₁,Ψ₂}‖_{H^s} ≤ C ‖⟨𝒫⟩^{s₁}Ψ₁‖₂ ‖⟨𝒫⟩^{s₂}Ψ₂‖₂`.

Encoding: `ρ_{Ψ₁,Ψ₂}` is `rhoBil` (its coefficients as in TeX l.645), `‖⟨𝒫⟩^σ Ψ‖₂²` is
`totNormSq σ |Ψ̂| = ∑ (1 + |P|²)^σ |Ψ̂|²`. This specializes `paper_lemma_3_3_real` to natural `s`
with real `s₁, s₂`. The two
weighted sums are finite (otherwise the paper's right-hand side is `+∞` and the claim is empty,
while a divergent `tsum` would be the junk value `0`). The conclusion also records
`ρ_{Ψ₁,Ψ₂} ∈ H^s`. `D ≤ 3` (the paper's global assumption) is not needed: a strengthening. `C`
depends on `s, s₁, s₂, N, D`. (statement pending approval) -/
theorem paper_lemma_3_3 {s : ℕ} {s₁ s₂ : ℝ} (h₁ : (s : ℝ) ≤ s₁) (h₂ : (s : ℝ) ≤ s₂)
    (hsum : (s : ℝ) + D / 2 < s₁ + s₂) :
    ∃ C ≥ 0, ∀ Ψ₁ Ψ₂ : Wf N D, MemL2N Ψ₁ → MemL2N Ψ₂ →
      Summable (fun pv => totWeight s₁ pv * ‖Ψ₁ pv‖ ^ 2) →
      Summable (fun pv => totWeight s₂ pv * ‖Ψ₂ pv‖ ^ 2) →
      MemHs s (rhoBil Ψ₁ Ψ₂) ∧
      √(normHsSq s (rhoBil Ψ₁ Ψ₂))
        ≤ C * √(totNormSq s₁ (fun pv => ‖Ψ₁ pv‖)) * √(totNormSq s₂ (fun pv => ‖Ψ₂ pv‖)) := by
  obtain ⟨C, hC, h⟩ := paper_lemma_3_3_real (N := N) (D := D) (Nat.cast_nonneg s) h₁ h₂ hsum
  refine ⟨C, hC, fun ψ φ hψ hφ h₁' h₂' => ?_⟩
  simpa only [memHsR_natCast_iff, normHsRSq_natCast] using (h ψ φ hψ hφ h₁' h₂').2

/-- **Lemma 3.3, "in particular" (paper l.638–639), literal form.** For `s ∈ {0,1,2}`,
`‖ρ_{Ψ₁,Ψ₂}‖_{H^s} ≤ C ‖⟨𝒫⟩²Ψ₁‖₂ ‖⟨𝒫⟩^sΨ₂‖₂`.

Encoding as in `paper_lemma_3_3`; `s ∈ {0,1,2}` is `s : ℕ`, `s ≤ 2`. `D ≤ 3` is the paper's global
assumption and is needed here (`2 + s > s + D/2`). Same unavoidable finiteness hypotheses.
(statement pending approval) -/
theorem paper_lemma_3_3_special (hD : D ≤ 3) {s : ℕ} (hs : s ≤ 2) :
    ∃ C ≥ 0, ∀ Ψ₁ Ψ₂ : Wf N D, MemL2N Ψ₁ → MemL2N Ψ₂ →
      Summable (fun pv => totWeight 2 pv * ‖Ψ₁ pv‖ ^ 2) →
      Summable (fun pv => totWeight s pv * ‖Ψ₂ pv‖ ^ 2) →
      MemHs s (rhoBil Ψ₁ Ψ₂) ∧
      √(normHsSq s (rhoBil Ψ₁ Ψ₂))
        ≤ C * √(totNormSq 2 (fun pv => ‖Ψ₁ pv‖)) * √(totNormSq s (fun pv => ‖Ψ₂ pv‖)) := by
  have hD' : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  have hs' : (s : ℝ) ≤ 2 := by exact_mod_cast hs
  exact paper_lemma_3_3 (s₁ := 2) (s₂ := s) hs' le_rfl (by linarith)

/-- **Lemma 3.4 (paper l.670–678), literal form, real `s`.** For `Ψ ∈ L²(Λ^N)`, `f ∈ L²(Λ)` and
any real `0 ≤ s ≤ s₁`, `s₂ ≥ 0` with `s₁ + s₂ > D/2`,
`‖fΨ‖_{H^s} ≤ C ‖f‖_{H^{s₁}} ‖⟨𝒫⟩^{s₂}Ψ‖_{H^s}`, where `(fΨ)(x, X) = f(x) Ψ(x, X)`.

Encoding as in `paper_lemma_3_4`: `fΨ` is `mulOne f Ψ`, the first conjunct says that its defining
series converges absolutely; `‖f‖²_{H^{s₁}}` is `normHsRSq s₁ f` (under `MemHsR s₁ f`, which is
the `ℕ` version's inline summability hypothesis), `‖fΨ‖²_{H^s}` is `normHsRSqN s`, and
`‖⟨𝒫⟩^{s₂}Ψ‖²_{H^s} = ∑ (1 + |p⃗|^{2s}) (1 + |P|²)^{s₂} |Ψ̂|²` with the real power
`(kSqN p⃗)^s`. Same unavoidable finiteness hypotheses as the `ℕ` version. `D ≤ 3` is not needed
(a strengthening). At `s = n ∈ ℕ` this gives `paper_lemma_3_4` (`normHsRSqN_natCast`,
`memHsRN_natCast_iff`, `Real.rpow_natCast`). (statement pending approval) -/
theorem paper_lemma_3_4_real {s s₁ s₂ : ℝ} (hs : 0 ≤ s) (h₁ : s ≤ s₁) (h₂ : 0 ≤ s₂)
    (hsum : (D : ℝ) / 2 < s₁ + s₂) :
    ∃ C ≥ 0, ∀ (f : Fn D) (Ψ : Wf N D), MemL2 f → MemL2N Ψ → MemHsR s₁ f →
      Summable (fun pv => (1 + kSqN pv ^ s) * totWeight s₂ pv * ‖Ψ pv‖ ^ 2) →
      (∀ pv, Summable fun q => ‖f q * Ψ (Function.update pv 0 (pv 0 - q))‖) ∧
      MemHsRN s (mulOne f Ψ) ∧
      √(normHsRSqN s (mulOne f Ψ))
        ≤ C * √(normHsRSq s₁ f)
          * √(∑' pv, (1 + kSqN pv ^ s) * totWeight s₂ pv * ‖Ψ pv‖ ^ 2) := by
  have hs₁ : 0 ≤ s₁ := hs.trans h₁
  obtain ⟨C, hC, h⟩ := paper_aux_mulOne_bound_real (N := N) (D := D) hs h₁ h₂ hsum
  refine ⟨√(C * 2 ^ s₁), Real.sqrt_nonneg _, fun f Ψ _ _ hf hΨ => ?_⟩
  have hf0 : Summable fun q => (1 + kSq q ^ s₁) * ‖f q‖ ^ 2 := hf
  have hle : ∀ q, (1 + kSq q) ^ s₁ * ‖f q‖ ^ 2 ≤ 2 ^ s₁ * ((1 + kSq q ^ s₁) * ‖f q‖ ^ 2) :=
    fun q => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hsB_weight_le hs₁ q) (sq_nonneg _)
  have hf' : Summable fun q => (1 + kSq q) ^ s₁ * ‖f q‖ ^ 2 :=
    Summable.of_nonneg_of_le
      (fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _) (sq_nonneg _)) hle
      (hf0.mul_left _)
  obtain ⟨hconv, hmem, hbd⟩ := h f Ψ hf' hΨ
  refine ⟨hconv, hmem, ?_⟩
  have htsum : ∑' q, (1 + kSq q) ^ s₁ * ‖f q‖ ^ 2 ≤ 2 ^ s₁ * normHsRSq s₁ f := by
    rw [normHsRSq, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hle hf' (hf0.mul_left _)
  have hb0 : 0 ≤ ∑' pv, (1 + kSqN pv ^ s) * totWeight s₂ pv * ‖Ψ pv‖ ^ 2 :=
    tsum_nonneg fun pv => mul_nonneg (mul_nonneg
      (add_nonneg zero_le_one (Real.rpow_nonneg (kSqN_nonneg pv) s))
      (Real.rpow_nonneg (bracket_pos _).le _)) (sq_nonneg _)
  refine paper_aux_sqrt_le (mul_nonneg hC (by positivity)) (normHsRSq_nonneg f) ?_
  calc normHsRSqN s (mulOne f Ψ)
      ≤ C * (∑' q, (1 + kSq q) ^ s₁ * ‖f q‖ ^ 2)
          * ∑' pv, (1 + kSqN pv ^ s) * totWeight s₂ pv * ‖Ψ pv‖ ^ 2 := hbd
    _ ≤ C * (2 ^ s₁ * normHsRSq s₁ f)
          * ∑' pv, (1 + kSqN pv ^ s) * totWeight s₂ pv * ‖Ψ pv‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htsum hC) hb0
    _ = C * 2 ^ s₁ * normHsRSq s₁ f
          * ∑' pv, (1 + kSqN pv ^ s) * totWeight s₂ pv * ‖Ψ pv‖ ^ 2 := by ring

/-- **Lemma 3.4 (paper l.670–678), literal form, `s ∈ ℕ`.** For `Ψ ∈ L²(Λ^N)`, `f ∈ L²(Λ)` and any
`0 ≤ s ≤ s₁`, `s₂ ≥ 0` with `s₁ + s₂ > D/2`, `‖fΨ‖_{H^s} ≤ C ‖f‖_{H^{s₁}} ‖⟨𝒫⟩^{s₂}Ψ‖_{H^s}`, where
`(fΨ)(x, X) = f(x) Ψ(x, X)`.

Encoding: `fΨ` is `mulOne f Ψ` (coefficients `∑_q f̂(q) Ψ̂(p⃗ - q e₁)`); the first conjunct says
that this series converges absolutely, i.e. that the product is defined. `‖f‖²_{H^{s₁}}` for
real `s₁` is the paper's `∑ (1 + |k|^{2s₁}) |f̂|²` (`kSq q ^ s₁`, a real power);
`‖⟨𝒫⟩^{s₂}Ψ‖²_{H^s} = ∑ (1 + |p⃗|^{2s}) (1 + |P|²)^{s₂} |Ψ̂|²`. The paper allows real `s`; here
`s ∈ ℕ`, `s₁, s₂` real. Unavoidable extra hypotheses: the two norms on the right are finite (junk
value of a divergent `tsum`). `D ≤ 3` (the paper's global assumption) is not needed: a
strengthening. (statement pending approval) -/
theorem paper_lemma_3_4 {s : ℕ} {s₁ s₂ : ℝ} (h₁ : (s : ℝ) ≤ s₁) (h₂ : 0 ≤ s₂)
    (hsum : (D : ℝ) / 2 < s₁ + s₂) :
    ∃ C ≥ 0, ∀ (f : Fn D) (Ψ : Wf N D), MemL2 f → MemL2N Ψ →
      Summable (fun q => (1 + kSq q ^ s₁) * ‖f q‖ ^ 2) →
      Summable (fun pv => (1 + kSqN pv ^ s) * totWeight s₂ pv * ‖Ψ pv‖ ^ 2) →
      (∀ pv, Summable fun q => ‖f q * Ψ (Function.update pv 0 (pv 0 - q))‖) ∧
      MemHsN s (mulOne f Ψ) ∧
      √(normHsSqN s (mulOne f Ψ))
        ≤ C * √(∑' q, (1 + kSq q ^ s₁) * ‖f q‖ ^ 2)
          * √(∑' pv, (1 + kSqN pv ^ s) * totWeight s₂ pv * ‖Ψ pv‖ ^ 2) := by
  simpa only [Real.rpow_natCast, memHsRN_natCast_iff, normHsRSqN_natCast, MemHsR, normHsRSq] using
    paper_lemma_3_4_real (N := N) (D := D) (Nat.cast_nonneg s) h₁ h₂ hsum

/-- **Lemma 3.4, first "in particular" (paper l.676), literal form.**
`‖fΨ‖₂ ≤ C ‖f‖_{H¹} ‖⟨𝒫⟩Ψ‖₂`.

Encoding as in `paper_lemma_3_4`; `f ∈ L²` with `‖f‖_{H¹} < ∞` is `MemHs 1 f`. `D ≤ 3` is the
paper's global assumption and is needed (`1 + 1 > D/2`). (statement pending approval) -/
theorem paper_lemma_3_4_special_L2 (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ (f : Fn D) (Ψ : Wf N D), MemHs 1 f → MemL2N Ψ →
      Summable (fun pv => totWeight 1 pv * ‖Ψ pv‖ ^ 2) →
      (∀ pv, Summable fun q => ‖f q * Ψ (Function.update pv 0 (pv 0 - q))‖) ∧
      MemL2N (mulOne f Ψ) ∧
      √(normL2SqN (mulOne f Ψ))
        ≤ C * √(normHsSq 1 f) * √(totNormSq 1 (fun pv => ‖Ψ pv‖)) := by
  obtain ⟨C, hC, h⟩ := mulOne_bound_L2 (N := N) hD
  have hD' : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨C', -, h'⟩ := mulOne_bound (N := N) (D := D) (s := 0) (s₁ := 1) (s₂ := 1)
    (by norm_num) (by norm_num) (by linarith)
  refine ⟨√C, Real.sqrt_nonneg _, fun f Ψ hf _ hΨ => ?_⟩
  have hf' : Summable fun q => (1 + kSq q) ^ (1 : ℝ) * ‖f q‖ ^ 2 :=
    (show MemHs 1 f from hf).congr fun q => by rw [Real.rpow_one, pow_one]
  have hΨ' : Summable fun pv => (1 + kSqN pv ^ 0) * totWeight 1 pv * ‖Ψ pv‖ ^ 2 :=
    (hΨ.mul_left 2).congr fun pv => by ring
  obtain ⟨hmem, hle⟩ := h f Ψ hf hΨ
  exact ⟨(h' f Ψ hf' hΨ').1, hmem, paper_aux_sqrt_le hC (nx_normHsSq_nonneg 1 f) hle⟩

/-- **Lemma 3.4, second "in particular" (paper l.677), literal form.** For `s ∈ {0,1,2}`,
`‖fΨ‖_{H^s} ≤ C ‖f‖_{H^s} ‖⟨𝒫⟩^{2-s}Ψ‖_{H^s}`.

Encoding as in `paper_lemma_3_4`; `s ∈ {0,1,2}` is `s : ℕ`, `s ≤ 2`. `D ≤ 3` is the paper's global
assumption and is needed (`s + (2 - s) > D/2`). (statement pending approval) -/
theorem paper_lemma_3_4_special_Hs (hD : D ≤ 3) {s : ℕ} (hs : s ≤ 2) :
    ∃ C ≥ 0, ∀ (f : Fn D) (Ψ : Wf N D), MemHs s f → MemL2N Ψ →
      Summable (fun pv => (1 + kSqN pv ^ s) * totWeight (2 - (s : ℝ)) pv * ‖Ψ pv‖ ^ 2) →
      (∀ pv, Summable fun q => ‖f q * Ψ (Function.update pv 0 (pv 0 - q))‖) ∧
      MemHsN s (mulOne f Ψ) ∧
      √(normHsSqN s (mulOne f Ψ))
        ≤ C * √(normHsSq s f)
          * √(∑' pv, (1 + kSqN pv ^ s) * totWeight (2 - (s : ℝ)) pv * ‖Ψ pv‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := mulOne_bound_Hs (N := N) hD hs
  have hD' : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  have hs' : (s : ℝ) ≤ 2 := by exact_mod_cast hs
  obtain ⟨C', -, h'⟩ := mulOne_bound (N := N) (D := D) (s := s) (s₁ := s) (s₂ := 2 - s)
    le_rfl (by linarith) (by linarith)
  refine ⟨√C, Real.sqrt_nonneg _, fun f Ψ hf _ hΨ => ?_⟩
  have hf' : Summable fun q => (1 + kSq q) ^ (s : ℝ) * ‖f q‖ ^ 2 := by
    refine Summable.of_nonneg_of_le
      (fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _) (sq_nonneg _))
      (fun q => ?_) (hf.mul_left (2 ^ (s : ℝ)))
    have h2 := paper_aux_rpow_le (kSq_nonneg q) (Nat.cast_nonneg s)
    rw [Real.rpow_natCast (kSq q)] at h2
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  obtain ⟨hmem, hle⟩ := h f Ψ hf hΨ
  exact ⟨(h' f Ψ hf' hΨ).1, hmem, paper_aux_sqrt_le hC (nx_normHsSq_nonneg s f) hle⟩

end ManyBody

/-! ## The potential `V_Ψ`: (2.4) and Lemma 3.5 -/

section Data

variable [NeZero N] {Vee : Fn D} {fermionic : Bool} {Ψ₀ : Wf N D} {ρ ρ' ρ'' : ℝ → Fn D}
  {T c : ℝ}

theorem paper_aux_isVPsi_unique (hD : D ≤ 3) (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c)
    {t : ℝ} (ht : t ∈ Icc 0 T) {Ψ : Wf N D} {V V' : Fn D}
    (hV : IsVPsi Vee ρ ρ'' t Ψ V) (hV' : IsVPsi Vee ρ ρ'' t Ψ V') : V = V' :=
  hdata.invert_K_unique hD t ht V V' hV.1 hV'.1 hV.2.1 hV'.2.1
    (funext fun m => mul_left_cancel₀ two_ne_zero ((hV.2.2 m).trans (hV'.2.2 m).symm))

theorem paper_aux_isReal_qPsi (hD : D ≤ 3) (hVee : VeeAssumption Vee) {Ψ : Wf N D}
    (hΨ : MemH12 Ψ) : IsReal (qPsi Vee Ψ) := by
  have hsupp : ∀ M : ℕ, NxSupp (finite_support_truncN M Ψ).toFinset (truncN M Ψ) :=
    fun M p hp => by
      by_contra h
      exact hp ((Set.Finite.mem_toFinset _).2 h)
  have hle : ∀ M : ℕ, normH12Sq (truncN M Ψ) ≤ normH12Sq Ψ := fun M => by
    refine Summable.tsum_le_tsum (fun pv => ?_) (hsupp M).memH12 hΨ
    simp only [truncN]
    split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith [kSqN_nonneg pv]))
        (sq_nonneg _)
  exact nx_isReal_of_tendsto (fun M => nx_isReal_qPsi hVee (hsupp M))
    (nx_tendsto_qPsi hD hVee (a := fun M => truncN M Ψ) (B := normH12Sq Ψ)
      (fun M => ⟨(hsupp M).memH12, hle M⟩) hΨ le_rfl
      (tendsto_normHsSqN_truncN_sub ((memH12_iff_memHsN_one Ψ).1 hΨ).1))

theorem paper_aux_isNLS (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {T' : ℝ} (hT' : T' ∈ Ioc 0 T)
    {Ψ : ℝ → Wf N D} {V : ℝ → Fn D} (hΨ : InClass Ψ T')
    (hV : ∀ t ∈ Icc 0 T', IsVPsi Vee ρ ρ'' t (Ψ t) (V t))
    (hsol : IsSolution Vee (nlsPot V ρ' Ψ) Ψ₀ T' Ψ) : IsNLS Vee ρ ρ' ρ'' Ψ₀ T' Ψ V := by
  have hsub : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT'.2
  obtain ⟨B, hB⟩ := hΨ.2.1
  obtain ⟨CQ, hCQ, hQb⟩ := nx_qPsi_bound (N := N) hD hVee
  obtain ⟨CV, hCV, hVsp⟩ := hdata.nx_V_spec (Vee := Vee) hD
  have hsp : ∀ t ∈ Icc 0 T', IsReal (nxV Vee ρ ρ'' t (Ψ t)) ∧
      IsVPsi Vee ρ ρ'' t (Ψ t) (nxV Vee ρ ρ'' t (Ψ t)) ∧
      normHsSq 2 (nxV Vee ρ ρ'' t (Ψ t)) ≤ CV * (1 + normL2Sq (qPsi Vee (Ψ t))) :=
    fun t ht => hVsp t (hsub ht) (Ψ t) (hB t ht).1 (hQb _ (hB t ht).1).1
      (paper_aux_isReal_qPsi hD hVee (hB t ht).1)
  have hVe : ∀ t ∈ Icc 0 T', V t = nxV Vee ρ ρ'' t (Ψ t) := fun t ht =>
    paper_aux_isVPsi_unique hD hdata (hsub ht) (hV t ht) (hsp t ht).2.1
  refine ⟨hΨ, ⟨CV * (1 + CQ * B ^ 2), fun t ht => ⟨(hV t ht).1, ?_⟩⟩,
    fun t ht => ⟨by rw [hVe t ht]; exact (hsp t ht).1, hV t ht⟩, hsol⟩
  rw [hVe t ht]
  refine (hsp t ht).2.2.trans (mul_le_mul_of_nonneg_left ?_ hCV)
  have h1 := (hQb _ (hB t ht).1).2
  have h2 : normH12Sq (Ψ t) ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ (normH12Sq_nonneg' (hB t ht).1) (hB t ht).2 2
  have := mul_le_mul_of_nonneg_left h2 hCQ
  linarith

/-- **(2.4) is well defined (paper l.463–465 and l.477), literal form.** For `V_ee, Ψ₀, ρ, T` as in
Theorem 2.6, every `t ∈ [0,T]` and every `Ψ ∈ H¹₂`, there is exactly one mean-zero `V ∈ H²` with
`2 K_{ρ(t)} V = -∂ₜ²ρ(t) - Δ²ρ(t) + Q_Ψ`, i.e. `V_Ψ(t) = ½ K_{ρ(t)}^{-1}(…)` is defined.

Encoding: `IsVPsi` (coefficientwise equation, `V ∈ H²`, `V̂(0) = 0`). The paper does not say for
which `Ψ` it defines `V_Ψ`; `Ψ ∈ H¹₂` is where Lemma 3.5 uses it (`Q_Ψ ∈ L²` needs it).
This statement is what makes "`V_Ψ` as defined in (2.4)" in Lemma 3.5 and "solution to (2.8)" in
Lemmas 3.10–3.13 non-vacuous. (statement pending approval) -/
theorem paper_VPsi_wellDefined (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∀ t ∈ Icc 0 T, ∀ Ψ : Wf N D, MemH12 Ψ → ∃! V : Fn D, IsVPsi Vee ρ ρ'' t Ψ V := by
  intro t ht Ψ hΨ
  obtain ⟨C, -, hK⟩ := hdata.invert_K_exists hD
  obtain ⟨CQ, -, hQb⟩ := nx_qPsi_bound (N := N) hD hVee
  obtain ⟨h4, -, -, -, h0''⟩ := hdata.mem_D
  set F : Fn D := (1 / 2 : ℝ) • (-ρ'' t - bilap (ρ t) + qPsi Vee Ψ) with hFd
  have hF : MemL2 F :=
    ((((h0''.1 t ht).neg.sub (paper_aux_memHs_zero (vc_bilap_bound (h4.1 t ht)).1)).add
      (paper_aux_memHs_zero (hQb Ψ hΨ).1)).smul _).memL2
  have hF0 : F 0 = 0 := by
    simp [hFd, hdata.nx_rho''_zero t ht, paper_aux_bilap_zero, paper_aux_qPsi_zero]
  obtain ⟨V, hV2, hV0, hKV, -⟩ := hK t ht F hF hF0
  have hVV : IsVPsi Vee ρ ρ'' t Ψ V := by
    refine ⟨hV2, hV0, fun m => ?_⟩
    rw [hKV, hFd]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Complex.real_smul]
    push_cast
    ring
  exact ⟨V, hVV, fun V' hV' => paper_aux_isVPsi_unique hD hdata ht hV' hVV⟩

theorem paper_aux_normL2Sq_le {s : ℕ} {f : Fn D} (hf : MemHs s f) : normL2Sq f ≤ normHsSq s f :=
  Summable.tsum_le_tsum (fun m => le_mul_of_one_le_left (sq_nonneg _) (one_le_weight s m))
    hf.memL2 hf

theorem paper_aux_V_bound (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∃ K ≥ 0, ∀ t ∈ Icc 0 T, ∀ Ψ : Wf N D, MemH12 Ψ → ∀ V : Fn D, IsVPsi Vee ρ ρ'' t Ψ V →
      normHsSq 2 V ≤ K * (1 + normH12Sq Ψ) ^ 2 := by
  obtain ⟨A, hA⟩ := paper_aux_uniform_l1 hD hdata.mem_D
  obtain ⟨C₀, hC₀, hest⟩ := kAct_H2_estimate (D := D) hdata.c_pos A
  obtain ⟨CQ, hCQ, hQb⟩ := nx_qPsi_bound (N := N) hD hVee
  obtain ⟨h4, -, -, -, h0''⟩ := hdata.mem_D
  obtain ⟨B4, hB4⟩ := h4.bdd
  obtain ⟨B0, hB0⟩ := h0''.bdd
  have hab : 0 ≤ max B0 0 + max B4 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  refine ⟨C₀ * (max B0 0 + max B4 0 + CQ), mul_nonneg hC₀ (add_nonneg hab hCQ),
    fun t ht Ψ hΨ V hV => ?_⟩
  obtain ⟨hKL, hle⟩ := hest (ρ t) (hA t ht).1 (hA t ht).2 (hdata.positivity t ht) V hV.1 hV.2.1
  have hρ''L : MemL2 (ρ'' t) := (h0''.1 t ht).memL2
  obtain ⟨hbL, hbb⟩ := vc_bilap_bound (h4.1 t ht)
  obtain ⟨hQL, hQle⟩ := hQb Ψ hΨ
  have hpt : ∀ m, ‖kAct (ρ t) V m‖ ^ 2
      ≤ ‖ρ'' t m‖ ^ 2 + ‖bilap (ρ t) m‖ ^ 2 + ‖qPsi Vee Ψ m‖ ^ 2 := by
    intro m
    have e : kAct (ρ t) V m = (-ρ'' t m - bilap (ρ t) m + qPsi Vee Ψ m) / 2 := by
      rw [← hV.2.2 m]; ring
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [e, norm_div, h2]
    have htri : ‖-ρ'' t m - bilap (ρ t) m + qPsi Vee Ψ m‖
        ≤ ‖ρ'' t m‖ + ‖bilap (ρ t) m‖ + ‖qPsi Vee Ψ m‖ := by
      calc _ ≤ ‖-ρ'' t m - bilap (ρ t) m‖ + ‖qPsi Vee Ψ m‖ := norm_add_le _ _
        _ ≤ ‖-ρ'' t m‖ + ‖bilap (ρ t) m‖ + ‖qPsi Vee Ψ m‖ := by
          gcongr; exact norm_sub_le _ _
        _ = _ := by rw [norm_neg]
    have h0 := norm_nonneg (-ρ'' t m - bilap (ρ t) m + qPsi Vee Ψ m)
    have hsq := mul_self_le_mul_self h0 htri
    nlinarith [sq_nonneg (‖ρ'' t m‖ - ‖bilap (ρ t) m‖), sq_nonneg (‖ρ'' t m‖ - ‖qPsi Vee Ψ m‖),
      sq_nonneg (‖bilap (ρ t) m‖ - ‖qPsi Vee Ψ m‖)]
  have hsum : normL2Sq (kAct (ρ t) V)
      ≤ normL2Sq (ρ'' t) + normL2Sq (bilap (ρ t)) + normL2Sq (qPsi Vee Ψ) := by
    unfold normL2Sq
    rw [← Summable.tsum_add hρ''L hbL, ← Summable.tsum_add (hρ''L.add hbL) hQL]
    exact Summable.tsum_le_tsum hpt hKL ((hρ''L.add hbL).add hQL)
  have e1 := (paper_aux_normL2Sq_le (h0''.1 t ht)).trans (hB0 t ht).2
  have e2 := hbb.trans (hB4 t ht).2
  have hx := normH12Sq_nonneg' hΨ
  have hx1 : normH12Sq Ψ ^ 2 ≤ (1 + normH12Sq Ψ) ^ 2 := by nlinarith
  have hx2 : 1 ≤ (1 + normH12Sq Ψ) ^ 2 := by nlinarith
  calc normHsSq 2 V ≤ C₀ * normL2Sq (kAct (ρ t) V) := hle
    _ ≤ C₀ * (max B0 0 + max B4 0 + CQ * normH12Sq Ψ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [le_max_left B0 0, le_max_left B4 0]) hC₀
    _ ≤ C₀ * ((max B0 0 + max B4 0 + CQ) * (1 + normH12Sq Ψ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hC₀
        nlinarith [mul_le_mul_of_nonneg_left hx1 hCQ, mul_le_mul_of_nonneg_left hx2 hab]
    _ = C₀ * (max B0 0 + max B4 0 + CQ) * (1 + normH12Sq Ψ) ^ 2 := by ring

/-- **Lemma 3.5, (3.2) (paper l.691–698), literal form.** For `V_Ψ` as defined in (2.4),
`‖V_Ψ‖_{H²} ≤ C ‖Ψ‖²_{H¹₂} + C ‖ρ‖_𝒟`, uniformly in `t ∈ [0,T]`.

Encoding: `V_Ψ(t)` is any `V` with `IsVPsi … t Ψ V` (it exists and is unique by
`paper_VPsi_wellDefined`; no reality hypothesis on `Q_Ψ`, unlike `DensityData.nx_V_spec`).
`‖ρ‖_𝒟 = max_{0 ≤ s ≤ T} (‖ρ(s)‖_{H⁴} + ‖∂ₜρ(s)‖_{H²} + ‖∂ₜ²ρ(s)‖₂)` (TeX l.378–384) is the `sSup`
over `[0,T]`; the set is nonempty and bounded under `InD` (continuous curves on a compact interval),
so the `sSup` is the honest maximum, not a junk value. Hypotheses: the data of Theorem 2.6 (the
paper's standing context for `ρ` and `V_ee`), plus `Ψ ∈ H¹₂` (unavoidable: `‖Ψ‖_{H¹₂}` must be
finite; `normH12Sq` of a non-`H¹₂` state is the junk value `0`). `C` is chosen after the data, so
it may depend on `ρ`, as the paper's `C` does through Lemma 3.2; then the statement is equivalent to
`‖V_Ψ‖_{H²} ≤ C (1 + ‖Ψ‖²_{H¹₂})` and the term `C ‖ρ‖_𝒟` is formally redundant (audit question 3).
(statement pending approval) -/
theorem paper_lemma_3_5_eq_3_2 (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ Ψ : Wf N D, MemH12 Ψ → ∀ V : Fn D, IsVPsi Vee ρ ρ'' t Ψ V →
      √(normHsSq 2 V) ≤ C * normH12Sq Ψ
        + C * sSup ((fun s => √(normHsSq 4 (ρ s)) + √(normHsSq 2 (ρ' s))
            + √(normL2Sq (ρ'' s))) '' Icc 0 T) := by
  obtain ⟨K, hK, hb⟩ := paper_aux_V_bound hD hVee hdata
  obtain ⟨h4, -, hc2, -, h0''⟩ := hdata.mem_D
  obtain ⟨B4, hB4⟩ := h4.bdd
  obtain ⟨B2, hB2⟩ := hc2.bdd
  obtain ⟨B0, hB0⟩ := h0''.bdd
  set g : ℝ → ℝ := fun s => √(normHsSq 4 (ρ s)) + √(normHsSq 2 (ρ' s))
    + √(normL2Sq (ρ'' s)) with hg
  have hbdd : BddAbove (g '' Icc 0 T) := by
    refine ⟨√B4 + √B2 + √B0, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact add_le_add (add_le_add (Real.sqrt_le_sqrt (hB4 s hs).2)
      (Real.sqrt_le_sqrt (hB2 s hs).2))
      (Real.sqrt_le_sqrt ((paper_aux_normL2Sq_le (h0''.1 s hs)).trans (hB0 s hs).2))
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hdata.T_pos.le⟩
  have hN1 : (1 : ℝ) ≤ normHsSq 4 (ρ 0) := by
    have hle : (1 + kSq (0 : Mom D) ^ 4) * ‖ρ 0 0‖ ^ 2 ≤ normHsSq 4 (ρ 0) :=
      Summable.le_tsum (h4.1 0 h0T) 0 (fun m _ =>
        mul_nonneg (add_nonneg zero_le_one (pow_nonneg (kSq_nonneg m) 4)) (sq_nonneg _))
    have hk : kSq (0 : Mom D) = 0 := by simp [kSq]
    rw [hdata.normalization 0 h0T, hk, Complex.norm_natCast] at hle
    have hN : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    nlinarith
  have hg1 : 1 ≤ g 0 := by
    have := Real.one_le_sqrt.mpr hN1
    simp only [hg]
    linarith [Real.sqrt_nonneg (normHsSq 2 (ρ' 0)), Real.sqrt_nonneg (normL2Sq (ρ'' 0))]
  have hS1 : 1 ≤ sSup (g '' Icc 0 T) := hg1.trans (le_csSup hbdd ⟨0, h0T, rfl⟩)
  refine ⟨√K, Real.sqrt_nonneg _, fun t ht Ψ hΨ V hV => ?_⟩
  have hx := normH12Sq_nonneg' hΨ
  have hS := mul_le_mul_of_nonneg_left hS1 (Real.sqrt_nonneg K)
  calc √(normHsSq 2 V) ≤ √(K * (1 + normH12Sq Ψ) ^ 2) := Real.sqrt_le_sqrt (hb t ht Ψ hΨ V hV)
    _ = √K * (1 + normH12Sq Ψ) := by rw [Real.sqrt_mul hK, Real.sqrt_sq (by linarith)]
    _ ≤ √K * normH12Sq Ψ + √K * sSup (g '' Icc 0 T) := by linarith

/-- **Lemma 3.5, (3.4) (paper l.705–713), literal form.** For `V_Ψ` as defined in (2.4) and a fixed
`Ψ ∈ H¹₂`, `‖V_Ψ(t) - V_Ψ(t')‖_{H²} ≤ C (‖ρ(t) - ρ(t')‖_{H⁴} + ‖∂ₜ²ρ(t) - ∂ₜ²ρ(t')‖₂)
(1 + ‖Ψ‖²_{H¹₂})` for all `t, t' ∈ [0,T]`.

Encoding: `V_Ψ(t)`, `V_Ψ(t')` are any `V`, `V'` with `IsVPsi` at `t`, `t'` for the same `Ψ`
(reading: in (3.4) `Ψ` does not depend on time). Hypotheses as in `paper_lemma_3_5_eq_3_2`. `C`
may depend on `ρ`, as the paper's `C` does through Lemma 3.2 (the paper's proof ends with
`(1 + ‖ρ‖_𝒟 + ‖Ψ‖²_{H¹₂})`, l.755–761, which this absorbs; audit question 3).
(statement pending approval) -/
theorem paper_lemma_3_5_eq_3_4 (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ Ψ : Wf N D, MemH12 Ψ → ∀ V V' : Fn D,
      IsVPsi Vee ρ ρ'' t Ψ V → IsVPsi Vee ρ ρ'' t' Ψ V' →
      √(normHsSq 2 (V - V'))
        ≤ C * (√(normHsSq 4 (ρ t - ρ t')) + √(normL2Sq (ρ'' t - ρ'' t'))) * (1 + normH12Sq Ψ) := by
  obtain ⟨K, hK, hb⟩ := paper_aux_V_bound hD hVee hdata
  obtain ⟨A, hA⟩ := paper_aux_uniform_l1 hD hdata.mem_D
  obtain ⟨C₀, hC₀, hest⟩ := kAct_H2_estimate (D := D) hdata.c_pos A
  obtain ⟨C₄, hC₄, hl1⟩ := ke_l1_le_H4 (D := D) hD
  obtain ⟨h4, -, -, -, h0''⟩ := hdata.mem_D
  have hD0 : 0 ≤ 2 * (1 + (D : ℝ) ^ 2) := by positivity
  set E : ℝ := 6 * (1 + (D : ℝ) ^ 2) * C₄ * K with hE
  have hE0 : 0 ≤ E := mul_nonneg (mul_nonneg (by positivity) hC₄) hK
  refine ⟨√(C₀ * (1 + E)), Real.sqrt_nonneg _, fun t ht t' ht' Ψ hΨ V V' hV hV' => ?_⟩
  have hρ1 : ∀ s ∈ Icc 0 T, MemHs 1 (ρ s) := fun s hs => memHs_mono (by norm_num) (h4.1 s hs)
  have hW := hV.1.sub hV'.1
  have hW0 : (V - V') 0 = 0 := by simp [hV.2.1, hV'.2.1]
  obtain ⟨hKW, hKle⟩ := hest (ρ t) (hA t ht).1 (hA t ht).2 (hdata.positivity t ht) _ hW hW0
  have hδ : MemHs 4 (ρ t - ρ t') := (h4.1 t ht).sub (h4.1 t' ht')
  obtain ⟨hδl, hδb⟩ := hl1 _ hδ
  obtain ⟨hKδ, hKδb⟩ := ke_kAct_bound hδl hV'.1
  obtain ⟨hbl, hblb⟩ := vc_bilap_bound hδ
  have hρ''L : MemL2 (ρ'' t - ρ'' t') := ((h0''.1 t ht).sub (h0''.1 t' ht')).memL2
  have hKe : ∀ m, kAct (ρ t) (V - V') m
      = (-(ρ'' t - ρ'' t') m - bilap (ρ t - ρ t') m) / 2 - kAct (ρ t - ρ t') V' m := by
    intro m
    have e1 := hV.2.2 m
    have e2 := hV'.2.2 m
    rw [ne_kAct_sub_right (hρ1 t ht) (memHs_mono (by norm_num) hV.1)
      (memHs_mono (by norm_num) hV'.1),
      ← kAct_sub_left (hρ1 t ht) (hρ1 t' ht') (memHs_mono (by norm_num) hV'.1)]
    simp only [Pi.sub_apply, bilap] at e1 e2 ⊢
    linear_combination e1 / 2 - e2 / 2
  have hpt : ∀ m, ‖kAct (ρ t) (V - V') m‖ ^ 2 ≤ ‖(ρ'' t - ρ'' t') m‖ ^ 2
      + ‖bilap (ρ t - ρ t') m‖ ^ 2 + 3 * ‖kAct (ρ t - ρ t') V' m‖ ^ 2 := by
    intro m
    rw [hKe m]
    set a := (ρ'' t - ρ'' t') m
    set b := bilap (ρ t - ρ t') m
    set k := kAct (ρ t - ρ t') V' m
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    have hab : ‖-a - b‖ ≤ ‖a‖ + ‖b‖ := (norm_sub_le _ _).trans (by rw [norm_neg])
    have htri : ‖(-a - b) / 2 - k‖ ≤ ‖a‖ / 2 + ‖b‖ / 2 + ‖k‖ := by
      calc ‖(-a - b) / 2 - k‖ ≤ ‖(-a - b) / 2‖ + ‖k‖ := norm_sub_le _ _
        _ ≤ ‖a‖ / 2 + ‖b‖ / 2 + ‖k‖ := by rw [norm_div, h2]; linarith
    have hsq := mul_self_le_mul_self (norm_nonneg _) htri
    nlinarith [sq_nonneg (‖a‖ / 2 - ‖b‖ / 2), sq_nonneg (‖a‖ / 2 - ‖k‖),
      sq_nonneg (‖b‖ / 2 - ‖k‖)]
  have hsum : normL2Sq (kAct (ρ t) (V - V')) ≤ normL2Sq (ρ'' t - ρ'' t')
      + normL2Sq (bilap (ρ t - ρ t')) + 3 * normL2Sq (kAct (ρ t - ρ t') V') := by
    unfold normL2Sq
    rw [← tsum_mul_left, ← Summable.tsum_add hρ''L hbl,
      ← Summable.tsum_add (hρ''L.add hbl) (hKδ.mul_left 3)]
    exact Summable.tsum_le_tsum hpt hKW ((hρ''L.add hbl).add (hKδ.mul_left 3))
  have hx := normH12Sq_nonneg' hΨ
  have hV'b := hb t' ht' Ψ hΨ V' hV'
  have h1 : normL2Sq (kAct (ρ t - ρ t') V')
      ≤ 2 * (1 + (D : ℝ) ^ 2) * (C₄ * normHsSq 4 (ρ t - ρ t')) * (K * (1 + normH12Sq Ψ) ^ 2) :=
    hKδb.trans (mul_le_mul (mul_le_mul_of_nonneg_left hδb hD0) hV'b (nx_normHsSq_nonneg _ _)
      (mul_nonneg hD0 (mul_nonneg hC₄ (nx_normHsSq_nonneg _ _))))
  set p := √(normHsSq 4 (ρ t - ρ t')) with hpd
  set q := √(normL2Sq (ρ'' t - ρ'' t')) with hqd
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hp2 : normHsSq 4 (ρ t - ρ t') = p ^ 2 := (Real.sq_sqrt (nx_normHsSq_nonneg _ _)).symm
  have hq2 : normL2Sq (ρ'' t - ρ'' t') = q ^ 2 := (Real.sq_sqrt (nx_normL2Sq_nonneg _)).symm
  set y := (1 + normH12Sq Ψ) ^ 2 with hyd
  have hy : 1 ≤ y := by nlinarith
  have h3 : 3 * (2 * (1 + (D : ℝ) ^ 2) * (C₄ * p ^ 2) * (K * y)) = E * p ^ 2 * y := by
    rw [hE]; ring
  rw [hp2] at h1 hblb
  rw [hq2] at hsum
  have hW2 : normL2Sq (kAct (ρ t) (V - V')) ≤ q ^ 2 + p ^ 2 + E * p ^ 2 * y := by linarith
  have hpq : p ^ 2 + q ^ 2 ≤ (p + q) ^ 2 := by nlinarith [mul_nonneg hp hq]
  have key : q ^ 2 + p ^ 2 + E * p ^ 2 * y ≤ (1 + E) * ((p + q) * (1 + normH12Sq Ψ)) ^ 2 := by
    have e : ((p + q) * (1 + normH12Sq Ψ)) ^ 2 = (p + q) ^ 2 * y := by rw [hyd]; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hy (add_nonneg (sq_nonneg p) (sq_nonneg q)),
      mul_le_mul_of_nonneg_right hpq (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + E)
        (by linarith : (0 : ℝ) ≤ y)), mul_nonneg hE0 (mul_nonneg (sq_nonneg q)
        (by linarith : (0 : ℝ) ≤ y))]
  have hfin : normHsSq 2 (V - V') ≤ C₀ * (1 + E) * ((p + q) * (1 + normH12Sq Ψ)) ^ 2 := by
    calc normHsSq 2 (V - V') ≤ C₀ * normL2Sq (kAct (ρ t) (V - V')) := hKle
      _ ≤ C₀ * ((1 + E) * ((p + q) * (1 + normH12Sq Ψ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (hW2.trans key) hC₀
      _ = _ := by ring
  calc √(normHsSq 2 (V - V')) ≤ √(C₀ * (1 + E) * ((p + q) * (1 + normH12Sq Ψ)) ^ 2) :=
        Real.sqrt_le_sqrt hfin
    _ = √(C₀ * (1 + E)) * ((p + q) * (1 + normH12Sq Ψ)) := by
        rw [Real.sqrt_mul (mul_nonneg hC₀ (by linarith)),
          Real.sqrt_sq (mul_nonneg (by linarith) (by linarith))]
    _ = √(C₀ * (1 + E)) * (p + q) * (1 + normH12Sq Ψ) := by ring

/-! ## Lemmas 3.10–3.13: the equation (2.8) and density-reproducing states -/

/-- **Lemma 3.10 (paper l.1139–1145), literal form.** Let `V_ee, Ψ₀, ρ, T` be as in Theorem 2.6 and
let `Ψ ∈ C⁰([0,T']; H²) ∩ L^∞([0,T']; H¹₂) ∩ C¹([0,T']; L²)` be a solution to (2.8). Then
`ρ_Ψ = ρ`. In particular `U_Ψ = V_Ψ`, and thus `Ψ` is a solution to (2.6) as well.

Encoding: the class is `InClass Ψ T'`; "solution to (2.8)" is `IsSolution` with the potential
`U_Ψ = nlsPot V ρ' Ψ`, where `V(t) = V_{Ψ(t)}(t)` is pinned down by `IsVPsi` at every `t` (unique by
`paper_VPsi_wellDefined`). Unlike `IsNLS`, no reality and no `L^∞H²` bound of `V` is assumed (they
follow, the latter from (3.2)). `T'` is any time in `(0,T]` (the paper's `T'` of Lemma 3.7 is one
of them). "Solution to (2.6)" is `IsSolution` with `V` itself (the class is a hypothesis already).
(statement pending approval) -/
theorem paper_lemma_3_10 (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {T' : ℝ} (hT' : T' ∈ Ioc 0 T)
    {Ψ : ℝ → Wf N D} {V : ℝ → Fn D} (hΨ : InClass Ψ T')
    (hV : ∀ t ∈ Icc 0 T', IsVPsi Vee ρ ρ'' t (Ψ t) (V t))
    (hsol : IsSolution Vee (nlsPot V ρ' Ψ) Ψ₀ T' Ψ) :
    (∀ t ∈ Icc 0 T', density (Ψ t) = ρ t) ∧ (∀ t ∈ Icc 0 T', nlsPot V ρ' Ψ t = V t) ∧
      IsSolution Vee V Ψ₀ T' Ψ := by
  have hN := paper_aux_isNLS hD hVee hdata hT' hΨ hV hsol
  exact ⟨density_eq_of_isNLS hD hVee hdata hT' hN, nlsPot_eq hD hVee hdata hT' hN,
    (isNLSV_of_isNLS hD hVee hdata hT' hN).1.2.2.2⟩

/-- **Lemma 3.11 (paper l.1189–1191), literal form.** Let `V_ee, Ψ₀, ρ, T` be as in Theorem 2.6 and
let `Ψ, Ψ̃ ∈ C⁰([0,T']; H²) ∩ L^∞([0,T']; H¹₂) ∩ C¹([0,T']; L²)` be solutions to (2.8). Then
`Ψ = Ψ̃` (on `[0,T']`).

Encoding as in `paper_lemma_3_10`; `Ψ̃` is `Φ`, with `W(t) = V_{Φ(t)}(t)`. Unlike `eq_of_isNLSV`,
the hypotheses are about (2.8), not (2.6), and do not include `ρ_Ψ = ρ_Φ = ρ`.
(statement pending approval) -/
theorem paper_lemma_3_11 (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {T' : ℝ} (hT' : T' ∈ Ioc 0 T)
    {Ψ Φ : ℝ → Wf N D} {V W : ℝ → Fn D} (hΨ : InClass Ψ T')
    (hV : ∀ t ∈ Icc 0 T', IsVPsi Vee ρ ρ'' t (Ψ t) (V t))
    (hsol : IsSolution Vee (nlsPot V ρ' Ψ) Ψ₀ T' Ψ) (hΦ : InClass Φ T')
    (hW : ∀ t ∈ Icc 0 T', IsVPsi Vee ρ ρ'' t (Φ t) (W t))
    (hsolΦ : IsSolution Vee (nlsPot W ρ' Φ) Ψ₀ T' Φ) :
    ∀ t ∈ Icc 0 T', Ψ t = Φ t := by
  have hN := paper_aux_isNLS hD hVee hdata hT' hΨ hV hsol
  have hN' := paper_aux_isNLS hD hVee hdata hT' hΦ hW hsolΦ
  exact eq_of_isNLSV hD hVee hdata hT' (isNLSV_of_isNLS hD hVee hdata hT' hN).1
    (isNLSV_of_isNLS hD hVee hdata hT' hN').1
    (fun t ht => ⟨density_eq_of_isNLS hD hVee hdata hT' hN t ht,
      density_eq_of_isNLS hD hVee hdata hT' hN' t ht⟩)

/-- **Lemma 3.12 (paper l.1267–1273), literal form.** Let `V_ee, Ψ₀, ρ, T` be as in Theorem 2.6,
let `V ∈ L^∞([0,T']; H²)`, and let `Ψ ∈ C⁰([0,T']; H²) ∩ C¹([0,T']; L²)` be a solution to (2.1)
`i∂ₜΨ = H_V Ψ` with `Ψ(0) = Ψ₀`. Assume that `ρ_Ψ = ρ`. Then `Ψ ∈ C⁰([0,T']; H¹₂)`.

Encoding: `L^∞([0,T']; H²)` is `BddHs 2 V T'` (bounded in `H²` at every `t`); the solution is
`IsSolution`. `V(t)` is real-valued (`hreal`): this is the paper's assumption (D33(b)). The lemma
does not repeat it, but the potentials are real (Theorem 2.6, l.417; Sec. 3, l.733, 855, 947, 978),
its proof uses Lemma 3.8, stated for real-valued `V` (l.855; used at l.1279–1283), and the
existing `DensityData.regularity` assumes it.
Lean allows both statistics (`fermionic : Bool`); the paper's Lemma 3.8 is stated on `L²_a`, which
is consistent with Theorem 2.6. `T'` is any time in `(0,T]`. (statement pending approval) -/
theorem paper_lemma_3_12 (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {T' : ℝ} (hT' : T' ∈ Ioc 0 T)
    {V : ℝ → Fn D} {Ψ : ℝ → Wf N D} (hV : BddHs 2 V T') (hreal : ∀ t ∈ Icc 0 T', IsReal (V t))
    (hsol : IsSolution Vee V Ψ₀ T' Ψ) (hdens : ∀ t ∈ Icc 0 T', density (Ψ t) = ρ t) :
    ContH12 Ψ T' := by
  exact hdata.regularity hD hVee T' hT' V Ψ hV hreal hsol hdens

/-- **Lemma 3.13 (paper l.1293–1297), literal form.** Let `Ψ_∞` denote the limiting solution to
(2.8) constructed in Lemma 3.9. Then `Ψ_∞ ∈ C⁰([0,T']; H¹₂)` and `V_{Ψ_∞} ∈ C⁰([0,T']; H²)`.

Encoding: Lean cannot name the particular limit of Lemma 3.9 (it lives inside the existential of
`DensityData.nls_exists`). The statement says: there are `T' ∈ (0,T]` and a class solution
`Ψ` of (2.8) on `[0,T']` (encoded as in `paper_lemma_3_10`, with `V(t) = V_{Ψ(t)}(t)`) which is
*the* class solution on `[0,T']` (every other one coincides with it), and this `Ψ` is in
`C⁰([0,T']; H¹₂)` with `V ∈ C⁰([0,T']; H²)`. The uniqueness clause identifies `Ψ` with the paper's
`Ψ_∞`, which is a class solution of (2.8) on `[0,T']` (Lemma 3.9); the clause follows from
`paper_lemma_3_11`, and `∃ T'` stands for the `T'` of Lemmas 3.7 and 3.9. The stronger statement
for every class solution is `isNLSV_of_isNLS`. (statement pending approval) -/
theorem paper_lemma_3_13 (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∃ T' ∈ Ioc 0 T, ∃ (Ψ : ℝ → Wf N D) (V : ℝ → Fn D),
      (InClass Ψ T' ∧ (∀ t ∈ Icc 0 T', IsVPsi Vee ρ ρ'' t (Ψ t) (V t)) ∧
        IsSolution Vee (nlsPot V ρ' Ψ) Ψ₀ T' Ψ) ∧
      (∀ (Φ : ℝ → Wf N D) (W : ℝ → Fn D), InClass Φ T' →
        (∀ t ∈ Icc 0 T', IsVPsi Vee ρ ρ'' t (Φ t) (W t)) →
        IsSolution Vee (nlsPot W ρ' Φ) Ψ₀ T' Φ → ∀ t ∈ Icc 0 T', Φ t = Ψ t) ∧
      ContH12 Ψ T' ∧ ContHs 2 V T' := by
  obtain ⟨T', hT', Ψ, V, hN⟩ := hdata.nls_exists hD hVee
  have h := isNLSV_of_isNLS hD hVee hdata hT' hN
  have hV : ∀ t ∈ Icc 0 T', IsVPsi Vee ρ ρ'' t (Ψ t) (V t) := fun t ht => (hN.2.2.1 t ht).2
  exact ⟨T', hT', Ψ, V, ⟨hN.1, hV, hN.2.2.2⟩,
    fun Φ W hΦ hW hsolΦ t ht =>
      paper_lemma_3_11 hD hVee hdata hT' hΦ hW hsolΦ hN.1 hV hN.2.2.2 t ht, h.2.1, h.2.2⟩

end Data

end DFT.Continuum.Torus.TimeDependent.Density
