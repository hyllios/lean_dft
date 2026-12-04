/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Basic.NonlinearPotential
import ForMathlib.Analysis.Normed.WeightedCompact
import ForMathlib.Analysis.Fourier.TorusSobolevBounds

/-!
# Compactness on the torus: Rellich and the Arzelà–Ascoli step of Lemma 3.9

Instances of the weighted-`ℓ²` compactness results of `ForMathlib.Analysis.Normed.WeightedCompact`
for the Sobolev classes of `DFT.Continuum.Torus.TimeDependent.Density.Momentum.Basic.Defs` (arXiv:2611.22942).

The sublevel sets `{m | |k|² ≤ C}` and `{p⃗ | |p⃗|² ≤ C}` are finite (every coordinate is a bounded
integer), so the Sobolev weights satisfy the hypothesis "`w'/w → ∞`" of the abstract results.

## How this is used in Lemma 3.9

Lemma 3.9 of the paper ("convergence of the regularized sequence") starts as follows: the
regularized solutions `Ψ_L` are bounded in `C⁰([0,T']; H² ∩ H¹₂)` and equicontinuous in
`C⁰([0,T']; L²)` (a uniform bound on `∂ₜΨ_L` in `L²` gives `‖Ψ_L(t) - Ψ_L(s)‖²_{L²} ≤ K|t - s|²`);
by Arzelà–Ascoli a subsequence converges uniformly in `L²`, the limit lies in
`L^∞([0,T']; H² ∩ H¹₂)` by lower semicontinuity, and by interpolation the convergence holds in
`C⁰([0,T']; H¹₁)`. `lemma39_compactness` is exactly this step, in momentum space, with the
`H¹₁` norm in the equivalent form `normH11Sq`. It is used in the proof of Lemma 3.9,
`DensityData.nls_exists` (`Momentum/Existence/Solution.lean`). The energy bounds, passage to the
limit and `H²` continuity are in `Momentum/Existence/`.

## Main results

* `finite_kSqN_le`: finiteness of the sublevel sets of `|p⃗|²` (for `|k|²`: `finite_kSq_le`, in
  `ForMathlib/Analysis/Fourier/TorusSobolevBounds.lean`).
* `rellich_Hs`, `rellich_HsN`: a bounded sequence in `H^{s'}` has a subsequence converging in
  `H^s`, `s < s'` (one-body and `N`-body).
* `lemma39_compactness`: curves bounded in `H²` and `H¹₂` and uniformly `L²`-Lipschitz on `[0,T]`
  have a subsequence converging uniformly on `[0,T]` in `H¹₁` to a curve continuous in `H¹₁`,
  bounded in `H²` and `H¹₂` (with the same bounds) and with the same `L²` modulus.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Filter Set Topology

variable {D N : ℕ}

/-- The `H¹₁` norm (squared), in the equivalent form `∑ (1 + |P|²)(1 + |p⃗|²) |Ψ̂(p⃗)|²`
(Definition 2.5: the `H¹_s` norm is equivalent to `‖(1 + |𝒫|^s) ·‖_{H¹}`). -/
noncomputable def normH11Sq (Ψ : Wf N D) : ℝ :=
  ∑' pv, (1 + kSq (totalMom pv)) * (1 + kSqN pv) * ‖Ψ pv‖ ^ 2

/-- Finitely many `N`-body momenta have `|p⃗|² ≤ C`. -/
theorem finite_kSqN_le (C : ℝ) : {pv : Fin N → Mom D | kSqN pv ≤ C}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin N => {m : Mom D | kSq m ≤ C})
    fun _ => finite_kSq_le C).subset ?_
  intro pv hpv j _
  exact (kSq_le_kSqN pv j).trans hpv

/-- If `1 + b^{s'} ≤ R (1 + b^s)` with `s < s'` and `b ≥ 0`, then `b ≤ max 1 (2R)`. -/
private theorem le_of_one_add_pow_le {b R : ℝ} {s s' : ℕ} (hss : s < s') (hb : 0 ≤ b)
    (h : 1 + b ^ s' ≤ R * (1 + b ^ s)) : b ≤ max 1 (2 * R) := by
  rcases le_or_gt b 1 with h1 | h1
  · exact h1.trans (le_max_left _ _)
  refine le_max_of_le_right ?_
  have hbs : 1 ≤ b ^ s := one_le_pow₀ h1.le
  have hpow : b * b ^ s ≤ b ^ s' := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ h1.le hss
  have hR : 0 < R := by
    by_contra hR
    have : R * (1 + b ^ s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hR) (by positivity)
    linarith [pow_nonneg hb s']
  have : b * b ^ s < 2 * R * b ^ s := by nlinarith
  exact (lt_of_mul_lt_mul_right this (by positivity)).le

/-- If `(1 + b²) + (1 + a²)(1 + b) ≤ R (1 + a)(1 + b)` with `a, b ≥ 0`, then
`b ≤ R (R + 2) + 1`. -/
private theorem le_of_weight_le {a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (1 + b ^ 2) + (1 + a ^ 2) * (1 + b) ≤ R * ((1 + a) * (1 + b))) :
    b ≤ R * (R + 2) + 1 := by
  have h1 : (1 + a ^ 2) * (1 + b) ≤ R * (1 + a) * (1 + b) := by nlinarith [sq_nonneg b]
  have h2 : 1 + a ^ 2 ≤ R * (1 + a) := le_of_mul_le_mul_right h1 (by linarith)
  have hR : 0 < R := by
    by_contra hR
    have : R * (1 + a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hR) (by linarith)
    nlinarith [sq_nonneg a]
  have ha' : a ≤ R + 1 := by
    by_contra hc
    have hc' : R + 1 < a := not_le.1 hc
    have := mul_lt_mul_of_pos_right hc' (by linarith : 0 < a)
    nlinarith
  have h3 : 1 + b ^ 2 ≤ R * (R + 2) * (1 + b) := by
    have h4 : R * ((1 + a) * (1 + b)) ≤ R * (R + 2) * (1 + b) := by
      have := mul_le_mul_of_nonneg_left (by linarith : 1 + a ≤ R + 2)
        (by positivity : 0 ≤ R * (1 + b))
      linarith [this]
    nlinarith [sq_nonneg a]
  by_contra hc
  have hc' : R * (R + 2) + 1 < b := not_le.1 hc
  have hC : 0 < R * (R + 2) := mul_pos hR (by linarith)
  have := mul_lt_mul_of_pos_right hc' (by linarith : 0 < b)
  nlinarith

/-- **Rellich** on the torus: a sequence bounded in `H^{s'}` has a subsequence converging in
`H^s`, `s < s'`, to a limit with the same `H^{s'}` bound. -/
theorem rellich_Hs {s s' : ℕ} (hss : s < s') {B : ℝ} {f : ℕ → Fn D}
    (hf : ∀ n, MemHs s' (f n) ∧ normHsSq s' (f n) ≤ B) :
    ∃ (φ : ℕ → ℕ) (g : Fn D), StrictMono φ ∧ MemHs s' g ∧ normHsSq s' g ≤ B ∧
      Tendsto (fun n => normHsSq s (f (φ n) - g)) atTop (𝓝 0) := by
  obtain ⟨φ, g, hφ, -, ⟨hgs, hgb⟩, hconv⟩ := ForMathlib.exists_subseq_tendsto_weighted
    (w := fun m : Mom D => 1 + kSq m ^ s) (w' := fun m => 1 + kSq m ^ s')
    (fun m => add_nonneg zero_le_one (pow_nonneg (kSq_nonneg m) s))
    (fun m => add_pos_of_pos_of_nonneg one_pos (pow_nonneg (kSq_nonneg m) s'))
    (fun R => (finite_kSq_le (max 1 (2 * R))).subset
      fun m hm => le_of_one_add_pow_le hss (kSq_nonneg m) hm) hf
  exact ⟨φ, g, hφ, hgs, hgb, hconv⟩

/-- **Rellich** on `Λ^N`: a sequence bounded in `H^{s'}(Λ^N)` has a subsequence converging in
`H^s(Λ^N)`, `s < s'`, to a limit with the same `H^{s'}` bound. -/
theorem rellich_HsN {s s' : ℕ} (hss : s < s') {B : ℝ} {Ψ : ℕ → Wf N D}
    (hΨ : ∀ n, MemHsN s' (Ψ n) ∧ normHsSqN s' (Ψ n) ≤ B) :
    ∃ (φ : ℕ → ℕ) (Φ : Wf N D), StrictMono φ ∧ MemHsN s' Φ ∧ normHsSqN s' Φ ≤ B ∧
      Tendsto (fun n => normHsSqN s (Ψ (φ n) - Φ)) atTop (𝓝 0) := by
  obtain ⟨φ, g, hφ, -, ⟨hgs, hgb⟩, hconv⟩ := ForMathlib.exists_subseq_tendsto_weighted
    (w := fun pv : Fin N → Mom D => 1 + kSqN pv ^ s) (w' := fun pv => 1 + kSqN pv ^ s')
    (fun pv => add_nonneg zero_le_one (pow_nonneg (kSqN_nonneg pv) s))
    (fun pv => add_pos_of_pos_of_nonneg one_pos (pow_nonneg (kSqN_nonneg pv) s'))
    (fun R => (finite_kSqN_le (max 1 (2 * R))).subset
      fun pv hpv => le_of_one_add_pow_le hss (kSqN_nonneg pv) hpv) hΨ
  exact ⟨φ, g, hφ, hgs, hgb, hconv⟩

/-- **The compactness step of Lemma 3.9.** Curves `Ψₙ` with `‖Ψₙ(t)‖²_{H²} ≤ B`,
`‖Ψₙ(t)‖²_{H¹₂} ≤ B` and `‖Ψₙ(t) - Ψₙ(s)‖²_{L²} ≤ K |t - s|²` on `[0,T]` have a subsequence
`Ψ ∘ φ` and a limit `Ψlim` such that: `Ψ (φ n) t → Ψlim t` coefficientwise; `Ψlim(t)` satisfies
the same `H²`, `H¹₂` bounds and the same `L²` modulus; `Ψ ∘ φ → Ψlim` uniformly on `[0,T]` in
`H¹₁`; and `Ψlim` is continuous on `[0,T]` in `H¹₁`. -/
theorem lemma39_compactness {T B K : ℝ} {Ψ : ℕ → ℝ → Wf N D}
    (hH2 : ∀ n, ∀ t ∈ Icc 0 T, MemHsN 2 (Ψ n t) ∧ normHsSqN 2 (Ψ n t) ≤ B)
    (hH12 : ∀ n, ∀ t ∈ Icc 0 T, MemH12 (Ψ n t) ∧ normH12Sq (Ψ n t) ≤ B)
    (hLip : ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      normL2SqN (Ψ n t - Ψ n s) ≤ K * |t - s| ^ 2) :
    ∃ (φ : ℕ → ℕ) (Ψlim : ℝ → Wf N D), StrictMono φ ∧
      (∀ t ∈ Icc 0 T, ∀ pv, Tendsto (fun n => Ψ (φ n) t pv) atTop (𝓝 (Ψlim t pv))) ∧
      (∀ t ∈ Icc 0 T, MemHsN 2 (Ψlim t) ∧ normHsSqN 2 (Ψlim t) ≤ B) ∧
      (∀ t ∈ Icc 0 T, MemH12 (Ψlim t) ∧ normH12Sq (Ψlim t) ≤ B) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, normL2SqN (Ψlim t - Ψlim s) ≤ K * |t - s| ^ 2) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, normH11Sq (Ψ (φ n) t - Ψlim t) < ε) ∧
      (∀ t ∈ Icc 0 T, Tendsto (fun s => normH11Sq (Ψlim s - Ψlim t)) (𝓝[Icc 0 T] t) (𝓝 0)) := by
  have ha : ∀ pv : Fin N → Mom D, 0 ≤ kSq (totalMom pv) := fun pv => kSq_nonneg _
  have hb : ∀ pv : Fin N → Mom D, 0 ≤ kSqN pv := kSqN_nonneg
  -- the `L²` norms are finite
  have hL2 : ∀ n, ∀ t ∈ Icc 0 T, Summable fun pv => (1 : ℝ) * ‖Ψ n t pv‖ ^ 2 := fun n t ht =>
    Summable.of_nonneg_of_le (fun _ => mul_nonneg zero_le_one (sq_nonneg _))
      (fun pv => mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (kSqN pv)]) (sq_nonneg _))
      (hH2 n t ht).1
  -- the `H² ∩ H¹₂` weight
  have hB : ∀ n, ∀ t ∈ Icc 0 T,
      (Summable fun pv => ((1 + kSqN pv ^ 2) + (1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv))
        * ‖Ψ n t pv‖ ^ 2) ∧
      ∑' pv, ((1 + kSqN pv ^ 2) + (1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv))
        * ‖Ψ n t pv‖ ^ 2 ≤ 2 * B := by
    intro n t ht
    obtain ⟨h2, hb2⟩ := hH2 n t ht
    obtain ⟨h12, hb12⟩ := hH12 n t ht
    have hfun : (fun pv => ((1 + kSqN pv ^ 2) + (1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv))
        * ‖Ψ n t pv‖ ^ 2) = fun pv => (1 + kSqN pv ^ 2) * ‖Ψ n t pv‖ ^ 2
          + (1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv) * ‖Ψ n t pv‖ ^ 2 := by
      funext pv
      ring
    rw [hfun]
    refine ⟨h2.add h12, ?_⟩
    rw [h2.tsum_add h12]
    exact (add_le_add hb2 hb12).trans_eq (two_mul B).symm
  have hLip' : ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ∑' pv, (1 : ℝ) * ‖(Ψ n t - Ψ n s) pv‖ ^ 2 ≤ |K| * T * |t - s| := by
    intro n s hs t ht
    have hts : |t - s| ≤ T := abs_le.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
    simp only [one_mul]
    calc normL2SqN (Ψ n t - Ψ n s) ≤ K * |t - s| ^ 2 := hLip n s hs t ht
      _ ≤ |K| * |t - s| ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg _)
      _ = |K| * |t - s| * |t - s| := by ring
      _ ≤ |K| * T * |t - s| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hts (abs_nonneg K))
            (abs_nonneg _)
  obtain ⟨φ, U, hφ, hlim, -, hunif, hcont⟩ := ForMathlib.exists_subseq_tendstoUniformlyOn_weighted
    (w₀ := fun _ => (1 : ℝ))
    (w := fun pv : Fin N → Mom D => (1 + kSq (totalMom pv)) * (1 + kSqN pv))
    (w' := fun pv => (1 + kSqN pv ^ 2) + (1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv))
    (fun _ => one_pos)
    (fun pv => by nlinarith [sq_nonneg (kSqN pv), mul_nonneg (add_nonneg zero_le_one
      (sq_nonneg (kSq (totalMom pv)))) (add_nonneg zero_le_one (hb pv))])
    (fun pv => mul_nonneg (add_nonneg zero_le_one (ha pv)) (add_nonneg zero_le_one (hb pv)))
    (fun R => (finite_kSqN_le (R * (R + 2) + 1)).subset
      fun pv hpv => le_of_weight_le (ha pv) (hb pv) hpv)
    hB hLip'
  refine ⟨φ, U, hφ, hlim, fun t ht => ?_, fun t ht => ?_, fun s hs t ht => ?_, hunif, hcont⟩
  · exact ForMathlib.summable_and_tsum_le_of_tendsto (w := fun pv => 1 + kSqN pv ^ 2)
      (fun pv => add_nonneg zero_le_one (sq_nonneg _)) (hlim t ht)
      (Eventually.of_forall fun n => hH2 (φ n) t ht)
  · exact ForMathlib.summable_and_tsum_le_of_tendsto
      (w := fun pv => (1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv))
      (fun pv => mul_nonneg (add_nonneg zero_le_one (sq_nonneg _)) (add_nonneg zero_le_one (hb pv)))
      (hlim t ht) (Eventually.of_forall fun n => hH12 (φ n) t ht)
  · have h := ForMathlib.summable_and_tsum_le_of_tendsto (w := fun _ => (1 : ℝ))
      (f := fun n => Ψ (φ n) t - Ψ (φ n) s) (fun _ => zero_le_one)
      (fun pv => (hlim t ht pv).sub (hlim s hs pv))
      (Eventually.of_forall fun n =>
        ⟨(ForMathlib.summable_and_tsum_sub_le (fun _ => zero_le_one) (hL2 (φ n) t ht)
          (hL2 (φ n) s hs)).1, by
            simp only [one_mul]; exact hLip (φ n) s hs t ht⟩)
    simp only [one_mul] at h
    exact h.2

end DFT.Continuum.Torus.TimeDependent.Density
