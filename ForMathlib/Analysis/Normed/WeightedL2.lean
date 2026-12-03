/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import ForMathlib.Analysis.Normed.NonnegSeries
import ForMathlib.Analysis.SpecialFunctions.Inequalities

/-!
# Weighted `ℓ²` series

Facts about series `∑ w i ‖a i‖²` with a nonnegative weight, used in the momentum-space proof of
Theorem 2.6 of arXiv:2611.22942 (`DFT/Continuum/Torus/TimeDependent/Density`), from where they were moved; the
names keep the namespace `DFT.Continuum.Torus.TDDFT` until upstreamed. They complement
`ForMathlib/Analysis/Normed/NonnegSeries.lean` and `WeightedCompact.lean`.

## Main results

* `vo_cs`: weighted Cauchy–Schwarz `|∑ conj u v| ≤ (∑ w |u|²)^{1/2} (∑ w⁻¹ |v|²)^{1/2}`.
* `nx_weighted_three`: `‖a - b - c‖² ≤ 3 (‖a‖² + ‖b‖² + ‖c‖²)` in weighted `ℓ²`.
* `rg_sq_diff`: the difference of two weighted norms; `rg_radon_riesz`: coordinatewise
  convergence plus convergence of the norms gives norm convergence.
* `ne_norm_dtsum_le`, `ne_sum_le_of_le`: comparison of (double) series.
-/

namespace DFT.Continuum.Torus.TDDFT

variable {D N : ℕ}

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- Weighted `ℓ²` is closed under subtraction. -/
theorem summable_weighted_sub {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {a b : ι → ℂ}
    (ha : Summable fun i => w i * ‖a i‖ ^ 2) (hb : Summable fun i => w i * ‖b i‖ ^ 2) :
    Summable fun i => w i * ‖(a - b) i‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (sq_nonneg _))
    (fun i => by
      have h := norm_sub_sq_le (a i) (b i)
      have := hw i
      simp only [Pi.sub_apply]
      nlinarith)
    ((ha.mul_left 2).add (hb.mul_left 2))

/-- Weighted `ℓ²` is closed under addition. -/
theorem summable_weighted_add {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {a b : ι → ℂ}
    (ha : Summable fun i => w i * ‖a i‖ ^ 2) (hb : Summable fun i => w i * ‖b i‖ ^ 2) :
    Summable fun i => w i * ‖(a + b) i‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (sq_nonneg _))
    (fun i => by
      have h := norm_add_sq_le (a i) (b i)
      have := hw i
      simp only [Pi.add_apply]
      nlinarith)
    ((ha.mul_left 2).add (hb.mul_left 2))

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- A double series bounded termwise by a summable nonnegative double series. -/
theorem ne_norm_dtsum_le {α β : Type*} {G : α → β → ℂ} {M : α → β → ℝ}
    (hGM : ∀ p q, ‖G p q‖ ≤ M p q) (hMp : ∀ p, Summable (M p))
    (hM : Summable fun p => ∑' q, M p q) :
    ‖∑' p, ∑' q, G p q‖ ≤ ∑' p, ∑' q, M p q := by
  have hGp : ∀ p, Summable fun q => ‖G p q‖ := fun p =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hGM p) (hMp p)
  have hin : ∀ p, ‖∑' q, G p q‖ ≤ ∑' q, M p q := fun p =>
    (norm_tsum_le_tsum_norm (hGp p)).trans (Summable.tsum_le_tsum (hGM p) (hGp p) (hMp p))
  have hout : Summable fun p => ‖∑' q, G p q‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hin hM
  exact (norm_tsum_le_tsum_norm hout).trans (Summable.tsum_le_tsum hin hout hM)

theorem ne_sum_le_of_le {ι : Type*} {F G : ι → ℝ} {c : ℝ} (hF0 : ∀ i, 0 ≤ F i)
    (hle : ∀ i, F i ≤ c * G i) (hG : Summable G) : Summable F ∧ ∑' i, F i ≤ c * ∑' i, G i := by
  have hs := Summable.of_nonneg_of_le hF0 hle (hG.mul_left c)
  refine ⟨hs, (Summable.tsum_le_tsum hle hs (hG.mul_left c)).trans_eq ?_⟩
  rw [tsum_mul_left]

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- Three-term bound in weighted `ℓ²`: `‖a - b - c‖² ≤ 3 (‖a‖² + ‖b‖² + ‖c‖²)`. -/
theorem nx_weighted_three {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {a b c : ι → ℂ}
    (ha : Summable fun i => w i * ‖a i‖ ^ 2) (hb : Summable fun i => w i * ‖b i‖ ^ 2)
    (hc : Summable fun i => w i * ‖c i‖ ^ 2) :
    Summable (fun i => w i * ‖(a - b - c) i‖ ^ 2) ∧
      ∑' i, w i * ‖(a - b - c) i‖ ^ 2
        ≤ 3 * (∑' i, w i * ‖a i‖ ^ 2 + ∑' i, w i * ‖b i‖ ^ 2 + ∑' i, w i * ‖c i‖ ^ 2) := by
  have hle : ∀ i, w i * ‖(a - b - c) i‖ ^ 2
      ≤ 3 * (w i * ‖a i‖ ^ 2) + 3 * (w i * ‖b i‖ ^ 2) + 3 * (w i * ‖c i‖ ^ 2) := by
    intro i
    have h1 := norm_sub_le (a i - b i) (c i)
    have h2 := norm_sub_le (a i) (b i)
    have h3 : ‖(a - b - c) i‖ ^ 2 ≤ 3 * ‖a i‖ ^ 2 + 3 * ‖b i‖ ^ 2 + 3 * ‖c i‖ ^ 2 := by
      simp only [Pi.sub_apply]
      nlinarith [norm_nonneg (a i - b i - c i), norm_nonneg (a i), norm_nonneg (b i),
        norm_nonneg (c i), sq_nonneg (‖a i‖ - ‖b i‖), sq_nonneg (‖a i‖ - ‖c i‖),
        sq_nonneg (‖b i‖ - ‖c i‖)]
    have := hw i
    nlinarith
  have hs : Summable fun i =>
      3 * (w i * ‖a i‖ ^ 2) + 3 * (w i * ‖b i‖ ^ 2) + 3 * (w i * ‖c i‖ ^ 2) :=
    ((ha.mul_left 3).add (hb.mul_left 3)).add (hc.mul_left 3)
  have hS : Summable (fun i => w i * ‖(a - b - c) i‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (sq_nonneg _)) hle hs
  refine ⟨hS, (Summable.tsum_le_tsum hle hS hs).trans (le_of_eq ?_)⟩
  rw [((ha.mul_left 3).add (hb.mul_left 3)).tsum_add (hc.mul_left 3),
    (ha.mul_left 3).tsum_add (hb.mul_left 3), tsum_mul_left, tsum_mul_left, tsum_mul_left]
  ring

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- `ℓ²` from a weighted `ℓ²` bound with weight `≥ 1`. -/
theorem ne_summable_sq_of_weight {ι : Type*} {w g : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (h : Summable fun i => w i * g i ^ 2) : Summable fun i => g i ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => le_mul_of_one_le_left (sq_nonneg _) (hw i)) h

end

section

open scoped ComplexConjugate

/-- Multiplying a zero extension by a function. -/
theorem extend_zero_mul {α β : Type*} {g : α → β} (hg : Function.Injective g) (f : α → ℂ)
    (h : β → ℂ) :
    (fun b => Function.extend g f 0 b * h b) = Function.extend g (fun a => f a * h (g a)) 0 := by
  funext b
  by_cases hb : ∃ a, g a = b
  · obtain ⟨a, rfl⟩ := hb
    simp only [hg.extend_apply]
  · simp only [Function.extend_apply' _ _ _ hb, Pi.zero_apply, zero_mul]

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

section Weighted

variable {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
include hw

/-- `|∑ w |X|² - ∑ w |Y|²| ≤ (∑ w |X - Y|²)^{1/2} (2 ∑ w |X|² + 2 ∑ w |Y|²)^{1/2}`. -/
theorem rg_sq_diff {X Y : ι → ℂ} (hX : Summable fun i => w i * ‖X i‖ ^ 2)
    (hY : Summable fun i => w i * ‖Y i‖ ^ 2) :
    |∑' i, w i * ‖X i‖ ^ 2 - ∑' i, w i * ‖Y i‖ ^ 2|
      ≤ √(∑' i, w i * ‖(X - Y) i‖ ^ 2)
        * √(2 * ∑' i, w i * ‖X i‖ ^ 2 + 2 * ∑' i, w i * ‖Y i‖ ^ 2) := by
  have hD := summable_weighted_sub hw hX hY
  have hS := summable_weighted_add hw hX hY
  set f : ι → ℝ := fun i => √(w i) * ‖(X - Y) i‖
  set g : ι → ℝ := fun i => √(w i) * ‖(X + Y) i‖
  have hf2 : ∀ i, f i ^ 2 = w i * ‖(X - Y) i‖ ^ 2 := fun i => by
    simp only [f, mul_pow, Real.sq_sqrt (hw i)]
  have hg2 : ∀ i, g i ^ 2 = w i * ‖(X + Y) i‖ ^ 2 := fun i => by
    simp only [g, mul_pow, Real.sq_sqrt (hw i)]
  obtain ⟨hfg, hle⟩ := ForMathlib.summable_mul_and_tsum_mul_sq_le
    (fun i => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (fun i => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (hD.congr fun i => (hf2 i).symm) (hS.congr fun i => (hg2 i).symm)
  rw [tsum_congr hf2, tsum_congr hg2] at hle
  have hpt : ∀ i, |w i * ‖X i‖ ^ 2 - w i * ‖Y i‖ ^ 2| ≤ f i * g i := fun i => by
    have e : ‖X i‖ ^ 2 - ‖Y i‖ ^ 2 = (conj (X i - Y i) * (X i + Y i)).re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
      ring
    have h1 : |‖X i‖ ^ 2 - ‖Y i‖ ^ 2| ≤ ‖(X - Y) i‖ * ‖(X + Y) i‖ := by
      rw [e]
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, Complex.norm_conj]; rfl
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw i)]
    calc w i * |‖X i‖ ^ 2 - ‖Y i‖ ^ 2| ≤ w i * (‖(X - Y) i‖ * ‖(X + Y) i‖) :=
          mul_le_mul_of_nonneg_left h1 (hw i)
      _ = f i * g i := by
          simp only [f, g]
          have hs := Real.mul_self_sqrt (hw i)
          calc w i * (‖(X - Y) i‖ * ‖(X + Y) i‖)
              = (√(w i) * √(w i)) * (‖(X - Y) i‖ * ‖(X + Y) i‖) := by rw [hs]
            _ = _ := by ring
  have hdiff : ∑' i, w i * ‖X i‖ ^ 2 - ∑' i, w i * ‖Y i‖ ^ 2
      = ∑' i, (w i * ‖X i‖ ^ 2 - w i * ‖Y i‖ ^ 2) := (hX.tsum_sub hY).symm
  have hs1 : Summable fun i => |w i * ‖X i‖ ^ 2 - w i * ‖Y i‖ ^ 2| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hfg
  have hfg0 : 0 ≤ ∑' i, f i * g i := tsum_nonneg fun i => mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _)
      (norm_nonneg _))
  have hfgle : ∑' i, f i * g i ≤ √(∑' i, w i * ‖(X - Y) i‖ ^ 2) * √(∑' i, w i * ‖(X + Y) i‖ ^ 2)
      := by
    rw [← Real.sqrt_mul (tsum_nonneg fun i => mul_nonneg (hw i) (sq_nonneg _))]
    rw [← Real.sqrt_sq hfg0]
    exact Real.sqrt_le_sqrt hle
  have hSle : ∑' i, w i * ‖(X + Y) i‖ ^ 2 ≤ 2 * ∑' i, w i * ‖X i‖ ^ 2 + 2 * ∑' i, w i * ‖Y i‖ ^ 2
      := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hX.mul_left 2).tsum_add (hY.mul_left 2)]
    refine Summable.tsum_le_tsum (fun i => ?_) hS ((hX.mul_left 2).add (hY.mul_left 2))
    have := norm_add_sq_le (X i) (Y i)
    simp only [Pi.add_apply]
    nlinarith [hw i]
  rw [hdiff]
  calc _ ≤ ∑' i, |w i * ‖X i‖ ^ 2 - w i * ‖Y i‖ ^ 2| := by
        rw [← Real.norm_eq_abs]
        refine (norm_tsum_le_tsum_norm ?_).trans_eq rfl
        simpa [Real.norm_eq_abs] using hs1
    _ ≤ ∑' i, f i * g i := Summable.tsum_le_tsum hpt hs1 hfg
    _ ≤ _ := hfgle.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSle)
        (Real.sqrt_nonneg _))

/-- **Weak convergence plus convergence of norms gives norm convergence** (Radon–Riesz) in a
weighted `ℓ²`: if `x(s) → x₀` coefficientwise and `∑ w |x(s)|² → ∑ w |x₀|²`, then
`∑ w |x(s) - x₀|² → 0`. Proof: split off a finite set `S` carrying all but `ε/8` of
`∑ w |x₀|²`; on `S` the convergence is coefficientwise, off `S` both tails are small. -/
theorem rg_radon_riesz {F : Filter ℝ} {x : ℝ → ι → ℂ} {x₀ : ι → ℂ}
    (hx : ∀ᶠ s in F, Summable fun i => w i * ‖x s i‖ ^ 2)
    (hx₀ : Summable fun i => w i * ‖x₀ i‖ ^ 2)
    (hc : ∀ i, Tendsto (fun s => x s i) F (𝓝 (x₀ i)))
    (hn : Tendsto (fun s => ∑' i, w i * ‖x s i‖ ^ 2) F (𝓝 (∑' i, w i * ‖x₀ i‖ ^ 2))) :
    Tendsto (fun s => ∑' i, w i * ‖(x s - x₀) i‖ ^ 2) F (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set f : ι → ℝ := fun i => w i * ‖x₀ i‖ ^ 2 with hf
  obtain ⟨S, hS⟩ := ((tendsto_order.1 hx₀.hasSum).1 (∑' i, f i - ε / 8)
    (by linarith)).exists
  -- convergence on the finite set
  have hterm : ∀ i, Tendsto (fun s => w i * ‖(x s - x₀) i‖ ^ 2) F (𝓝 0) := fun i => by
    have h1 : Tendsto (fun s => x s i - x₀ i) F (𝓝 0) := by
      simpa using (hc i).sub_const (x₀ i)
    have h2 := (h1.norm.pow 2).const_mul (w i)
    simpa using h2
  have h1 : Tendsto (fun s => ∑ i ∈ S, w i * ‖(x s - x₀) i‖ ^ 2) F (𝓝 0) := by
    simpa using tendsto_finsetSum S fun i _ => hterm i
  have h2 : Tendsto (fun s => ∑ i ∈ S, w i * ‖x s i‖ ^ 2) F (𝓝 (∑ i ∈ S, f i)) :=
    tendsto_finsetSum S fun i _ => ((hc i).norm.pow 2).const_mul (w i)
  have h3 := hn.sub h2
  have ev1 := (tendsto_order.1 h1).2 (ε / 8) (by linarith)
  have ev2 := (tendsto_order.1 h3).2 (∑' i, f i - ∑ i ∈ S, f i + ε / 8) (by linarith)
  filter_upwards [hx, ev1, ev2] with s hs e1 e2
  have hD := summable_weighted_sub hw hs hx₀
  set g : ι → ℝ := fun i => 2 * (w i * ‖x s i‖ ^ 2) + 2 * f i - w i * ‖(x s - x₀) i‖ ^ 2
  have hg0 : ∀ i, 0 ≤ g i := fun i => by
    have := norm_sub_sq_le (x s i) (x₀ i)
    simp only [g, hf, Pi.sub_apply]
    nlinarith [hw i]
  have hgs : Summable g := ((hs.mul_left 2).add (hx₀.mul_left 2)).sub hD
  have hle := hgs.sum_le_tsum S (fun i _ => hg0 i)
  have e3 : ∑' i, g i = 2 * ∑' i, w i * ‖x s i‖ ^ 2 + 2 * ∑' i, f i
      - ∑' i, w i * ‖(x s - x₀) i‖ ^ 2 := by
    simp only [g]
    rw [((hs.mul_left 2).add (hx₀.mul_left 2)).tsum_sub hD,
      (hs.mul_left 2).tsum_add (hx₀.mul_left 2), tsum_mul_left, tsum_mul_left]
  have e4 : ∑ i ∈ S, g i = 2 * ∑ i ∈ S, w i * ‖x s i‖ ^ 2 + 2 * ∑ i ∈ S, f i
      - ∑ i ∈ S, w i * ‖(x s - x₀) i‖ ^ 2 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hA0 : 0 ≤ ∑' i, w i * ‖(x s - x₀) i‖ ^ 2 :=
    tsum_nonneg fun i => mul_nonneg (hw i) (sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hA0]
  rw [e3, e4] at hle
  linarith

end Weighted

end

section

open Filter Set Topology Complex
open scoped ComplexConjugate

/-- Weighted Cauchy–Schwarz: `|∑ conj u · v|² ≤ (∑ w |u|²)(∑ w⁻¹ |v|²)` for `w > 0`. -/
theorem vo_cs {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 < w i) {u v : ι → ℂ}
    (hu : Summable fun i => w i * ‖u i‖ ^ 2) (hv : Summable fun i => (w i)⁻¹ * ‖v i‖ ^ 2) :
    Summable (fun i => ‖conj (u i) * v i‖) ∧
      ‖∑' i, conj (u i) * v i‖ ^ 2 ≤ (∑' i, w i * ‖u i‖ ^ 2) * ∑' i, (w i)⁻¹ * ‖v i‖ ^ 2 := by
  have ha : ∀ i, (√(w i) * ‖u i‖) ^ 2 = w i * ‖u i‖ ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hw i).le]
  have hb : ∀ i, (√((w i)⁻¹) * ‖v i‖) ^ 2 = (w i)⁻¹ * ‖v i‖ ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (hw i).le)]
  have hab : ∀ i, √(w i) * ‖u i‖ * (√((w i)⁻¹) * ‖v i‖) = ‖conj (u i) * v i‖ := fun i => by
    rw [norm_mul, Complex.norm_conj]
    have : √(w i) * √((w i)⁻¹) = 1 := by
      rw [← Real.sqrt_mul (hw i).le, mul_inv_cancel₀ (hw i).ne', Real.sqrt_one]
    calc √(w i) * ‖u i‖ * (√((w i)⁻¹) * ‖v i‖) = (√(w i) * √((w i)⁻¹)) * (‖u i‖ * ‖v i‖) := by
          ring
      _ = _ := by rw [this, one_mul]
  have h := ForMathlib.summable_mul_and_tsum_mul_sq_le
    (f := fun i => √(w i) * ‖u i‖) (g := fun i => √((w i)⁻¹) * ‖v i‖)
    (fun i => by positivity) (fun i => by positivity) (by simpa only [ha] using hu)
    (by simpa only [hb] using hv)
  simp only [hab, ha, hb] at h
  refine ⟨h.1, ?_⟩
  calc ‖∑' i, conj (u i) * v i‖ ^ 2 ≤ (∑' i, ‖conj (u i) * v i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_tsum_le_tsum_norm h.1) 2
    _ ≤ _ := h.2

end

end DFT.Continuum.Torus.TDDFT
