/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TDDFT.KrhoUnique
import Mathlib.Algebra.Order.Chebyshev
import ForMathlib.Analysis.Fourier.TorusConvolution

/-!
# Lemma 3.2 of Lauritsen–Lewin–Oldenburg, estimates: the `H²` bound for `K_ρ` on mean-zero `H²`

For a density `ρ` with `Re ρ ≥ c > 0` everywhere and `∑_k (1 + |k|²) |ρ̂(k)| ≤ A`, every mean-zero
`V ∈ H²` satisfies `‖V‖²_{H²} ≤ C ‖K_ρ V‖²₂` with `C` depending only on `c`, `A` and `D`
(the a priori part of Lemma 3.2 of arXiv:2611.22942: `‖K_ρ^{-1}(1 - Δ)‖_{op,2} ≤ C`). Together
with the bound `‖K_σ V‖²₂ ≤ C (∑_k (1 + |k|²) |σ̂(k)|)² ‖V‖²_{H²}` this gives the Lipschitz
dependence of `K_ρ^{-1}` on `ρ` used in Lemma 3.5. For `D ≤ 3` the weighted `ℓ¹` norm of `ρ̂` is
controlled by `‖ρ‖_{H⁴}`.

The proof writes `K_ρ V = ρ (-ΔV) - ∇ρ · ∇V` in coefficients,
`(K_ρ V)^(n) = ∑_q ρ̂(q) |n-q|² V̂(n-q) + ∑ₐ ∑_q qₐ ρ̂(q) (n-q)ₐ V̂(n-q)`,
and uses coercivity (`kAct_coercive`) with Poincaré for `‖∇V‖`, the lower bound
`c ‖g‖₂ ≤ ‖ρ g‖₂` for the first term, and Young's inequality `‖ρ̂ ⋆ ĝ‖₂ ≤ ‖ρ̂‖₁ ‖ĝ‖₂` (`ke_young`,
with the convolution `keConv`, both in `ForMathlib/Analysis/Fourier/TorusConvolution.lean`) for the
second.

## Main definitions and results

* `ke_kAct_eq`: the splitting of `K_ρ V`.
* `ke_kAct_bound`: `‖K_σ V‖²₂ ≤ 2 (1 + D²) (∑ (1 + |k|²) |σ̂|)² ‖V‖²_{H²}`.
* `kAct_H2_estimate`: Lemma 3.2, the `H²` estimate.
* `ke_l1_le_H4`: `(∑ (1 + |k|²) |ρ̂|)² ≤ C ‖ρ‖²_{H⁴}` for `D ≤ 3`.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

namespace DFT.Continuum.Torus.TDDFT

open MeasureTheory UnitAddTorus ForMathlib Set Complex
open scoped ComplexConjugate

variable {D : ℕ}

/-! ## Cauchy–Schwarz and Young -/

/-! ## Splitting `K_ρ V` -/

/-- `|kₐ| ≤ 1 + |k|²`. -/
theorem ke_abs_kComp_le (m : Mom D) (a : Fin D) : |kComp m a| ≤ 1 + kSq m := by
  have h : kComp m a ^ 2 ≤ kSq m := by
    rw [← sum_kComp_sq]
    exact Finset.single_le_sum (f := fun b => kComp m b ^ 2) (fun b _ => sq_nonneg _)
      (Finset.mem_univ a)
  nlinarith [abs_nonneg (kComp m a), sq_abs (kComp m a)]

/-- `ρ̂` with `∑ (1 + |k|²) |ρ̂| < ∞` is summable. -/
theorem ke_summable_of_l1 {ρ : Fn D} (hρ : Summable fun m => (1 + kSq m) * ‖ρ m‖) :
    Summable ρ := by
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hρ)
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_bracket m)

/-- `kₐ ρ̂(k)` is summable, with `ℓ¹` norm at most `∑ (1 + |k|²) |ρ̂|`. -/
theorem ke_summable_kComp {ρ : Fn D} (hρ : Summable fun m => (1 + kSq m) * ‖ρ m‖)
    (a : Fin D) :
    Summable (fun m => (kComp m a : ℂ) * ρ m) ∧
      ∑' m, ‖(kComp m a : ℂ) * ρ m‖ ≤ ∑' m, (1 + kSq m) * ‖ρ m‖ := by
  have hle : ∀ m, ‖(kComp m a : ℂ) * ρ m‖ ≤ (1 + kSq m) * ‖ρ m‖ := fun m => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (ke_abs_kComp_le m a) (norm_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hρ
  exact ⟨Summable.of_norm hs, Summable.tsum_le_tsum hle hs hρ⟩

/-- The `ℓ¹` norm of `ρ̂` is at most `∑ (1 + |k|²) |ρ̂|`. -/
theorem ke_tsum_norm_le_l1 {ρ : Fn D} (hρ : Summable fun m => (1 + kSq m) * ‖ρ m‖) :
    ∑' m, ‖ρ m‖ ≤ ∑' m, (1 + kSq m) * ‖ρ m‖ :=
  Summable.tsum_le_tsum (fun m => le_mul_of_one_le_left (norm_nonneg _) (one_le_bracket m))
    (summable_norm_iff.mpr (ke_summable_of_l1 hρ)) hρ

/-- The coefficients `|k|² V̂(k)` of `-ΔV`. -/
noncomputable def keLap (V : Fn D) : Fn D := fun m => (kSq m : ℂ) * V m

/-- The coefficients `kₐ V̂(k)` (that is `-i ∂ₐ V`). -/
noncomputable def keGrad (a : Fin D) (V : Fn D) : Fn D := fun m => (kComp m a : ℂ) * V m

theorem ke_kComp_sq_le (m : Mom D) (a : Fin D) : kComp m a ^ 2 ≤ kSq m := by
  rw [← sum_kComp_sq]
  exact Finset.single_le_sum (f := fun b => kComp m b ^ 2) (fun b _ => sq_nonneg _)
    (Finset.mem_univ a)

theorem ke_norm_keLap_sq (V : Fn D) (m : Mom D) :
    ‖keLap V m‖ ^ 2 = kSq m ^ 2 * ‖V m‖ ^ 2 := by
  rw [keLap, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kSq_nonneg m), mul_pow]

theorem ke_norm_keGrad_sq_le (a : Fin D) (V : Fn D) (m : Mom D) :
    ‖keGrad a V m‖ ^ 2 ≤ kSq m * ‖V m‖ ^ 2 := by
  rw [keGrad, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right (ke_kComp_sq_le m a) (sq_nonneg _)

/-- `∑_k |k|² |V̂(k)|² ≤ ‖V‖²_{H²}`, with summability. -/
theorem ke_summable_kSq {V : Fn D} (hV : MemHs 2 V) :
    Summable (fun m => kSq m * ‖V m‖ ^ 2) ∧ ∑' m, kSq m * ‖V m‖ ^ 2 ≤ normHsSq 2 V := by
  have hle : ∀ m, kSq m * ‖V m‖ ^ 2 ≤ (1 + kSq m ^ 2) * ‖V m‖ ^ 2 := fun m => by
    have h2 : kSq m ≤ 1 + kSq m ^ 2 := by nlinarith [sq_nonneg (kSq m - 1)]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun m => mul_nonneg (kSq_nonneg m) (sq_nonneg _)) hle hV
  exact ⟨hs, Summable.tsum_le_tsum hle hs hV⟩

theorem ke_memL2_keLap {V : Fn D} (hV : MemHs 2 V) :
    MemL2 (keLap V) ∧ normL2Sq (keLap V) ≤ normHsSq 2 V := by
  have hle : ∀ m, ‖keLap V m‖ ^ 2 ≤ (1 + kSq m ^ 2) * ‖V m‖ ^ 2 := fun m => by
    rw [ke_norm_keLap_sq]; nlinarith [sq_nonneg ‖V m‖]
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hV
  exact ⟨hs, Summable.tsum_le_tsum hle hs hV⟩

theorem ke_memL2_keGrad {V : Fn D} (hV : MemHs 2 V) (a : Fin D) :
    MemL2 (keGrad a V) ∧ normL2Sq (keGrad a V) ≤ ∑' m, kSq m * ‖V m‖ ^ 2 := by
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (ke_norm_keGrad_sq_le a V)
    (ke_summable_kSq hV).1
  exact ⟨hs, Summable.tsum_le_tsum (ke_norm_keGrad_sq_le a V) hs (ke_summable_kSq hV).1⟩

/-- `K_ρ V = ρ̂ ⋆ (|k|² V̂) + ∑ₐ (kₐ ρ̂) ⋆ (kₐ V̂)`. -/
theorem ke_kAct_eq {ρ : Fn D} (hρ : Summable fun m => (1 + kSq m) * ‖ρ m‖) {V : Fn D}
    (hV : MemHs 2 V) (n : Mom D) :
    kAct ρ V n = keConv ρ (keLap V) n +
      ∑ a, keConv (fun m => (kComp m a : ℂ) * ρ m) (keGrad a V) n := by
  have hs0 := summable_mul_sub (ke_summable_of_l1 hρ) (ke_memL2_keLap hV).1 n
  have hsa := fun a => summable_mul_sub (ke_summable_kComp hρ a).1 (ke_memL2_keGrad hV a).1 n
  have hpt : ∀ q, (kDot n (n - q) : ℂ) * ρ q * V (n - q) =
      ρ q * keLap V (n - q) +
        ∑ a, (kComp q a : ℂ) * ρ q * keGrad a V (n - q) := by
    intro q
    have hk : kDot n (n - q) = kSq (n - q) + ∑ a, kComp q a * kComp (n - q) a := by
      rw [sum_kComp_mul]
      have := kSq_add q (n - q)
      simp only [add_sub_cancel] at this
      unfold kDot kSq at *
      simp only [Pi.sub_apply, Int.cast_sub, Finset.mul_sum] at *
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    simp only [keLap, keGrad, hk]
    push_cast
    simp only [add_mul, Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun b _ => ?_
      ring
  calc kAct ρ V n = ∑' q, (kDot n (n - q) : ℂ) * ρ q * V (n - q) := by
        rw [kAct, ← (Equiv.subLeft n).tsum_eq]
        simp only [Equiv.subLeft_apply, sub_sub_cancel]
    _ = ∑' q, (ρ q * keLap V (n - q) +
          ∑ a, (kComp q a : ℂ) * ρ q * keGrad a V (n - q)) := tsum_congr hpt
    _ = _ := by
        rw [hs0.tsum_add (summable_sum fun a _ => hsa a), Summable.tsum_finsetSum
          fun a _ => hsa a]
        rfl

/-! ## Pointwise and summed inequalities -/

/-- `‖∑ₐ zₐ‖² ≤ D ∑ₐ ‖zₐ‖²`. -/
theorem ke_norm_sum_sq_le (z : Fin D → ℂ) : ‖∑ a, z a‖ ^ 2 ≤ D * ∑ a, ‖z a‖ ^ 2 := by
  have h1 : ‖∑ a, z a‖ ≤ ∑ a, ‖z a‖ := norm_sum_le _ _
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => ‖z a‖)
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  calc ‖∑ a, z a‖ ^ 2 ≤ (∑ a, ‖z a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- `‖u + ∑ₐ wₐ‖² ≤ 2‖u‖² + 2D ∑ₐ ‖wₐ‖²`. -/
theorem ke_norm_add_sum_sq_le (u : ℂ) (w : Fin D → ℂ) :
    ‖u + ∑ a, w a‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * D * ∑ a, ‖w a‖ ^ 2 := by
  have := norm_add_sq_le u (∑ a, w a)
  have := ke_norm_sum_sq_le w
  nlinarith

/-- Summing `‖u + ∑ₐ wₐ‖² ≤ 2‖u‖² + 2D ∑ₐ ‖wₐ‖²` over `ℓ²` sequences. -/
theorem ke_normL2Sq_add_sum_le {u : Fn D} (hu : MemL2 u) {w : Fin D → Fn D}
    (hw : ∀ a, MemL2 (w a)) :
    MemL2 (fun m => u m + ∑ a, w a m) ∧
      normL2Sq (fun m => u m + ∑ a, w a m)
        ≤ 2 * normL2Sq u + 2 * D * ∑ a, normL2Sq (w a) := by
  have hR : Summable fun m => 2 * ‖u m‖ ^ 2 + 2 * D * ∑ a, ‖w a m‖ ^ 2 :=
    (hu.mul_left 2).add ((summable_sum fun a _ => hw a).mul_left _)
  have hle := fun m => ke_norm_add_sum_sq_le (u m) (fun a => w a m)
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hR
  refine ⟨hs, (Summable.tsum_le_tsum hle hs hR).trans_eq ?_⟩
  rw [(hu.mul_left 2).tsum_add ((summable_sum fun a _ => hw a).mul_left _), tsum_mul_left,
    tsum_mul_left, Summable.tsum_finsetSum fun a _ => hw a]
  rfl

/-- `Re ∑ conj u · v ≤ (ε/2) ∑ |u|² + (1/(2ε)) ∑ |v|²` for `ε > 0`. -/
theorem ke_re_tsum_conj_mul_le {u v : Fn D} (hu : MemL2 u) (hv : MemL2 v) {ε : ℝ}
    (hε : 0 < ε) :
    (∑' m, conj (u m) * v m).re ≤ ε / 2 * normL2Sq u + 1 / (2 * ε) * normL2Sq v := by
  have hle : ∀ m, ‖conj (u m) * v m‖ ≤ ε / 2 * ‖u m‖ ^ 2 + 1 / (2 * ε) * ‖v m‖ ^ 2 := by
    intro m
    rw [norm_mul, Complex.norm_conj]
    have key : ε / 2 * ‖u m‖ ^ 2 + 1 / (2 * ε) * ‖v m‖ ^ 2 - ‖u m‖ * ‖v m‖
        = (ε * ‖u m‖ - ‖v m‖) ^ 2 / (2 * ε) := by
      field_simp; ring
    have : 0 ≤ (ε * ‖u m‖ - ‖v m‖) ^ 2 / (2 * ε) := by positivity
    linarith
  have hR : Summable fun m => ε / 2 * ‖u m‖ ^ 2 + 1 / (2 * ε) * ‖v m‖ ^ 2 :=
    (hu.mul_left _).add (hv.mul_left _)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hR
  calc (∑' m, conj (u m) * v m).re ≤ ‖∑' m, conj (u m) * v m‖ := Complex.re_le_norm _
    _ ≤ ∑' m, ‖conj (u m) * v m‖ := norm_tsum_le_tsum_norm hs
    _ ≤ _ := (Summable.tsum_le_tsum hle hs hR).trans_eq (by
        rw [(hu.mul_left _).tsum_add (hv.mul_left _), tsum_mul_left, tsum_mul_left]; rfl)

/-! ## The bound on `K_σ V` -/

/-- `‖K_σ V‖²₂ ≤ 2 (1 + D²) (∑ (1 + |k|²) |σ̂|)² ‖V‖²_{H²}`. -/
theorem ke_kAct_bound {σ : Fn D} (hσ : Summable fun m => (1 + kSq m) * ‖σ m‖) {V : Fn D}
    (hV : MemHs 2 V) :
    MemL2 (kAct σ V) ∧ normL2Sq (kAct σ V)
      ≤ 2 * (1 + (D : ℝ) ^ 2) * (∑' m, (1 + kSq m) * ‖σ m‖) ^ 2 * normHsSq 2 V := by
  set A := ∑' m, (1 + kSq m) * ‖σ m‖ with hA
  have hA0 : 0 ≤ A := tsum_nonneg fun m => mul_nonneg (bracket_pos m).le (norm_nonneg _)
  have hH0 : 0 ≤ normHsSq 2 V :=
    tsum_nonneg fun m => mul_nonneg (by have := kSq_nonneg m; positivity) (sq_nonneg _)
  have hK : kAct σ V = fun n => keConv σ (keLap V) n +
      ∑ a, keConv (fun m => (kComp m a : ℂ) * σ m) (keGrad a V) n :=
    funext (ke_kAct_eq hσ hV)
  have hy0 := ke_young (ke_summable_of_l1 hσ) (ke_memL2_keLap hV).1
  have hya := fun a => ke_young (ke_summable_kComp hσ a).1 (ke_memL2_keGrad hV a).1
  obtain ⟨hs, hle⟩ := ke_normL2Sq_add_sum_le hy0.1 (fun a => (hya a).1)
  rw [hK]
  refine ⟨hs, hle.trans ?_⟩
  have hl1 : (∑' q, ‖σ q‖) ^ 2 ≤ A ^ 2 :=
    pow_le_pow_left₀ (tsum_nonneg fun _ => norm_nonneg _) (ke_tsum_norm_le_l1 hσ) 2
  have h0 : normL2Sq (keConv σ (keLap V)) ≤ A ^ 2 * normHsSq 2 V :=
    hy0.2.trans (mul_le_mul hl1 (ke_memL2_keLap hV).2
      (tsum_nonneg fun _ => sq_nonneg _) (sq_nonneg _))
  have ha : ∀ a, normL2Sq (keConv (fun m => (kComp m a : ℂ) * σ m) (keGrad a V))
      ≤ A ^ 2 * normHsSq 2 V := fun a => by
    have hl := pow_le_pow_left₀ (tsum_nonneg fun _ => norm_nonneg _)
      (ke_summable_kComp hσ a).2 2
    exact (hya a).2.trans (mul_le_mul hl ((ke_memL2_keGrad hV a).2.trans (ke_summable_kSq hV).2)
      (tsum_nonneg fun _ => sq_nonneg _) (sq_nonneg _))
  have hsum : ∑ a, normL2Sq (keConv (fun m => (kComp m a : ℂ) * σ m) (keGrad a V))
      ≤ D * (A ^ 2 * normHsSq 2 V) := by
    calc _ ≤ ∑ _a : Fin D, A ^ 2 * normHsSq 2 V := Finset.sum_le_sum fun a _ => ha a
      _ = _ := by simp
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hAH : 0 ≤ A ^ 2 * normHsSq 2 V := mul_nonneg (sq_nonneg _) hH0
  nlinarith

/-! ## Lemma 3.2: the `H²` estimate -/

/-- `4π² ≤ |k|²` for `k ≠ 0`. -/
theorem ke_four_pi_sq_le_kSq {m : Mom D} (hm : m ≠ 0) : 4 * Real.pi ^ 2 ≤ kSq m := by
  obtain ⟨a, ha⟩ : ∃ a, m a ≠ 0 := by
    by_contra h
    push Not at h
    exact hm (funext h)
  have h1 : (1 : ℝ) ≤ ((m a : ℤ) : ℝ) ^ 2 := by
    have h := Int.one_le_abs ha
    have h' : (1 : ℝ) ≤ |((m a : ℤ) : ℝ)| := by exact_mod_cast h
    nlinarith [sq_abs ((m a : ℤ) : ℝ), abs_nonneg ((m a : ℤ) : ℝ)]
  have h2 : ((m a : ℤ) : ℝ) ^ 2 ≤ ∑ b, ((m b : ℤ) : ℝ) ^ 2 :=
    Finset.single_le_sum (f := fun b => ((m b : ℤ) : ℝ) ^ 2) (fun b _ => sq_nonneg _)
      (Finset.mem_univ a)
  unfold kSq
  nlinarith [Real.pi_pos]

/-- Poincaré: `‖V‖²₂ ≤ (4π²)⁻¹ ∑ |k|² |V̂|²` for mean-zero `V`. -/
theorem ke_poincare {V : Fn D} (hV : MemL2 V) (h0 : V 0 = 0)
    (hX : Summable fun m => kSq m * ‖V m‖ ^ 2) :
    normL2Sq V ≤ (∑' m, kSq m * ‖V m‖ ^ 2) / (4 * Real.pi ^ 2) := by
  have hπ : 0 < 4 * Real.pi ^ 2 := by positivity
  rw [le_div_iff₀ hπ, normL2Sq, ← tsum_mul_right]
  refine Summable.tsum_le_tsum (fun m => ?_) (hV.mul_right _) hX
  by_cases hm : m = 0
  · simp [hm, h0]
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (ke_four_pi_sq_le_kSq hm) (sq_nonneg _)

/-- **Lemma 3.2, `H²` estimate**: for `Re ρ ≥ c > 0` and `∑ (1 + |k|²) |ρ̂| ≤ A`, every
mean-zero `V ∈ H²` satisfies `‖V‖²_{H²} ≤ C ‖K_ρ V‖²₂`, with `C` depending only on `c`, `A`
and `D`. -/
theorem kAct_H2_estimate {c : ℝ} (hc : 0 < c) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : Fn D, Summable (fun m => (1 + kSq m) * ‖ρ m‖) →
      ∑' m, (1 + kSq m) * ‖ρ m‖ ≤ A → (∀ x, c ≤ (pointValue ρ x).re) →
      ∀ V : Fn D, MemHs 2 V → V 0 = 0 →
        MemL2 (kAct ρ V) ∧ normHsSq 2 V ≤ C * normL2Sq (kAct ρ V) := by
  set p := 4 * Real.pi ^ 2 with hp
  have hp0 : 0 < p := by positivity
  refine ⟨1 / (p ^ 2 * c ^ 2) + (2 + 2 * (D : ℝ) ^ 2 * A ^ 2 / (p * c ^ 2)) / c ^ 2,
    by positivity, ?_⟩
  intro ρ hρ hA hpos V hV h0
  have hρs := ke_summable_of_l1 hρ
  set Aρ := ∑' m, (1 + kSq m) * ‖ρ m‖ with hAρ
  have hAρ0 : 0 ≤ Aρ := tsum_nonneg fun m => mul_nonneg (bracket_pos m).le (norm_nonneg _)
  have hAA : Aρ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hAρ0 hA 2
  obtain ⟨hKL2, -⟩ := ke_kAct_bound hρ hV
  refine ⟨hKL2, ?_⟩
  set Y := normL2Sq (kAct ρ V) with hY
  have hY0 : 0 ≤ Y := tsum_nonneg fun _ => sq_nonneg _
  obtain ⟨hXs, -⟩ := ke_summable_kSq hV
  set X := ∑' m, kSq m * ‖V m‖ ^ 2 with hXdef
  have hX0 : 0 ≤ X := tsum_nonneg fun m => mul_nonneg (kSq_nonneg m) (sq_nonneg _)
  set L := normL2Sq V with hL
  have hP : L ≤ X / p := ke_poincare hV.memL2 h0 hXs
  -- step 1: `‖∇V‖² ≤ ‖K_ρ V‖² / (4π² c²)`
  have hcoer := kAct_coercive hρs hpos (memHs_mono (by norm_num) hV)
  have hcs := ke_re_tsum_conj_mul_le hV.memL2 hKL2 (ε := p * c) (by positivity)
  have hX : X ≤ Y / (p * c ^ 2) := by
    have h1 : p * c / 2 * L ≤ c * X / 2 := by
      have := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ p * c / 2)
      calc p * c / 2 * L ≤ p * c / 2 * (X / p) := this
        _ = c * X / 2 := by field_simp
    have h2 : c * X ≤ c * X / 2 + 1 / (2 * (p * c)) * Y := by
      have : c * X ≤ p * c / 2 * L + 1 / (2 * (p * c)) * Y := hcoer.trans hcs
      linarith
    rw [le_div_iff₀ (by positivity)]
    have h3 : c * X / 2 ≤ 1 / (2 * (p * c)) * Y := by linarith
    have h4 : 1 / (2 * (p * c)) * Y * (p * c) = Y / 2 := by field_simp
    have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ p * c)
    rw [h4] at h5
    have h6 : c * X / 2 * (p * c) = X * (p * c ^ 2) / 2 := by ring
    linarith
  -- step 2: `‖ΔV‖² ≤ ‖ρ ΔV‖² / c²`
  obtain ⟨hg, -⟩ := ke_memL2_keLap hV
  set Z := normL2Sq (keLap V) with hZ
  have hsum := hasSum_conj_mul_conv hρs hg
  have hlow := le_re_integral_mul_norm_sq hρs hpos hg
  rw [← hsum.tsum_eq] at hlow
  have hy0 := ke_young hρs hg
  set W := normL2Sq (keConv ρ (keLap V)) with hW
  have hcs2 := ke_re_tsum_conj_mul_le hg hy0.1 (ε := c) hc
  have hZW : Z ≤ W / c ^ 2 := by
    have h1 : c * Z ≤ c / 2 * Z + 1 / (2 * c) * W := hlow.trans hcs2
    rw [le_div_iff₀ (by positivity)]
    have h4 : 1 / (2 * c) * W * c = W / 2 := by field_simp
    nlinarith
  -- step 3: `‖ρ ΔV‖² ≤ 2 ‖K_ρ V‖² + 2 D² A² ‖∇V‖²`
  set w : Fin D → Fn D := fun a => -keConv (fun m => (kComp m a : ℂ) * ρ m) (keGrad a V)
    with hw
  have hya := fun a => ke_young (ke_summable_kComp hρ a).1 (ke_memL2_keGrad hV a).1
  have hwL2 : ∀ a, MemL2 (w a) := fun a => by
    simpa [hw, MemL2, norm_neg] using (hya a).1
  have hwb : ∀ a, normL2Sq (w a) ≤ Aρ ^ 2 * X := fun a => by
    have hl := pow_le_pow_left₀ (tsum_nonneg fun _ => norm_nonneg _)
      (ke_summable_kComp hρ a).2 2
    have e : normL2Sq (w a) =
        normL2Sq (keConv (fun m => (kComp m a : ℂ) * ρ m) (keGrad a V)) := by
      simp [hw, normL2Sq, norm_neg]
    rw [e]
    exact (hya a).2.trans (mul_le_mul hl (ke_memL2_keGrad hV a).2
      (tsum_nonneg fun _ => sq_nonneg _) (sq_nonneg _))
  have hconv : keConv ρ (keLap V) = fun m => kAct ρ V m + ∑ a, w a m := by
    funext m
    rw [ke_kAct_eq hρ hV m]
    simp [hw]
  obtain ⟨-, hWle⟩ := ke_normL2Sq_add_sum_le hKL2 hwL2
  rw [← hconv] at hWle
  have hsumw : ∑ a, normL2Sq (w a) ≤ D * (Aρ ^ 2 * X) := by
    calc _ ≤ ∑ _a : Fin D, Aρ ^ 2 * X := Finset.sum_le_sum fun a _ => hwb a
      _ = _ := by simp
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hW2 : W ≤ 2 * Y + 2 * D ^ 2 * A ^ 2 * X := by
    have : (D : ℝ) * (Aρ ^ 2 * X) ≤ D * (A ^ 2 * X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAA hX0) hD0
    nlinarith
  -- conclusion
  have hH : normHsSq 2 V = L + Z := by
    rw [normHsSq, hL, hZ, normL2Sq, normL2Sq, ← hV.memL2.tsum_add hg]
    refine tsum_congr fun m => ?_
    rw [ke_norm_keLap_sq]
    ring
  rw [hH]
  have hL' : L ≤ Y / (p ^ 2 * c ^ 2) := by
    calc L ≤ X / p := hP
      _ ≤ Y / (p * c ^ 2) / p := by gcongr
      _ = Y / (p ^ 2 * c ^ 2) := by field_simp
  have hZ' : Z ≤ (2 * Y + 2 * D ^ 2 * A ^ 2 * (Y / (p * c ^ 2))) / c ^ 2 := by
    calc Z ≤ W / c ^ 2 := hZW
      _ ≤ (2 * Y + 2 * D ^ 2 * A ^ 2 * X) / c ^ 2 := by gcongr
      _ ≤ _ := by gcongr
  have e : (1 / (p ^ 2 * c ^ 2) + (2 + 2 * (D : ℝ) ^ 2 * A ^ 2 / (p * c ^ 2)) / c ^ 2) * Y
      = Y / (p ^ 2 * c ^ 2) + (2 * Y + 2 * D ^ 2 * A ^ 2 * (Y / (p * c ^ 2))) / c ^ 2 := by
    field_simp
  rw [e]
  linarith

/-! ## The weighted `ℓ¹` norm is controlled by `H⁴` for `D ≤ 3` -/

/-- `∑_k (1 + |k|²)² / (1 + |k|⁸) < ∞` for `D ≤ 3`. -/
theorem ke_summable_weight (hD : D ≤ 3) :
    Summable fun m : Mom D => ((1 + kSq m) / √(1 + kSq m ^ 4)) ^ 2 := by
  have hDr : (D : ℝ) < 2 * 2 := by have : (D : ℝ) ≤ 3 := by exact_mod_cast hD
                                   linarith
  have hs := (summable_bracket_rpow_neg (D := D) hDr).mul_left 16
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => ?_) hs
  have hk := kSq_nonneg m
  have h1 : 0 < 1 + kSq m := bracket_pos m
  have h4 : 0 < 1 + kSq m ^ 4 := by positivity
  rw [div_pow, Real.sq_sqrt h4.le, Real.rpow_neg h1.le, Real.rpow_two, div_le_iff₀ h4]
  have hk2 : (1 + kSq m) ^ 2 * (1 + kSq m) ^ 2 ≤ 16 * (1 + kSq m ^ 4) := by
    nlinarith [sq_nonneg (kSq m - 1), sq_nonneg (kSq m ^ 2 - 1), sq_nonneg (kSq m),
      mul_nonneg hk (sq_nonneg (kSq m - 1)), pow_nonneg hk 3]
  have hinv : 16 * ((1 + kSq m) ^ 2)⁻¹ * (1 + kSq m ^ 4) * (1 + kSq m) ^ 2
      = 16 * (1 + kSq m ^ 4) := by field_simp
  have hpos : 0 < (1 + kSq m) ^ 2 := by positivity
  nlinarith

/-- For `D ≤ 3`: `(∑_k (1 + |k|²) |ρ̂(k)|)² ≤ C ‖ρ‖²_{H⁴}`. -/
theorem ke_l1_le_H4 (hD : D ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : Fn D, MemHs 4 ρ →
      Summable (fun m => (1 + kSq m) * ‖ρ m‖) ∧
        (∑' m, (1 + kSq m) * ‖ρ m‖) ^ 2 ≤ C * normHsSq 4 ρ := by
  refine ⟨∑' m : Mom D, ((1 + kSq m) / √(1 + kSq m ^ 4)) ^ 2,
    tsum_nonneg fun _ => sq_nonneg _, fun ρ hρ => ?_⟩
  have hb : Summable fun m => (√(1 + kSq m ^ 4) * ‖ρ m‖) ^ 2 := by
    refine hρ.congr fun m => ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hcs := ForMathlib.summable_mul_and_tsum_mul_sq_le
    (f := fun m => (1 + kSq m) / √(1 + kSq m ^ 4))
    (g := fun m => √(1 + kSq m ^ 4) * ‖ρ m‖) (fun m => by have := kSq_nonneg m; positivity)
    (fun m => by positivity) (ke_summable_weight hD) hb
  have e : ∀ m, (1 + kSq m) / √(1 + kSq m ^ 4) * (√(1 + kSq m ^ 4) * ‖ρ m‖)
      = (1 + kSq m) * ‖ρ m‖ := fun m => by
    have : 0 < √(1 + kSq m ^ 4) := Real.sqrt_pos.mpr (by positivity)
    field_simp
  simp only [e] at hcs
  refine ⟨hcs.1, hcs.2.trans_eq ?_⟩
  congr 1
  refine tsum_congr fun m => ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]

end DFT.Continuum.Torus.TDDFT
