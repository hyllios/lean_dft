/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusSobolev

/-!
# Sobolev classes on the torus with real exponents

Two weighted `ℓ²` classes of coefficient functions `f : Fn D` (Fourier coefficients on
`k = 2πm`, `m ∈ ℤ^D`) with a real exponent `s`:

* `MemHsR s f`, `normHsRSq s f`: the paper's weight `1 + |k|^{2s}` (arXiv:2611.22942, Notation of
  Sec. 2, TeX l.322–327: `‖f‖²_{H^s} = ∑_k (1 + |k|^{2s}) |f̂(k)|²`, stated there for `s ≥ 0`),
  with `|k|^{2s} = (kSq m)^s` a real power. For `s ∈ ℕ` these are `MemHs`, `normHsSq` exactly
  (`memHsR_natCast_iff`, `normHsRSq_natCast`). Meant for `s ≥ 0`; for `s < 0` the weight is
  between `1` and `2` off `k = 0` and does not define a negative Sobolev space.
* `MemHsB s f`, `normHsBSq s f`: the Bessel weight `⟨k⟩^{2s} = (1 + |k|²)^s`, for every real `s`,
  negative exponents included. This is the encoding of the negative Sobolev spaces (the paper does
  not define `H^s` for `s < 0`; its Lemma 3.2 uses `H^{-2}` implicitly, see
  `DFT/Continuum/Torus/TDDFT/PaperLemmas3.lean`). With this weight `H^{-s}` is the dual of `H^s`
  under the pairing `∑ conj u · v` (`memHsB_pairing`), and `MemHsB 0 = MemL2`. For `s ≥ 0` the
  two classes coincide (`memHsR_iff_memHsB`) with equivalent norms (`hsR_weight_le`,
  `hsB_weight_le`).

The definitions keep the namespace `DFT.Continuum.Torus.TDDFT` of `MemHs` (this file extends
`TorusSobolev.lean`, D28). As there, a `tsum` (`normHsRSq`, `normHsBSq`) is only meaningful
under the matching summability predicate (D14).

All definitions and statements here are *pending approval* (repository rule `docs/AGENTS.md` §4).

## Main definitions

* `MemHsR`, `normHsRSq`: `H^s` with the paper's weight `1 + |k|^{2s}`, `s : ℝ`.
* `MemHsB`, `normHsBSq`: `H^s` with the Bessel weight `(1 + |k|²)^s`, `s : ℝ`.

## Main results

* `memHsR_natCast_iff`, `normHsRSq_natCast`: agreement with `MemHs`, `normHsSq` for `s ∈ ℕ`.
* `memHsB_zero_iff`, `normHsBSq_zero`: `H⁰ = L²` in the Bessel weight.
* `hsR_weight_le`, `hsB_weight_le`, `memHsR_iff_memHsB`: equivalence of the two weights for `s ≥ 0`.
* `memHsB_pairing`: `|∑ conj u · v|² ≤ ‖u‖²_{H^s} ‖v‖²_{H^{-s}}` (Bessel weights).
-/

namespace DFT.Continuum.Torus.TDDFT

open scoped ComplexConjugate

variable {D : ℕ}

/-- `f ∈ H^s` for real `s`, with the paper's weight: `∑ (1 + |k|^{2s}) |f̂(k)|² < ∞`
(arXiv:2611.22942, TeX l.322–327, `s ≥ 0`; `|k|^{2s}` is the real power `(kSq m)^s`). Use only
under `0 ≤ s`: the predicate is total in `s`, but for `s < 0` it is not a Sobolev class (use
`MemHsB`). -/
def MemHsR (s : ℝ) (f : Fn D) : Prop := Summable fun m => (1 + kSq m ^ s) * ‖f m‖ ^ 2

/-- `‖f‖²_{H^s} = ∑ (1 + |k|^{2s}) |f̂(k)|²` for real `s` (the paper's norm). Use only under
`0 ≤ s` (for `s < 0` it is not a Sobolev norm) and under `MemHsR s f`. -/
noncomputable def normHsRSq (s : ℝ) (f : Fn D) : ℝ := ∑' m, (1 + kSq m ^ s) * ‖f m‖ ^ 2

/-- `f ∈ H^s` for real `s` (negative included), with the Bessel weight:
`∑ (1 + |k|²)^s |f̂(k)|² < ∞`. -/
def MemHsB (s : ℝ) (f : Fn D) : Prop := Summable fun m => (1 + kSq m) ^ s * ‖f m‖ ^ 2

/-- `‖f‖²_{H^s} = ∑ (1 + |k|²)^s |f̂(k)|²` (Bessel weight, any real `s`; meaningful under
`MemHsB s f`). -/
noncomputable def normHsBSq (s : ℝ) (f : Fn D) : ℝ := ∑' m, (1 + kSq m) ^ s * ‖f m‖ ^ 2

theorem memHsR_natCast_iff (n : ℕ) (f : Fn D) : MemHsR (n : ℝ) f ↔ MemHs n f := by
  simp only [MemHsR, MemHs, Real.rpow_natCast]

theorem normHsRSq_natCast (n : ℕ) (f : Fn D) : normHsRSq (n : ℝ) f = normHsSq n f := by
  simp only [normHsRSq, normHsSq, Real.rpow_natCast]

theorem memHsB_zero_iff (f : Fn D) : MemHsB 0 f ↔ MemL2 f := by
  simp only [MemHsB, MemL2, Real.rpow_zero, one_mul]

theorem normHsBSq_zero (f : Fn D) : normHsBSq 0 f = normL2Sq f := by
  simp only [normHsBSq, normL2Sq, Real.rpow_zero, one_mul]

theorem normHsRSq_nonneg {s : ℝ} (f : Fn D) : 0 ≤ normHsRSq s f :=
  tsum_nonneg fun m => mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (kSq_nonneg m) s))
    (sq_nonneg _)

theorem normHsBSq_nonneg {s : ℝ} (f : Fn D) : 0 ≤ normHsBSq s f :=
  tsum_nonneg fun m => mul_nonneg (Real.rpow_nonneg (bracket_pos m).le s) (sq_nonneg _)

/-- `1 + |k|^{2s} ≤ 2 (1 + |k|²)^s` for `s ≥ 0`. -/
theorem hsR_weight_le {s : ℝ} (hs : 0 ≤ s) (m : Mom D) :
    1 + kSq m ^ s ≤ 2 * (1 + kSq m) ^ s := by
  have h1 : 1 ≤ (1 + kSq m) ^ s := Real.one_le_rpow (one_le_bracket m) hs
  have h2 : kSq m ^ s ≤ (1 + kSq m) ^ s :=
    Real.rpow_le_rpow (kSq_nonneg m) (by linarith) hs
  linarith

/-- `(1 + |k|²)^s ≤ 2^s (1 + |k|^{2s})` for `s ≥ 0`. -/
theorem hsB_weight_le {s : ℝ} (hs : 0 ≤ s) (m : Mom D) :
    (1 + kSq m) ^ s ≤ 2 ^ s * (1 + kSq m ^ s) := by
  have hx := kSq_nonneg m
  have hxs := Real.rpow_nonneg hx s
  rcases le_total (kSq m) 1 with h | h
  · calc (1 + kSq m) ^ s ≤ 2 ^ s := Real.rpow_le_rpow (by linarith) (by linarith) hs
      _ ≤ 2 ^ s * (1 + kSq m ^ s) := le_mul_of_one_le_right (by positivity) (by linarith)
  · calc (1 + kSq m) ^ s ≤ (2 * kSq m) ^ s := Real.rpow_le_rpow (by linarith) (by linarith) hs
      _ = 2 ^ s * kSq m ^ s := Real.mul_rpow (by norm_num) hx
      _ ≤ 2 ^ s * (1 + kSq m ^ s) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- For `s ≥ 0` the paper's weight and the Bessel weight define the same class. -/
theorem memHsR_iff_memHsB {s : ℝ} (hs : 0 ≤ s) (f : Fn D) : MemHsR s f ↔ MemHsB s f := by
  constructor
  · intro h
    refine Summable.of_nonneg_of_le
      (fun m => mul_nonneg (Real.rpow_nonneg (bracket_pos m).le s) (sq_nonneg _))
      (fun m => ?_) (h.mul_left (2 ^ s))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hsB_weight_le hs m) (sq_nonneg _)
  · intro h
    refine Summable.of_nonneg_of_le
      (fun m => mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (kSq_nonneg m) s))
        (sq_nonneg _))
      (fun m => ?_) (h.mul_left 2)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hsR_weight_le hs m) (sq_nonneg _)

/-- Duality `H^s × H^{-s}` (Bessel weights, any real `s`): the pairing `∑ conj u · v` converges
absolutely and `|∑ conj u · v|² ≤ ‖u‖²_{H^s} ‖v‖²_{H^{-s}}`. -/
theorem memHsB_pairing {s : ℝ} {u v : Fn D} (hu : MemHsB s u) (hv : MemHsB (-s) v) :
    Summable (fun m => ‖conj (u m) * v m‖) ∧
      ‖∑' m, conj (u m) * v m‖ ^ 2 ≤ normHsBSq s u * normHsBSq (-s) v := by
  have hinv : ∀ m : Mom D, (1 + kSq m) ^ (-s) = ((1 + kSq m) ^ s)⁻¹ := fun m =>
    Real.rpow_neg (bracket_pos m).le s
  have hv' : Summable fun m => ((1 + kSq m) ^ s)⁻¹ * ‖v m‖ ^ 2 :=
    (show Summable fun m => (1 + kSq m) ^ (-s) * ‖v m‖ ^ 2 from hv).congr fun m => by
      rw [hinv]
  have h := vo_cs (w := fun m : Mom D => (1 + kSq m) ^ s)
    (fun m => Real.rpow_pos_of_pos (bracket_pos m) s) hu hv'
  refine ⟨h.1, h.2.trans_eq ?_⟩
  unfold normHsBSq
  congr 1
  exact tsum_congr fun m => by rw [hinv]

end DFT.Continuum.Torus.TDDFT
