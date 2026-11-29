/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Cauchy–Schwarz and shift-invariant double sums for nonnegative real series

Elementary facts about unconditional sums of nonnegative real functions, used for convolution-type
(`ℓ¹ * ℓ² ⊂ ℓ²`-style) estimates on lattices such as `ℤ^D`.

## Main results

* `ForMathlib.summable_mul_and_tsum_mul_sq_le`: Cauchy–Schwarz,
  `(∑ f g)² ≤ (∑ f²)(∑ g²)` for nonnegative `f, g` with square-summable values.
* `ForMathlib.summable_tsum_mul_add_and_eq`: for a group `G`, nonnegative summable `F` and `φ`,
  `m ↦ ∑ᵢ F i φ(h i + m)` is summable with sum `(∑ F)(∑ φ)`.
* `ForMathlib.summable_prod_fin_pi`: `x ↦ ∏ i, g (x i)` is summable on `Fin n → β` when `g ≥ 0`
  is summable on `β`.
-/

namespace ForMathlib

variable {ι : Type*}

/-- **Cauchy–Schwarz** for nonnegative real series. -/
theorem summable_mul_and_tsum_mul_sq_le {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hf2 : Summable fun i => f i ^ 2) (hg2 : Summable fun i => g i ^ 2) :
    (Summable fun i => f i * g i) ∧
      (∑' i, f i * g i) ^ 2 ≤ (∑' i, f i ^ 2) * ∑' i, g i ^ 2 := by
  have hf2' : Summable fun i => f i ^ (2 : ℝ) := by simpa only [Real.rpow_two] using hf2
  have hg2' : Summable fun i => g i ^ (2 : ℝ) := by simpa only [Real.rpow_two] using hg2
  obtain ⟨hs, hle⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two hf hg hf2' hg2'
  refine ⟨hs, ?_⟩
  simp only [Real.rpow_two] at hle
  have h0 : 0 ≤ ∑' i, f i * g i := tsum_nonneg fun i => mul_nonneg (hf i) (hg i)
  have hF : 0 ≤ ∑' i, f i ^ 2 := tsum_nonneg fun i => sq_nonneg _
  have hG : 0 ≤ ∑' i, g i ^ 2 := tsum_nonneg fun i => sq_nonneg _
  calc (∑' i, f i * g i) ^ 2
      ≤ ((∑' i, f i ^ 2) ^ (1 / 2 : ℝ) * (∑' i, g i ^ 2) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ h0 hle 2
    _ = (∑' i, f i ^ 2) * ∑' i, g i ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hF,
          ← Real.rpow_mul hG]
        norm_num

/-- A shift-invariant double sum: `∑ₘ ∑ᵢ F i φ(h i + m) = (∑ F)(∑ φ)` for nonnegative summable
`F`, `φ`, with summability of the outer sum. -/
theorem summable_tsum_mul_add_and_eq {G : Type*} [AddGroup G] {F : ι → ℝ} {φ : G → ℝ}
    (hF0 : ∀ i, 0 ≤ F i) (hφ0 : ∀ x, 0 ≤ φ x) (hF : Summable F) (hφ : Summable φ) (h : ι → G) :
    (Summable fun m => ∑' i, F i * φ (h i + m)) ∧
      ∑' m, ∑' i, F i * φ (h i + m) = (∑' i, F i) * ∑' x, φ x := by
  have hrow : ∀ i, Summable fun m => F i * φ (h i + m) := fun i =>
    ((Equiv.addLeft (h i)).summable_iff.mpr hφ).mul_left (F i)
  have hrow_eq : ∀ i, ∑' m, F i * φ (h i + m) = F i * ∑' x, φ x := fun i => by
    rw [tsum_mul_left]
    congr 1
    exact (Equiv.addLeft (h i)).tsum_eq φ
  have hf0 : 0 ≤ fun p : ι × G => F p.1 * φ (h p.1 + p.2) := fun p => mul_nonneg (hF0 _) (hφ0 _)
  have hfs : Summable fun p : ι × G => F p.1 * φ (h p.1 + p.2) :=
    (summable_prod_of_nonneg hf0).2 ⟨hrow, by simp_rw [hrow_eq]; exact hF.mul_right _⟩
  have hfs' : Summable fun p : G × ι => F p.2 * φ (h p.2 + p.1) :=
    (Equiv.prodComm G ι).summable_iff.mpr hfs
  refine ⟨((summable_prod_of_nonneg fun p => hf0 (p.2, p.1)).1 hfs').2, ?_⟩
  rw [hfs.tsum_comm (f := fun i m => F i * φ (h i + m))]
  simp_rw [hrow_eq]
  exact tsum_mul_right

/-- Products of a nonnegative summable function over the coordinates are summable on
`Fin n → β`. -/
theorem summable_prod_fin_pi {β : Type*} {g : β → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hg : Summable g) :
    ∀ n : ℕ, Summable fun x : Fin n → β => ∏ i, g (x i)
  | 0 => Summable.of_finite
  | n + 1 => by
    have ih := summable_prod_fin_pi hg0 hg n
    rw [← (Fin.consEquiv fun _ => β).summable_iff]
    refine (hg.mul_of_nonneg ih (fun x => hg0 x)
      (fun x => Finset.prod_nonneg fun i _ => hg0 _)).congr fun p => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

end ForMathlib
