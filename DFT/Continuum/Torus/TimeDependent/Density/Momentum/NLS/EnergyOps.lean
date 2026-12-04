/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Operators
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.NLS.QPsiBound
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Basic.ForceBalance

/-!
# Lemma 3.4 in the coordinate of particle `j`, and pairings with `∑ⱼ f(x_j)`

For the energy step of Lemma 3.11 of arXiv:2611.22942 (`Energy.lean`), in momentum space.
The one-body product `neMulJ j f b (p⃗) = ∑_q f(q) b(p⃗ - q e_j)` and the shared pairing and
interaction facts are in `QM/ManyBody/Torus/Operators.lean`.

* `ne_mulJ_bound`: `‖neMulJ j f b‖²₂ ≤ C ‖f‖²_{H^{s₁}} ‖⟨𝒫⟩^{s₂} b‖²₂`, `s₁ + s₂ > D/2`
  (Lemma 3.4 moved from particle `1` to particle `j` by relabelling; from `mulAbs_bound`);
  `ne_mulJ_pair`: the same bound paired with an `ℓ²` sequence.
* `ne_norm_pair_le`, `ne_norm_inner_potAct_le`: a complex pairing with `∑ⱼ f(x_j) Φ` is bounded
  by the sum over `j` of the nonnegative trilinear forms.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}
section OneBody

variable [NeZero N]

/-- **Lemma 3.4 in the coordinate of particle `j`**, for nonnegative sequences:
`‖neMulJ j f b‖²₂ ≤ C ‖f‖²_{H^{s₁}} ‖⟨𝒫⟩^{s₂} b‖²₂` for `s₁, s₂ ≥ 0`, `s₁ + s₂ > D/2`. -/
theorem ne_mulJ_bound {s₁ s₂ : ℝ} (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) (hsum : (D : ℝ) / 2 < s₁ + s₂) :
    ∃ C ≥ 0, ∀ (j : Fin N) (f : Mom D → ℝ) (b : (Fin N → Mom D) → ℝ), (∀ q, 0 ≤ f q) →
      (∀ p, 0 ≤ b p) → Summable (fun q => (1 + kSq q) ^ s₁ * f q ^ 2) →
      Summable (fun p => totWeight s₂ p * b p ^ 2) →
      (∀ p, Summable fun q => f q * b (Function.update p j (p j - q))) ∧
      Summable (fun p => neMulJ j f b p ^ 2) ∧
      ∑' p, neMulJ j f b p ^ 2
        ≤ C * (∑' q, (1 + kSq q) ^ s₁ * f q ^ 2) * ∑' p, totWeight s₂ p * b p ^ 2 := by
  obtain ⟨C, hC, hb⟩ := mulAbs_bound (N := N) (D := D) (s := 0) (by simpa using h₁) h₂ hsum
  refine ⟨C, hC, fun j f b hf hb0 hF hB => ?_⟩
  let e := fbPermEquiv (D := D) (Equiv.swap (0 : Fin N) j)
  let bτ : (Fin N → Mom D) → ℝ := fun r => b (r ∘ Equiv.swap (0 : Fin N) j)
  have e2 : ∀ p : Fin N → Mom D, (1 + kSqN p ^ 0) = 2 := fun p => by norm_num
  have hBτ' : ∀ p, (1 + kSqN p ^ 0) * totWeight s₂ p * bτ p ^ 2
      = 2 * (totWeight s₂ (e p) * b (e p) ^ 2) := fun p => by
    simp only [e, ne_fbPermEquiv_apply, bτ, e2, ne_totWeight_comp]
    ring
  have hB2 : Summable fun p => 2 * (totWeight s₂ (e p) * b (e p) ^ 2) :=
    e.summable_iff.mpr (hB.mul_left 2)
  have hBτ : Summable (fun p => (1 + kSqN p ^ 0) * totWeight s₂ p * bτ p ^ 2) :=
    hB2.congr fun p => (hBτ' p).symm
  obtain ⟨hpt, hsm, hle⟩ := hb f bτ hf (fun _ => hb0 _) hF hBτ
  have hfun : ∀ p, neMulJ j f b (e p) ^ 2 = mulAbs f bτ p ^ 2 := fun p => by
    simp only [e, ne_fbPermEquiv_apply, ne_neMulJ_swap]
    rfl
  have hsm' : Summable fun p => mulAbs f bτ p ^ 2 :=
    (hsm.div_const 2).congr fun p => by rw [e2]; ring
  have hsm'' : Summable fun p => neMulJ j f b p ^ 2 := by
    rw [← e.summable_iff]
    exact hsm'.congr fun p => (hfun p).symm
  refine ⟨fun p => ?_, hsm'', ?_⟩
  · refine (hpt (p ∘ Equiv.swap (0 : Fin N) j)).congr fun q => ?_
    simp only [bτ]
    rw [ne_update_swap, ne_comp_swap_swap, ne_comp_swap_apply_zero]
  · have h1 : ∑' p, neMulJ j f b p ^ 2 = ∑' p, mulAbs f bτ p ^ 2 := by
      rw [← e.tsum_eq (fun p => neMulJ j f b p ^ 2)]
      exact tsum_congr hfun
    have h2 : ∑' p, (1 + kSqN p ^ 0) * mulAbs f bτ p ^ 2 = 2 * ∑' p, mulAbs f bτ p ^ 2 := by
      rw [← tsum_mul_left]
      exact tsum_congr fun p => by rw [e2]
    have h3 : ∑' p, (1 + kSqN p ^ 0) * totWeight s₂ p * bτ p ^ 2
        = 2 * ∑' p, totWeight s₂ p * b p ^ 2 := by
      rw [tsum_congr hBτ', e.tsum_eq (fun p => 2 * (totWeight s₂ p * b p ^ 2)), tsum_mul_left]
    rw [h2, h3] at hle
    rw [h1]
    nlinarith

/-- `ne_mulJ_bound` paired with an `ℓ²` sequence `a` (Cauchy–Schwarz). -/
theorem ne_mulJ_pair {s₁ s₂ : ℝ} (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) (hsum : (D : ℝ) / 2 < s₁ + s₂) :
    ∃ C ≥ 0, ∀ (j : Fin N) (a : (Fin N → Mom D) → ℝ) (f : Mom D → ℝ)
      (b : (Fin N → Mom D) → ℝ), (∀ p, 0 ≤ a p) → (∀ q, 0 ≤ f q) → (∀ p, 0 ≤ b p) →
      Summable (fun p => a p ^ 2) → Summable (fun q => (1 + kSq q) ^ s₁ * f q ^ 2) →
      Summable (fun p => totWeight s₂ p * b p ^ 2) →
      (∀ p, Summable fun q => f q * b (Function.update p j (p j - q))) ∧
      Summable (fun p => a p * neMulJ j f b p) ∧
      (∑' p, a p * neMulJ j f b p) ^ 2 ≤ C * (∑' p, a p ^ 2)
        * (∑' q, (1 + kSq q) ^ s₁ * f q ^ 2) * ∑' p, totWeight s₂ p * b p ^ 2 := by
  obtain ⟨C, hC, hb⟩ := ne_mulJ_bound (N := N) (D := D) h₁ h₂ hsum
  refine ⟨C, hC, fun j a f b ha0 hf0 hb0 hA hF hB => ?_⟩
  obtain ⟨hpt, hsm, hle⟩ := hb j f b hf0 hb0 hF hB
  obtain ⟨hs, hcs⟩ := ForMathlib.summable_mul_and_tsum_mul_sq_le ha0
    (ne_neMulJ_nonneg j hf0 hb0) hA hsm
  refine ⟨hpt, hs, hcs.trans ?_⟩
  calc (∑' p, a p ^ 2) * ∑' p, neMulJ j f b p ^ 2
      ≤ (∑' p, a p ^ 2) * (C * (∑' q, (1 + kSq q) ^ s₁ * f q ^ 2)
          * ∑' p, totWeight s₂ p * b p ^ 2) :=
        mul_le_mul_of_nonneg_left hle (tsum_nonneg fun _ => sq_nonneg _)
    _ = _ := by ring

omit [NeZero N] in
/-- A complex pairing with a one-body product is bounded by the nonnegative trilinear form. -/
theorem ne_norm_pair_le (j : Fin N) {f : Fn D} {Φ Y : Wf N D}
    (h1 : ∀ p, Summable fun q => ‖f q‖ * ‖Φ (Function.update p j (p j - q))‖)
    (h2 : Summable fun p => ‖Y p‖ * neMulJ j (fun q => ‖f q‖) (fun r => ‖Φ r‖) p) :
    Summable (fun p => conj (∑' q, f q * Φ (Function.update p j (p j - q))) * Y p) ∧
      ‖∑' p, conj (∑' q, f q * Φ (Function.update p j (p j - q))) * Y p‖
        ≤ ∑' p, ‖Y p‖ * neMulJ j (fun q => ‖f q‖) (fun r => ‖Φ r‖) p := by
  have hpt : ∀ p, ‖conj (∑' q, f q * Φ (Function.update p j (p j - q))) * Y p‖
      ≤ ‖Y p‖ * neMulJ j (fun q => ‖f q‖) (fun r => ‖Φ r‖) p := fun p => by
    rw [norm_mul, Complex.norm_conj, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_tsum_le_tsum_norm ((h1 p).congr fun q => (norm_mul _ _).symm)).trans
      (le_of_eq ?_)
    exact tsum_congr fun q => norm_mul _ _
  have hs := Summable.of_norm_bounded h2 hpt
  exact ⟨hs, (norm_tsum_le_tsum_norm
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt h2)).trans
    (Summable.tsum_le_tsum hpt (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt h2) h2)⟩

omit [NeZero N] in
/-- The pairing `⟨∑ⱼ f(x_j) Φ, Y⟩` is bounded by the sum over `j` of the trilinear forms. -/
theorem ne_norm_inner_potAct_le {f : Fn D} {Φ Y : Wf N D}
    (h1 : ∀ j p, Summable fun q => ‖f q‖ * ‖Φ (Function.update p j (p j - q))‖)
    (h2 : ∀ j, Summable fun p => ‖Y p‖ * neMulJ j (fun q => ‖f q‖) (fun r => ‖Φ r‖) p) :
    Summable (fun p => conj (potAct f Φ p) * Y p) ∧
      ‖innerN (potAct f Φ) Y‖
        ≤ ∑ j, ∑' p, ‖Y p‖ * neMulJ j (fun q => ‖f q‖) (fun r => ‖Φ r‖) p := by
  have hsplit : ∀ p, conj (potAct f Φ p) * Y p
      = ∑ j, conj (∑' q, f q * Φ (Function.update p j (p j - q))) * Y p := fun p => by
    simp only [potAct, map_sum, Finset.sum_mul]
  have hj := fun j => ne_norm_pair_le j (h1 j) (h2 j)
  have hs : Summable fun p => conj (potAct f Φ p) * Y p :=
    (summable_sum fun j _ => (hj j).1).congr fun p => (hsplit p).symm
  refine ⟨hs, ?_⟩
  rw [innerN, tsum_congr hsplit, Summable.tsum_finsetSum fun j _ => (hj j).1]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (hj j).2)

end OneBody

end DFT.Continuum.Torus.TimeDependent.Density
