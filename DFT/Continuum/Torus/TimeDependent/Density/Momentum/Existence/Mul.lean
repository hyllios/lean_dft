/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.NLS.EnergyOps
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.Sum
import ForMathlib.Analysis.Fourier.TorusMomenta

/-!
# One-body multiplication bounds for the `H²` estimate (for Lemma 3.7)

Consequences of Lemma 3.4 (`ne_mulJ_bound`) used in the `H²` estimate of the regularized
solutions (`D ≤ 3`, `W ∈ H²`):
* `nx_mulJ_L2`: `‖W(x_j) f‖₂ ≤ C ‖W‖_{H²} ‖f‖₂`;
* `nx_mulJ_H1`: `‖W(x_j) Φ‖_{H¹} ≤ C ‖W‖_{H²} ‖Φ‖_{H¹}`;
* `nx_kin_comm`: `‖[-Δ, W(x₁)] Φ‖₂ ≤ C ‖W‖_{H²} ‖Φ‖_{H²}`.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ} [NeZero N]

theorem nx_mulOne_eq (W : Fn D) (f : Wf N D) : mulOne W f = neMj 0 W f := rfl

omit [NeZero N] in
/-- `‖(W(x_j)f)(p⃗)‖ ≤ ∑_q |Ŵ(q)| |f̂(p⃗ - q e_j)|`. -/
theorem nx_norm_mulJ_le (j : Fin N) (W : Fn D) (f : Wf N D) (p : Fin N → Mom D)
    (hs : Summable fun q => ‖W q‖ * ‖f (Function.update p j (p j - q))‖) :
    ‖neMj j W f p‖ ≤ neMulJ j (fun q => ‖W q‖) (fun r => ‖f r‖) p :=
  (norm_tsum_le_tsum_norm (hs.congr fun _ => (norm_mul _ _).symm)).trans
    (le_of_eq (tsum_congr fun _ => norm_mul _ _))

/-- **`‖W(x_j) f‖²₂ ≤ C ‖W‖²_{H²} ‖f‖²₂`** (`D ≤ 3`). -/
theorem nx_mulJ_L2 (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ (j : Fin N) (W : Fn D) (f : Wf N D), MemHs 2 W → MemL2N f →
      MemL2N (neMj j W f) ∧ normL2SqN (neMj j W f) ≤ C * normHsSq 2 W * normL2SqN f := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨C, hC, hb⟩ := ne_mulJ_bound (N := N) (D := D) (s₁ := 2) (s₂ := 0) (by norm_num)
    le_rfl (by linarith)
  refine ⟨2 * C, by positivity, fun j W f hW hf => ?_⟩
  have hF : Summable fun q => (1 + kSq q) ^ (2 : ℝ) * ‖W q‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _)
      (sq_nonneg _)) (fun q => by nlinarith [nx_one_add_sq_le q, sq_nonneg ‖W q‖]) (hW.mul_left 2)
  have hFle : ∑' q, (1 + kSq q) ^ (2 : ℝ) * ‖W q‖ ^ 2 ≤ 2 * normHsSq 2 W := by
    rw [normHsSq, ← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun q => by nlinarith [nx_one_add_sq_le q, sq_nonneg ‖W q‖])
      hF (hW.mul_left 2)
  have hB : Summable fun p => totWeight 0 p * ‖f p‖ ^ 2 :=
    hf.congr fun p => by simp [totWeight]
  obtain ⟨hpt, hs, hle⟩ := hb j (fun q => ‖W q‖) (fun r => ‖f r‖) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) hF hB
  have hX : ∀ p, ‖neMj j W f p‖ ^ 2 ≤ neMulJ j (fun q => ‖W q‖) (fun r => ‖f r‖) p ^ 2 :=
    fun p => pow_le_pow_left₀ (norm_nonneg _) (nx_norm_mulJ_le j W f p (hpt p)) 2
  have hm := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hX hs
  refine ⟨hm, (Summable.tsum_le_tsum hX hm hs).trans (hle.trans ?_)⟩
  have hB' : ∑' p, totWeight 0 p * ‖f p‖ ^ 2 = normL2SqN f :=
    tsum_congr fun p => by simp [totWeight]
  rw [hB']
  have h0 : 0 ≤ normL2SqN f := tsum_nonneg fun _ => sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFle hC) h0]

omit [NeZero N] in
/-- `⟨p⃗⟩ ≤ ⟨p⃗ - q e_j⟩ + |q|`. -/
theorem nx_sqrt_bracket_le (p : Fin N → Mom D) (j : Fin N) (q : Mom D) :
    √(1 + kSqN p) ≤ √(1 + kSqN (Function.update p j (p j - q))) + √(kSq q) := by
  have hk : kSqN p = kSqN (Function.update p j (p j - q)) - kSq (p j - q) + kSq (p j) := by
    unfold kSqN
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    have : ∑ x ∈ Finset.univ.erase j, kSq (Function.update p j (p j - q) x)
        = ∑ x ∈ Finset.univ.erase j, kSq (p x) :=
      Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [this]; ring
  have ht := sqrt_kSq_add_le (p j - q) q
  rw [sub_add_cancel] at ht
  have h1 : kSq (p j - q) ≤ kSqN (Function.update p j (p j - q)) := by
    have := kSq_le_kSqN (Function.update p j (p j - q)) j
    simpa using this
  have hA := Real.sqrt_nonneg (1 + kSqN (Function.update p j (p j - q)))
  have hB := Real.sqrt_nonneg (kSq q)
  have hC : √(kSq (p j - q)) ≤ √(1 + kSqN (Function.update p j (p j - q))) :=
    Real.sqrt_le_sqrt (by linarith)
  rw [Real.sqrt_le_left (by positivity)]
  have hsq1 := Real.sq_sqrt (show 0 ≤ 1 + kSqN (Function.update p j (p j - q)) by
    have := kSqN_nonneg (Function.update p j (p j - q)); linarith)
  have hsq2 := Real.sq_sqrt (kSq_nonneg q)
  have hsq3 := Real.sq_sqrt (kSq_nonneg (p j))
  have hsq4 := Real.sq_sqrt (kSq_nonneg (p j - q))
  have h5 : kSq (p j) ≤ (√(kSq (p j - q)) + √(kSq q)) ^ 2 := by
    rw [← hsq3]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
  have h6 : √(kSq (p j - q)) * √(kSq q) ≤ √(1 + kSqN (Function.update p j (p j - q))) * √(kSq q) :=
    mul_le_mul_of_nonneg_right hC hB
  nlinarith

/-- **`‖W(x_j) Φ‖²_{H¹} ≤ C ‖W‖²_{H²} ‖Φ‖²_{H¹}`** (`D ≤ 3`). -/
theorem nx_mulJ_H1 (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ (j : Fin N) (W : Fn D) (Φ : Wf N D), MemHs 2 W → MemHsN 1 Φ →
      MemHsN 1 (neMj j W Φ) ∧ normHsSqN 1 (neMj j W Φ) ≤ C * normHsSq 2 W * normHsSqN 1 Φ := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  obtain ⟨C₁, hC₁, hb₁⟩ := ne_mulJ_bound (N := N) (D := D) (s₁ := 2) (s₂ := 0) (by norm_num)
    le_rfl (by linarith)
  obtain ⟨C₂, hC₂, hb₂⟩ := ne_mulJ_bound (N := N) (D := D) (s₁ := 1) (s₂ := 1) (by norm_num)
    (by norm_num) (by linarith)
  refine ⟨2 * (C₁ * 2) + 2 * (C₂ * 2 * N), by positivity, fun j W Φ hW hΦ => ?_⟩
  set u : (Fin N → Mom D) → ℝ := fun r => √(1 + kSqN r) * ‖Φ r‖ with hu
  set w : Mom D → ℝ := fun q => √(kSq q) * ‖W q‖ with hw
  have hu0 : ∀ r, 0 ≤ u r := fun r => by positivity
  have hw0 : ∀ q, 0 ≤ w q := fun q => by positivity
  have hW2 : ∀ q, (1 + kSq q) ^ (2 : ℝ) * ‖W q‖ ^ 2 ≤ 2 * ((1 + kSq q ^ 2) * ‖W q‖ ^ 2) :=
    fun q => by nlinarith [nx_one_add_sq_le q, sq_nonneg ‖W q‖]
  have hF₁ : Summable fun q => (1 + kSq q) ^ (2 : ℝ) * ‖W q‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _)
      (sq_nonneg _)) hW2 (hW.mul_left 2)
  have hW1 : ∀ q, (1 + kSq q) ^ (1 : ℝ) * w q ^ 2 ≤ 2 * ((1 + kSq q ^ 2) * ‖W q‖ ^ 2) :=
    fun q => by
      rw [Real.rpow_one, hw, mul_pow, Real.sq_sqrt (kSq_nonneg q)]
      have := kSq_nonneg q
      nlinarith [sq_nonneg (kSq q - 1), sq_nonneg ‖W q‖]
  have hF₂ : Summable fun q => (1 + kSq q) ^ (1 : ℝ) * w q ^ 2 :=
    Summable.of_nonneg_of_le (fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _)
      (sq_nonneg _)) hW1 (hW.mul_left 2)
  have hB₁ : Summable fun p => totWeight 0 p * u p ^ 2 := by
    refine hΦ.congr fun p => ?_
    simp only [totWeight, Real.rpow_zero, one_mul, hu, mul_pow, pow_one]
    rw [Real.sq_sqrt (by have := kSqN_nonneg p; linarith)]
  have hB₂le : ∀ p, totWeight 1 p * ‖Φ p‖ ^ 2 ≤ N * ((1 + kSqN p ^ 1) * ‖Φ p‖ ^ 2) := fun p => by
    rw [totWeight, Real.rpow_one, pow_one]
    have := kSq_totalMom_le p
    have := kSqN_nonneg p
    nlinarith [sq_nonneg ‖Φ p‖]
  have hB₂ : Summable fun p => totWeight 1 p * ‖Φ p‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun p => mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _)
      (sq_nonneg _)) hB₂le (hΦ.mul_left (N : ℝ))
  obtain ⟨hpt₁, hs₁, hle₁⟩ := hb₁ j (fun q => ‖W q‖) u (fun _ => norm_nonneg _) hu0 hF₁ hB₁
  obtain ⟨hpt₂, hs₂, hle₂⟩ := hb₂ j w (fun r => ‖Φ r‖) hw0 (fun _ => norm_nonneg _) hF₂ hB₂
  -- the pointwise bound with the weight
  have hpt : ∀ p, (1 + kSqN p ^ 1) * ‖neMj j W Φ p‖ ^ 2
      ≤ 2 * neMulJ j (fun q => ‖W q‖) u p ^ 2 + 2 * neMulJ j w (fun r => ‖Φ r‖) p ^ 2 := by
    intro p
    have hs : Summable fun q => ‖W q‖ * ‖Φ (Function.update p j (p j - q))‖ := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun q => ?_) (hpt₁ p)
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.2 (by
        have := kSqN_nonneg (Function.update p j (p j - q)); linarith))
    have h1 := nx_norm_mulJ_le j W Φ p hs
    have h2 : √(1 + kSqN p) * neMulJ j (fun q => ‖W q‖) (fun r => ‖Φ r‖) p
        ≤ neMulJ j (fun q => ‖W q‖) u p + neMulJ j w (fun r => ‖Φ r‖) p := by
      rw [neMulJ, neMulJ, neMulJ, ← tsum_mul_left, ← (hpt₁ p).tsum_add (hpt₂ p)]
      have hsum : Summable fun q => √(1 + kSqN p) * (‖W q‖ * ‖Φ (Function.update p j (p j - q))‖) :=
        Summable.of_nonneg_of_le (fun _ => by positivity) (fun q => by
          have := nx_sqrt_bracket_le p j q
          have h0 : 0 ≤ ‖W q‖ * ‖Φ (Function.update p j (p j - q))‖ := by positivity
          calc √(1 + kSqN p) * (‖W q‖ * ‖Φ (Function.update p j (p j - q))‖)
              ≤ (√(1 + kSqN (Function.update p j (p j - q))) + √(kSq q))
                * (‖W q‖ * ‖Φ (Function.update p j (p j - q))‖) :=
                mul_le_mul_of_nonneg_right this h0
            _ = _ := by simp only [hu, hw]; ring) ((hpt₁ p).add (hpt₂ p))
      refine Summable.tsum_le_tsum (fun q => ?_) hsum ((hpt₁ p).add (hpt₂ p))
      have := nx_sqrt_bracket_le p j q
      have h0 : 0 ≤ ‖W q‖ * ‖Φ (Function.update p j (p j - q))‖ := by positivity
      calc √(1 + kSqN p) * (‖W q‖ * ‖Φ (Function.update p j (p j - q))‖)
          ≤ (√(1 + kSqN (Function.update p j (p j - q))) + √(kSq q))
            * (‖W q‖ * ‖Φ (Function.update p j (p j - q))‖) :=
            mul_le_mul_of_nonneg_right this h0
        _ = _ := by simp only [hu, hw]; ring
    have hn := Real.sqrt_nonneg (1 + kSqN p)
    have h3 : √(1 + kSqN p) * ‖neMj j W Φ p‖
        ≤ neMulJ j (fun q => ‖W q‖) u p + neMulJ j w (fun r => ‖Φ r‖) p :=
      (mul_le_mul_of_nonneg_left h1 hn).trans h2
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    rw [mul_pow, Real.sq_sqrt (by have := kSqN_nonneg p; linarith)] at h4
    have := sq_nonneg (neMulJ j (fun q => ‖W q‖) u p - neMulJ j w (fun r => ‖Φ r‖) p)
    rw [pow_one]
    nlinarith
  have hS := (hs₁.mul_left 2).add (hs₂.mul_left 2)
  have hm := Summable.of_nonneg_of_le (fun p => mul_nonneg (by
    have := kSqN_nonneg p; positivity) (sq_nonneg _)) hpt hS
  refine ⟨hm, (Summable.tsum_le_tsum hpt hm hS).trans ?_⟩
  rw [(hs₁.mul_left 2).tsum_add (hs₂.mul_left 2), tsum_mul_left, tsum_mul_left]
  have hF₁le : ∑' q, (1 + kSq q) ^ (2 : ℝ) * ‖W q‖ ^ 2 ≤ 2 * normHsSq 2 W := by
    rw [normHsSq, ← tsum_mul_left]; exact Summable.tsum_le_tsum hW2 hF₁ (hW.mul_left 2)
  have hF₂le : ∑' q, (1 + kSq q) ^ (1 : ℝ) * w q ^ 2 ≤ 2 * normHsSq 2 W := by
    rw [normHsSq, ← tsum_mul_left]; exact Summable.tsum_le_tsum hW1 hF₂ (hW.mul_left 2)
  have hB₁e : ∑' p, totWeight 0 p * u p ^ 2 = normHsSqN 1 Φ := by
    refine tsum_congr fun p => ?_
    simp only [totWeight, Real.rpow_zero, one_mul, hu, mul_pow, pow_one]
    rw [Real.sq_sqrt (by have := kSqN_nonneg p; linarith)]
  have hB₂le' : ∑' p, totWeight 1 p * ‖Φ p‖ ^ 2 ≤ N * normHsSqN 1 Φ := by
    rw [normHsSqN, ← tsum_mul_left]; exact Summable.tsum_le_tsum hB₂le hB₂ (hΦ.mul_left _)
  rw [hB₁e] at hle₁
  have hn1 : 0 ≤ normHsSqN 1 Φ := tsum_nonneg fun p => mul_nonneg (by
    have := kSqN_nonneg p; positivity) (sq_nonneg _)
  have hnW : 0 ≤ normHsSq 2 W := tsum_nonneg fun m => mul_nonneg (by
    have := kSq_nonneg m; positivity) (sq_nonneg _)
  have hB0 : 0 ≤ ∑' p, totWeight 1 p * ‖Φ p‖ ^ 2 :=
    tsum_nonneg fun p => mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (sq_nonneg _)
  have k1 : C₁ * (∑' q, (1 + kSq q) ^ (2 : ℝ) * ‖W q‖ ^ 2) * normHsSqN 1 Φ
      ≤ C₁ * (2 * normHsSq 2 W) * normHsSqN 1 Φ := by gcongr
  have k2 : C₂ * (∑' q, (1 + kSq q) ^ (1 : ℝ) * w q ^ 2) * ∑' p, totWeight 1 p * ‖Φ p‖ ^ 2
      ≤ C₂ * (2 * normHsSq 2 W) * (N * normHsSqN 1 Φ) := by gcongr
  nlinarith [hle₁.trans k1, hle₂.trans k2]

/-- The commutator `[-Δ, W(x₁)] Φ`. -/
noncomputable def nxKinComm (W : Fn D) (Φ : Wf N D) : Wf N D :=
  kinAct (mulOne W Φ) - mulOne W (kinAct Φ)

/-- **`‖[-Δ, W(x₁)] Φ‖²₂ ≤ C ‖W‖²_{H²} ‖Φ‖²_{H²}`** (`D ≤ 3`). -/
theorem nx_kin_comm (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ (W : Fn D) (Φ : Wf N D), MemHs 2 W → MemHsN 2 Φ →
      MemL2N (nxKinComm W Φ) ∧ normL2SqN (nxKinComm W Φ) ≤ C * normHsSq 2 W * normHsSqN 2 Φ := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  obtain ⟨C₁, hC₁, hb₁⟩ := ne_mulJ_bound (N := N) (D := D) (s₁ := 0) (s₂ := 2) le_rfl
    (by norm_num) (by linarith)
  obtain ⟨C₂, hC₂, hb₂⟩ := ne_mulJ_bound (N := N) (D := D) (s₁ := 1) (s₂ := 1) (by norm_num)
    (by norm_num) (by linarith)
  refine ⟨2 * (C₁ * (2 * (N : ℝ) ^ 2)) + 2 * (4 * (C₂ * 2 * (1 + N))), by positivity,
    fun W Φ hW hΦ => ?_⟩
  set a₁ : Mom D → ℝ := fun q => kSq q * ‖W q‖ with ha₁
  set a₂ : Mom D → ℝ := fun q => √(kSq q) * ‖W q‖ with ha₂
  set b₂ : (Fin N → Mom D) → ℝ := fun r => √(kSq (r 0)) * ‖Φ r‖ with hb₂d
  have ha₁0 : ∀ q, 0 ≤ a₁ q := fun q => mul_nonneg (kSq_nonneg q) (norm_nonneg _)
  have ha₂0 : ∀ q, 0 ≤ a₂ q := fun q => by positivity
  have hb₂0 : ∀ r, 0 ≤ b₂ r := fun r => by positivity
  have hA₁le : ∀ q, (1 + kSq q) ^ (0 : ℝ) * a₁ q ^ 2 ≤ (1 + kSq q ^ 2) * ‖W q‖ ^ 2 := fun q => by
    rw [Real.rpow_zero, one_mul, ha₁, mul_pow]; nlinarith [sq_nonneg ‖W q‖]
  have hA₁ : Summable fun q => (1 + kSq q) ^ (0 : ℝ) * a₁ q ^ 2 :=
    Summable.of_nonneg_of_le (fun q => by positivity) hA₁le hW
  have hA₂le : ∀ q, (1 + kSq q) ^ (1 : ℝ) * a₂ q ^ 2 ≤ 2 * ((1 + kSq q ^ 2) * ‖W q‖ ^ 2) :=
    fun q => by
      rw [Real.rpow_one, ha₂, mul_pow, Real.sq_sqrt (kSq_nonneg q)]
      have := kSq_nonneg q
      nlinarith [sq_nonneg (kSq q - 1), sq_nonneg ‖W q‖]
  have hA₂ : Summable fun q => (1 + kSq q) ^ (1 : ℝ) * a₂ q ^ 2 :=
    Summable.of_nonneg_of_le (fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _)
      (sq_nonneg _)) hA₂le (hW.mul_left 2)
  obtain ⟨hT, hTle⟩ := ne_totWeight_two_summable hΦ
  have hB₂le : ∀ r, totWeight 1 r * b₂ r ^ 2 ≤ (1 + N) * ((1 + kSqN r ^ 2) * ‖Φ r‖ ^ 2) :=
    fun r => by
      rw [totWeight, Real.rpow_one, hb₂d, mul_pow, Real.sq_sqrt (kSq_nonneg _)]
      have h1 := kSq_totalMom_le r
      have h2 := kSq_le_kSqN r 0
      have h3 := kSqN_nonneg r
      have h4 := kSq_nonneg (r 0)
      have h5 : (1 + kSq (totalMom r)) * kSq (r 0) ≤ (1 + N * kSqN r) * kSqN r :=
        mul_le_mul (by linarith) h2 h4 (by positivity)
      have h6 : (1 + N * kSqN r) * kSqN r ≤ (1 + N) * (1 + kSqN r ^ 2) := by
        nlinarith [sq_nonneg (kSqN r - 1)]
      nlinarith [sq_nonneg ‖Φ r‖, mul_le_mul_of_nonneg_right (h5.trans h6) (sq_nonneg ‖Φ r‖)]
  have hB₂ : Summable fun r => totWeight 1 r * b₂ r ^ 2 :=
    Summable.of_nonneg_of_le (fun r => mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _)
      (sq_nonneg _)) hB₂le (hΦ.mul_left _)
  obtain ⟨hpt₁, hs₁, hle₁⟩ := hb₁ 0 a₁ (fun r => ‖Φ r‖) ha₁0 (fun _ => norm_nonneg _) hA₁ hT
  obtain ⟨hpt₂, hs₂, hle₂⟩ := hb₂ 0 a₂ b₂ ha₂0 hb₂0 hA₂ hB₂
  have hW2 : Summable fun q => ‖W q‖ ^ 2 := hW.memL2
  have hΦ2 := hΦ.memL2N
  have hkΦ : MemL2N (kinAct Φ) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) hΦ
    rw [kinAct, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [sq_nonneg ‖Φ p‖]
  have hpt : ∀ p, ‖nxKinComm W Φ p‖ ≤ neMulJ 0 a₁ (fun r => ‖Φ r‖) p + 2 * neMulJ 0 a₂ b₂ p := by
    intro p
    have s1 := (summable_mulOne hW2 hΦ2 p).of_norm
    have s2 := (summable_mulOne hW2 hkΦ p).of_norm
    have e : nxKinComm W Φ p = ∑' q, W q * (((kSqN p - kSqN (Function.update p 0 (p 0 - q)) : ℝ)
        : ℂ) * Φ (Function.update p 0 (p 0 - q))) := by
      have s2' : Summable fun q => W q * ((kSqN (Function.update p 0 (p 0 - q)) : ℂ)
          * Φ (Function.update p 0 (p 0 - q))) := s2
      simp only [nxKinComm, Pi.sub_apply, kinAct, mulOne]
      rw [← tsum_mul_left, ← (s1.mul_left _).tsum_sub s2']
      exact tsum_congr fun q => by push_cast; ring
    rw [e]
    have hle : ∀ q, ‖W q * (((kSqN p - kSqN (Function.update p 0 (p 0 - q)) : ℝ) : ℂ)
        * Φ (Function.update p 0 (p 0 - q)))‖
        ≤ a₁ q * ‖Φ (Function.update p 0 (p 0 - q))‖
          + 2 * (a₂ q * b₂ (Function.update p 0 (p 0 - q))) := by
      intro q
      have hk : kSqN p - kSqN (Function.update p 0 (p 0 - q)) = kSq (p 0) - kSq (p 0 - q) := by
        have := nx_sqrt_bracket_le p 0 q
        unfold kSqN
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
        simp only [Function.update_self]
        have : ∑ x ∈ Finset.univ.erase 0, kSq (Function.update p 0 (p 0 - q) x)
            = ∑ x ∈ Finset.univ.erase 0, kSq (p x) :=
          Finset.sum_congr rfl fun x hx => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        rw [this]; ring
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hk]
      have hc := nx_abs_kSq_sub_le (p 0) q
      simp only [ha₁, ha₂, hb₂d, Function.update_self]
      have h0 := norm_nonneg (W q)
      have h0' := norm_nonneg (Φ (Function.update p 0 (p 0 - q)))
      have := mul_le_mul_of_nonneg_left hc (mul_nonneg h0 h0')
      nlinarith [this]
    have sm := (hpt₁ p).add ((hpt₂ p).mul_left 2)
    refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle sm)).trans
      ((Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle sm)
        sm).trans (le_of_eq ?_))
    rw [(hpt₁ p).tsum_add ((hpt₂ p).mul_left 2), tsum_mul_left]
    rfl
  have hsq : ∀ p, ‖nxKinComm W Φ p‖ ^ 2
      ≤ 2 * neMulJ 0 a₁ (fun r => ‖Φ r‖) p ^ 2 + 2 * (4 * neMulJ 0 a₂ b₂ p ^ 2) := by
    intro p
    have h := pow_le_pow_left₀ (norm_nonneg _) (hpt p) 2
    nlinarith [sq_nonneg (neMulJ 0 a₁ (fun r => ‖Φ r‖) p - 2 * neMulJ 0 a₂ b₂ p)]
  have hS := (hs₁.mul_left 2).add ((hs₂.mul_left 4).mul_left 2)
  have hm := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hsq hS
  refine ⟨hm, (Summable.tsum_le_tsum hsq hm hS).trans ?_⟩
  rw [(hs₁.mul_left 2).tsum_add ((hs₂.mul_left 4).mul_left 2), tsum_mul_left, tsum_mul_left,
    tsum_mul_left]
  have hA₁e : ∑' q, (1 + kSq q) ^ (0 : ℝ) * a₁ q ^ 2 ≤ normHsSq 2 W :=
    Summable.tsum_le_tsum hA₁le hA₁ hW
  have hA₂e : ∑' q, (1 + kSq q) ^ (1 : ℝ) * a₂ q ^ 2 ≤ 2 * normHsSq 2 W := by
    rw [normHsSq, ← tsum_mul_left]; exact Summable.tsum_le_tsum hA₂le hA₂ (hW.mul_left 2)
  have hB₂e : ∑' r, totWeight 1 r * b₂ r ^ 2 ≤ (1 + N) * normHsSqN 2 Φ := by
    rw [normHsSqN, ← tsum_mul_left]; exact Summable.tsum_le_tsum hB₂le hB₂ (hΦ.mul_left _)
  have hnW : 0 ≤ normHsSq 2 W := tsum_nonneg fun m => mul_nonneg (by
    have := kSq_nonneg m; positivity) (sq_nonneg _)
  have hnΦ : 0 ≤ normHsSqN 2 Φ := tsum_nonneg fun p => mul_nonneg (by
    have := kSqN_nonneg p; positivity) (sq_nonneg _)
  have hT0 : 0 ≤ ∑' p, totWeight 2 p * ‖Φ p‖ ^ 2 :=
    tsum_nonneg fun p => mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (sq_nonneg _)
  have hB0 : 0 ≤ ∑' r, totWeight 1 r * b₂ r ^ 2 :=
    tsum_nonneg fun p => mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (sq_nonneg _)
  have k1 : C₁ * (∑' q, (1 + kSq q) ^ (0 : ℝ) * a₁ q ^ 2) * ∑' p, totWeight 2 p * ‖Φ p‖ ^ 2
      ≤ C₁ * normHsSq 2 W * (2 * (N : ℝ) ^ 2 * normHsSqN 2 Φ) := by gcongr
  have k2 : C₂ * (∑' q, (1 + kSq q) ^ (1 : ℝ) * a₂ q ^ 2) * ∑' r, totWeight 1 r * b₂ r ^ 2
      ≤ C₂ * (2 * normHsSq 2 W) * ((1 + N) * normHsSqN 2 Φ) := by gcongr
  nlinarith [hle₁.trans k1, hle₂.trans k2]

end DFT.Continuum.Torus.TimeDependent.Density
