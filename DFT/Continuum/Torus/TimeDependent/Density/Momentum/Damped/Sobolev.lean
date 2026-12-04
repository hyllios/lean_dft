/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Damped.Bounds
import ForMathlib.Analysis.Fourier.TorusSobolevRealExp

/-!
# Sobolev regularity for the density mismatch

## Main results

* `density_H3_bound` controls the H³ density by the squared H¹₂ norm.
* `kAct_Hneg1_bound` bounds the divergence operator into the H¹ dual.
Both statements are (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

variable {D N : ℕ}

/-- The third total-momentum weight follows from the existing H¹₂ assumption. -/
private theorem total_three {Ψ : Wf N D} (h : MemH12 Ψ) :
    Summable (fun p => totWeight 3 p * ‖Ψ p‖ ^ 2) ∧
      totNormSq 3 (fun p => ‖Ψ p‖) ≤ (2 * (1 + N)) * normH12Sq Ψ := by
  let C : ℝ := 2 * (1 + N)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hle p : totWeight 3 p * ‖Ψ p‖ ^ 2 ≤
      C * ((1 + kSq (totalMom p) ^ 2) * (1 + kSqN p) * ‖Ψ p‖ ^ 2) := by
    let P := kSq (totalMom p)
    have hP : 0 ≤ P := kSq_nonneg _
    have hK := kSqN_nonneg p
    have hP2 : (1 + P) ^ 2 ≤ 2 * (1 + P ^ 2) := by nlinarith [sq_nonneg (P - 1)]
    have hP1 : 1 + P ≤ (1 + N) * (1 + kSqN p) := by
      have h' : P ≤ N * kSqN p := kSq_totalMom_le p
      nlinarith [Nat.cast_nonneg' (α := ℝ) N]
    have he : totWeight 3 p = (1 + P) ^ 2 * (1 + P) := by
      change (1 + P) ^ (3 : ℝ) = _
      norm_num [pow_succ]
    rw [he]
    calc _ ≤ (2 * (1 + P ^ 2)) * ((1 + N) * (1 + kSqN p)) * ‖Ψ p‖ ^ 2 := by gcongr
      _ = _ := by dsimp [C, P]; ring
  have hs := Summable.of_nonneg_of_le (fun p => mul_nonneg
    (Real.rpow_nonneg (bracket_pos _).le _) (sq_nonneg _)) hle (h.mul_left C)
  exact ⟨hs, (hs.tsum_le_tsum hle (h.mul_left C)).trans_eq (tsum_mul_left)⟩

variable [NeZero N]

/-- Lemma 3.3 with both exponents equal to three bounds the H³ density in Lemma 3.10. -/
theorem density_H3_bound (hD : D ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ψ : Wf N D, MemH12 Ψ →
      MemHs 3 (density Ψ) ∧ normHsSq 3 (density Ψ) ≤ C * normH12Sq Ψ ^ 2 := by
  have hdr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨C, hC, hb⟩ := rhoBil_bound (N := N) (D := D) (s := 3) (s₁ := 3) (s₂ := 3)
    (by norm_num) (by norm_num) (by push_cast; linarith)
  refine ⟨C * (2 * (1 + N)) ^ 2, by positivity, fun Ψ hΨ => ?_⟩
  obtain ⟨hs, hle⟩ := total_three hΨ
  obtain ⟨hd, he⟩ := hb Ψ Ψ hs hs
  refine ⟨hd, he.trans ?_⟩
  have hnn : 0 ≤ totNormSq 3 (fun p => ‖Ψ p‖) :=
    tsum_nonneg fun p => mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (sq_nonneg _)
  have hnn' := hnn.trans hle
  calc _ ≤ C * ((2 * (1 + N)) * normH12Sq Ψ) * ((2 * (1 + N)) * normH12Sq Ψ) := by gcongr
    _ = _ := by ring

/-- The H⁻¹ norm of a divergence is controlled by the L² norm of its flux. Young's
inequality bounds the latter by the Wiener norm of the multiplier times the gradient norm. -/
theorem kAct_Hneg1_bound {ρ g : Fn D} (hρ : Summable ρ) (hg : MemHs 1 g) :
    MemHsB (-1) (kAct ρ g) ∧
      normHsBSq (-1) (kAct ρ g) ≤ (∑' q, ‖ρ q‖) ^ 2 * normHsSq 1 g := by
  let a (q : Mom D) : ℝ := √(kSq q) * ‖g q‖
  let r (q : Mom D) : ℂ := ‖ρ q‖
  let d (q : Mom D) : ℂ := a q
  have ha q : 0 ≤ a q := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hrr q : ‖r q‖ = ‖ρ q‖ := by simp [r]
  have hdd q : ‖d q‖ = a q := by simp [d, abs_of_nonneg (ha q)]
  have he q : a q ^ 2 = kSq q * ‖g q‖ ^ 2 := by simp [a, mul_pow, Real.sq_sqrt (kSq_nonneg q)]
  have hle q : ‖d q‖ ^ 2 ≤ (1 + kSq q ^ 1) * ‖g q‖ ^ 2 := by
    rw [hdd, he, pow_one]; nlinarith [sq_nonneg ‖g q‖]
  have hd : MemL2 d := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hg
  have hr : Summable r := Complex.summable_ofReal.mpr hρ.norm
  obtain ⟨hY, hYb⟩ := ke_young hr hd
  have hpt m : ‖kAct ρ g m‖ ≤ √(kSq m) * ‖keConv r d m‖ := by
    have hconv := summable_mul_sub hr hd m
    have hsa : Summable (fun q => ‖ρ q‖ * a (m - q)) :=
      hconv.norm.congr fun q => by simp only [norm_mul, hrr, hdd]
    have hn : ‖keConv r d m‖ = ∑' q, ‖ρ q‖ * a (m - q) := by
      have heq : keConv r d m = ((∑' q, ‖ρ q‖ * a (m - q) : ℝ) : ℂ) := by
        simp only [keConv, r, d, Complex.ofReal_tsum, Complex.ofReal_mul]
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg
        fun q => mul_nonneg (norm_nonneg _) (ha _))]
    have hsa' := (Equiv.subLeft m).summable_iff.mpr hsa
    simp only [Function.comp_def, Equiv.subLeft_apply, sub_sub_cancel] at hsa'
    have ht := norm_tsum_le_tsum_norm (summable_kAct_of_summable hρ hg m).norm
    rw [hn, ← (Equiv.subLeft m).tsum_eq (fun q => ‖ρ q‖ * a (m - q))]
    simp only [Equiv.subLeft_apply, sub_sub_cancel, ← tsum_mul_left]
    apply ht.trans (Summable.tsum_le_tsum _ (summable_kAct_of_summable hρ hg m).norm
      (hsa'.mul_left _))
    intro q
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ (√(kSq m) * √(kSq q)) * ‖ρ (m - q)‖ * ‖g q‖ := by gcongr; exact abs_kDot_le _ _
      _ = _ := by dsimp [a]; ring
  have hterm m : (1 + kSq m) ^ (-1 : ℝ) * ‖kAct ρ g m‖ ^ 2 ≤ ‖keConv r d m‖ ^ 2 := by
    rw [Real.rpow_neg_one, inv_mul_le_iff₀ (bracket_pos m)]
    have h := pow_le_pow_left₀ (norm_nonneg _) (hpt m) 2
    rw [mul_pow, Real.sq_sqrt (kSq_nonneg _)] at h
    nlinarith [sq_nonneg ‖keConv r d m‖]
  have hm : MemHsB (-1) (kAct ρ g) := Summable.of_nonneg_of_le (fun m =>
    mul_nonneg (Real.rpow_nonneg (bracket_pos m).le _) (sq_nonneg _)) hterm hY
  refine ⟨hm, ((hm.tsum_le_tsum hterm hY).trans hYb).trans ?_⟩
  simp only [hrr]
  exact mul_le_mul_of_nonneg_left (hd.tsum_le_tsum hle hg) (sq_nonneg _)

/-- The damped wave acceleration in Lemma 3.10 is bounded in the Bessel dual H⁻¹. -/
theorem damped_acceleration_bound {D : ℕ} (hD : D ≤ 3) :
    ∃ C ≥ (0 : ℝ), ∀ (h g ρ V : Fn D), MemHs 3 h → MemHs 1 g → Summable ρ → MemHs 2 V →
      let F := fun q => -bilap h q - 2 * kAct h V q - 2 * kAct ρ g q
      MemHsB (-1) F ∧ normHsBSq (-1) F ≤
        3 * normHsSq 3 h + C * normHsSq 2 h * normHsSq 2 V +
          12 * (∑' q, ‖ρ q‖) ^ 2 * normHsSq 1 g
  := by
  obtain ⟨K, hK, hk⟩ := du_kAct_bound_H2 hD
  refine ⟨12 * K, by positivity, fun h g ρ V hh hg hρ hV => ?_⟩
  obtain ⟨h1, hb1⟩ := hk h V (memHs_mono (by norm_num) hh) hV
  obtain ⟨h2, hb2⟩ := kAct_Hneg1_bound hρ hg
  let w (q : Mom D) := (1 + kSq q) ^ (-1 : ℝ)
  let F (q : Mom D) := -bilap h q - 2 * kAct h V q - 2 * kAct ρ g q
  let H (q : Mom D) := (1 + kSq q ^ 3) * ‖h q‖ ^ 2
  let M (q : Mom D) := 3 * H q + 12 * ‖kAct h V q‖ ^ 2 + 12 * (w q * ‖kAct ρ g q‖ ^ 2)
  have hM : Summable M := ((hh.mul_left 3).add (h1.mul_left 12)).add (h2.mul_left 12)
  have hw q : 0 ≤ w q := Real.rpow_nonneg (bracket_pos q).le _
  have hpt q : w q * ‖F q‖ ^ 2 ≤ M q := by
    let a := ‖bilap h q‖
    let b := ‖kAct h V q‖
    let c := ‖kAct ρ g q‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hc : 0 ≤ c := norm_nonneg _
    have hnorm : ‖F q‖ ≤ a + 2*b + 2*c := by
      dsimp only [F, a, b, c]
      calc _ ≤ ‖-bilap h q - 2 * kAct h V q‖ + ‖2 * kAct ρ g q‖ := norm_sub_le _ _
        _ ≤ ‖-bilap h q‖ + ‖2 * kAct h V q‖ + ‖2 * kAct ρ g q‖ := by gcongr; exact norm_sub_le _ _
        _ = _ := by simp
    have hbnd : ‖F q‖ ^ 2 ≤ 3 * a ^ 2 + 12 * b ^ 2 + 12 * c ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by
        nlinarith [sq_nonneg (a - 2*b), sq_nonneg (a - 2*c), sq_nonneg (2*b - 2*c)])
    have hwa : w q * a ^ 2 ≤ H q := by
      dsimp [w, a, H, bilap]
      rw [Real.rpow_neg_one, inv_mul_le_iff₀ (bracket_pos q), norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
      have hk0 := kSq_nonneg q
      nlinarith [sq_nonneg ‖h q‖, mul_nonneg hk0 (sq_nonneg ‖h q‖),
        mul_nonneg (pow_nonneg hk0 3) (sq_nonneg ‖h q‖)]
    have hw1 : w q ≤ 1 := by
      dsimp only [w]; rw [Real.rpow_neg_one]
      exact inv_le_one_of_one_le₀ (one_le_bracket q)
    have hwb := mul_le_mul_of_nonneg_right hw1 (sq_nonneg b)
    have := mul_le_mul_of_nonneg_left hbnd (hw q)
    dsimp only [M]
    change _ ≤ 3 * H q + 12 * b ^ 2 + 12 * (w q * c ^ 2)
    nlinarith
  have hF : MemHsB (-1) F := Summable.of_nonneg_of_le
    (fun q => mul_nonneg (hw q) (sq_nonneg _)) hpt hM
  refine ⟨hF, (hF.tsum_le_tsum hpt hM).trans ?_⟩
  dsimp only [M]
  rw [((hh.mul_left 3).add (h1.mul_left 12)).tsum_add (h2.mul_left 12),
    (hh.mul_left 3).tsum_add (h1.mul_left 12)]
  simp only [tsum_mul_left]
  change 3 * normHsSq 3 h + 12 * normL2Sq (kAct h V) + 12 * normHsBSq (-1) (kAct ρ g) ≤ _
  linarith

end DFT.Continuum.Torus.TimeDependent.Density
