/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Krho.Estimate
import QM.ManyBody.Torus.OneBody
import ForMathlib.Analysis.SpecialFunctions.Inequalities
import ForMathlib.Analysis.Fourier.TorusMomenta
import ForMathlib.Analysis.Fourier.TorusSobolevBounds

/-!
# Estimates for the energy step of Lemma 3.10

The bounds used in the energy argument for the density mismatch `h = ρ_Ψ - ρ` of Lemma 3.10 of
arXiv:2611.22942 (for `D ≤ 3`):

* `‖K_h V‖₂ ≤ C ‖h‖_{H²} ‖V‖_{H²}` (`du_kAct_bound_H2`), by Cauchy–Schwarz in `q` with the
  weight `(k·q)² ⟨k - q⟩⁻⁴ ⟨q⟩⁻⁴ ≤ 3 ⟨k - q⟩⁻⁴ + ⟨q⟩⁻⁴` (`du_kDot_sq_div_le`, in
  `ForMathlib/Analysis/Fourier/TorusMomenta.lean`);
* `∑_k |ĝ(k)| |(K_ρ g)^(k)| ≤ ‖ρ̂‖₁ ∑_k |k|² |ĝ(k)|²` (`du_pair_kAct_bound`), which dominates the
  damping term mode by mode;
* `‖ρ̂‖₁² ≤ C ‖ρ‖²_{H²}` (`du_l1_le_H2`, in `ForMathlib/Analysis/Fourier/TorusSobolevBounds.lean`);
* `‖ρ_Ψ‖²_{H²} ≤ C ‖Ψ‖⁴_{H¹₂}` and `‖∇·j_Ψ‖²_{H¹} ≤ C ‖Ψ‖⁴_{H¹₂}` (`du_density_bound`,
  `du_divCurrent_bound`), quantitative forms of Lemma 3.3 (the paper's `∂ₜh ∈ L^∞H¹`).

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## `K_h V` in `L²` for `h, V ∈ H²` -/

/-- `‖K_h V‖₂² ≤ C ‖h‖²_{H²} ‖V‖²_{H²}` for `D ≤ 3`. -/
theorem du_kAct_bound_H2 (hD : D ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h V : Fn D, MemHs 2 h → MemHs 2 V →
      MemL2 (kAct h V) ∧ normL2Sq (kAct h V) ≤ C * normHsSq 2 h * normHsSq 2 V := by
  have hS := du_summable_bracket_inv_sq hD
  set S := ∑' x : Mom D, ((1 + kSq x) ^ 2)⁻¹ with hS_def
  have hS0 : 0 ≤ S := tsum_nonneg fun x => by have := kSq_nonneg x; positivity
  refine ⟨16 * S, by positivity, fun h V hh hV => ?_⟩
  obtain ⟨hu, hut⟩ := du_summable_sq_weight hh
  obtain ⟨hw, hwt⟩ := du_summable_sq_weight hV
  set u : Mom D → ℝ := fun x => (1 + kSq x) ^ 2 * ‖h x‖ ^ 2 with hu_def
  set w : Mom D → ℝ := fun x => (1 + kSq x) ^ 2 * ‖V x‖ ^ 2 with hw_def
  have hu0 : ∀ x, 0 ≤ u x := fun x => by positivity
  have hw0 : ∀ x, 0 ≤ w x := fun x => by positivity
  obtain ⟨hfib, hconv, hconv_eq⟩ := du_conv_sum hu0 hw0 hu hw
  -- the pointwise bound `‖(K_h V)(n)‖² ≤ 4S ∑_q u(n - q) w(q)`
  have hpt : ∀ n, ‖kAct h V n‖ ^ 2 ≤ 4 * S * ∑' q, u (n - q) * w q := by
    intro n
    set a : Mom D → ℝ := fun q => |kDot n q| / ((1 + kSq (n - q)) * (1 + kSq q)) with ha_def
    set b : Mom D → ℝ := fun q => (1 + kSq (n - q)) * ‖h (n - q)‖ * ((1 + kSq q) * ‖V q‖)
      with hb_def
    have hA : ∀ q : Mom D, 0 < 1 + kSq (n - q) := fun q => bracket_pos _
    have hB : ∀ q : Mom D, 0 < 1 + kSq q := fun q => bracket_pos _
    have ha0 : ∀ q, 0 ≤ a q := fun q => div_nonneg (abs_nonneg _) (mul_pos (hA q) (hB q)).le
    have hb0 : ∀ q, 0 ≤ b q := fun q => by
      have := hA q; have := hB q; simp only [hb_def]; positivity
    have ha2e : ∀ q, a q ^ 2 = kDot n q ^ 2 / ((1 + kSq (n - q)) ^ 2 * (1 + kSq q) ^ 2) :=
      fun q => by simp only [ha_def]; rw [div_pow, mul_pow, sq_abs]
    have hb2e : ∀ q, b q ^ 2 = u (n - q) * w q := fun q => by
      simp only [hb_def, hu_def, hw_def]; ring
    have hR : Summable fun q => 3 * ((1 + kSq (n - q)) ^ 2)⁻¹ + ((1 + kSq q) ^ 2)⁻¹ :=
      ((du_summable_sub hS n).mul_left 3).add hS
    have ha2 : Summable fun q => a q ^ 2 :=
      Summable.of_nonneg_of_le (fun q => sq_nonneg _)
        (fun q => (ha2e q).trans_le (du_kDot_sq_div_le n q)) hR
    have ha2t : ∑' q, a q ^ 2 ≤ 4 * S := by
      refine (Summable.tsum_le_tsum (fun q => (ha2e q).trans_le (du_kDot_sq_div_le n q))
        ha2 hR).trans_eq ?_
      rw [((du_summable_sub hS n).mul_left 3).tsum_add hS, tsum_mul_left,
        du_tsum_sub (fun x => ((1 + kSq x) ^ 2)⁻¹) n]
      ring
    have hb2 : Summable fun q => b q ^ 2 := (hfib n).congr fun q => (hb2e q).symm
    obtain ⟨hab, hcs⟩ := ForMathlib.summable_mul_and_tsum_mul_sq_le ha0 hb0 ha2 hb2
    have hterm : ∀ q, ‖(kDot n q : ℂ) * h (n - q) * V q‖ = a q * b q := fun q => by
      simp only [ha_def, hb_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := hA q; have := hB q
      field_simp
    have hnorm : ‖kAct h V n‖ ≤ ∑' q, a q * b q := by
      have hs : Summable fun q => ‖(kDot n q : ℂ) * h (n - q) * V q‖ :=
        hab.congr fun q => (hterm q).symm
      exact (norm_tsum_le_tsum_norm hs).trans_eq (tsum_congr hterm)
    have hab0 : 0 ≤ ∑' q, a q * b q := tsum_nonneg fun q => mul_nonneg (ha0 q) (hb0 q)
    have hb2t : 0 ≤ ∑' q, b q ^ 2 := tsum_nonneg fun q => sq_nonneg _
    calc ‖kAct h V n‖ ^ 2 ≤ (∑' q, a q * b q) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ (∑' q, a q ^ 2) * ∑' q, b q ^ 2 := hcs
      _ ≤ 4 * S * ∑' q, b q ^ 2 := mul_le_mul_of_nonneg_right ha2t hb2t
      _ = 4 * S * ∑' q, u (n - q) * w q := by rw [tsum_congr hb2e]
  have hs : MemL2 (kAct h V) :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) hpt (hconv.mul_left _)
  refine ⟨hs, ?_⟩
  have hH0 : 0 ≤ ∑' x, u x := tsum_nonneg hu0
  have hW0 : 0 ≤ ∑' x, w x := tsum_nonneg hw0
  have hnh : 0 ≤ normHsSq 2 h := tsum_nonneg fun m => mul_nonneg
    (by have := kSq_nonneg m; positivity) (sq_nonneg _)
  calc normL2Sq (kAct h V) ≤ ∑' n, 4 * S * ∑' q, u (n - q) * w q :=
        Summable.tsum_le_tsum hpt hs (hconv.mul_left _)
    _ = 4 * S * ((∑' x, u x) * ∑' q, w q) := by rw [tsum_mul_left, hconv_eq]
    _ ≤ 4 * S * ((2 * normHsSq 2 h) * (2 * normHsSq 2 V)) := by gcongr
    _ = 16 * S * normHsSq 2 h * normHsSq 2 V := by ring

/-! ## The damping term, mode by mode -/

/-- `∑_k |ĝ(k)| |(K_ρ g)^(k)| ≤ ‖ρ̂‖₁ ∑_k |k|² |ĝ(k)|²` for `ρ̂ ∈ ℓ¹`, `g ∈ H¹`. -/
theorem du_pair_kAct_bound {ρ g : Fn D} (hρ : Summable fun m => ‖ρ m‖) (hg : MemHs 1 g) :
    Summable (fun m => ‖g m‖ * ‖kAct ρ g m‖) ∧
      ∑' m, ‖g m‖ * ‖kAct ρ g m‖ ≤ (∑' m, ‖ρ m‖) * ∑' m, kSq m * ‖g m‖ ^ 2 := by
  set R := ∑' m, ‖ρ m‖ with hR_def
  set a : Mom D → ℝ := fun q => √(kSq q) * ‖g q‖ with ha_def
  have ha0 : ∀ q, 0 ≤ a q := fun q => by positivity
  have ha2 : ∀ q, a q ^ 2 = kSq q * ‖g q‖ ^ 2 := fun q => by
    simp only [ha_def, mul_pow, Real.sq_sqrt (kSq_nonneg q)]
  have hg1 : Summable fun q => kSq q * ‖g q‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun q => mul_nonneg (kSq_nonneg q) (sq_nonneg _))
      (fun q => by rw [pow_one]; nlinarith [sq_nonneg ‖g q‖]) hg
  have hA : Summable fun q => a q ^ 2 := hg1.congr fun q => (ha2 q).symm
  have hρ0 : ∀ x, 0 ≤ ‖ρ x‖ := fun x => norm_nonneg _
  obtain ⟨hfib, hconv, hconv_eq⟩ := du_conv_sum hρ0 (fun q => sq_nonneg (a q)) hρ hA
  have hpt : ∀ m, ‖g m‖ * ‖kAct ρ g m‖ ≤ (R * a m ^ 2 + ∑' q, ‖ρ (m - q)‖ * a q ^ 2) / 2 := by
    intro m
    have hks := summable_kAct_of_summable hρ.of_norm hg m
    have hρm := du_summable_sub hρ m
    have hR2 : Summable fun q => (‖ρ (m - q)‖ * a m ^ 2 + ‖ρ (m - q)‖ * a q ^ 2) / 2 :=
      ((hρm.mul_right _).add (hfib m)).div_const 2
    have hle : ∀ q, ‖g m‖ * ‖(kDot m q : ℂ) * ρ (m - q) * g q‖
        ≤ (‖ρ (m - q)‖ * a m ^ 2 + ‖ρ (m - q)‖ * a q ^ 2) / 2 := fun q => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hk := abs_kDot_le m q
      have hx : 0 ≤ ‖ρ (m - q)‖ := norm_nonneg _
      have hy : 0 ≤ ‖g m‖ * ‖g q‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have h1 : ‖g m‖ * (|kDot m q| * ‖ρ (m - q)‖ * ‖g q‖)
          ≤ ‖ρ (m - q)‖ * (a m * a q) := by
        simp only [ha_def]
        have := mul_le_mul_of_nonneg_right hk (mul_nonneg hx hy)
        nlinarith
      have h2 : a m * a q ≤ (a m ^ 2 + a q ^ 2) / 2 := by nlinarith [sq_nonneg (a m - a q)]
      have := mul_le_mul_of_nonneg_left h2 hx
      linarith
    calc ‖g m‖ * ‖kAct ρ g m‖ ≤ ‖g m‖ * ∑' q, ‖(kDot m q : ℂ) * ρ (m - q) * g q‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hks.norm) (norm_nonneg _)
      _ = ∑' q, ‖g m‖ * ‖(kDot m q : ℂ) * ρ (m - q) * g q‖ := by rw [tsum_mul_left]
      _ ≤ ∑' q, (‖ρ (m - q)‖ * a m ^ 2 + ‖ρ (m - q)‖ * a q ^ 2) / 2 :=
          Summable.tsum_le_tsum hle (hks.norm.mul_left _) hR2
      _ = (R * a m ^ 2 + ∑' q, ‖ρ (m - q)‖ * a q ^ 2) / 2 := by
          rw [tsum_div_const, (hρm.mul_right _).tsum_add (hfib m), tsum_mul_right,
            du_tsum_sub (fun x => ‖ρ x‖) m]
  have hRs : Summable fun m => (R * a m ^ 2 + ∑' q, ‖ρ (m - q)‖ * a q ^ 2) / 2 :=
    ((hA.mul_left R).add hconv).div_const 2
  have hs : Summable fun m => ‖g m‖ * ‖kAct ρ g m‖ :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hpt hRs
  refine ⟨hs, (Summable.tsum_le_tsum hpt hs hRs).trans_eq ?_⟩
  rw [tsum_div_const, (hA.mul_left R).tsum_add hconv, tsum_mul_left, hconv_eq,
    tsum_congr ha2]
  ring

/-! ## Quantitative Lemma 3.3 for `ρ_Ψ` and `∇·j_Ψ` -/

variable [NeZero N]

omit [NeZero N] in
/-- `‖⟨𝒫⟩² Ψ‖₂² ≤ 2 ‖Ψ‖²_{H¹₂}`. -/
theorem du_totNormSq_le {Ψ : Wf N D} (hΨ : MemH12 Ψ) :
    totNormSq 2 (fun pv => ‖Ψ pv‖) ≤ 2 * normH12Sq Ψ := by
  have hle : ∀ pv, totWeight 2 pv * ‖Ψ pv‖ ^ 2
      ≤ 2 * ((1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv) * ‖Ψ pv‖ ^ 2) := fun pv => by
    have h1 := totWeight_two_le pv
    have := sq_nonneg ‖Ψ pv‖
    nlinarith
  refine (Summable.tsum_le_tsum hle (summable_totWeight_two hΨ) (hΨ.mul_left 2)).trans_eq ?_
  rw [tsum_mul_left, normH12Sq]

/-- `‖⟨𝒫⟩² |p₁| Ψ‖₂² ≤ 2 ‖Ψ‖²_{H¹₂}`. -/
theorem du_totNormSq_kSq_le {Ψ : Wf N D} (hΨ : MemH12 Ψ) :
    totNormSq 2 (fun pv => √(kSq (pv 0)) * ‖Ψ pv‖) ≤ 2 * normH12Sq Ψ := by
  have hle : ∀ pv, totWeight 2 pv * (√(kSq (pv 0)) * ‖Ψ pv‖) ^ 2
      ≤ 2 * ((1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv) * ‖Ψ pv‖ ^ 2) := fun pv => by
    have h0 : 0 ≤ totWeight 2 pv := Real.rpow_nonneg (bracket_pos _).le _
    have hP := kSq_nonneg (totalMom pv)
    have h4 : totWeight 2 pv ≤ 2 * (1 + kSq (totalMom pv) ^ 2) := by
      rw [totWeight, Real.rpow_two]; nlinarith [sq_nonneg (kSq (totalMom pv) - 1)]
    have h2 : kSq (pv 0) ≤ 1 + kSqN pv := by linarith [kSq_le_kSqN pv 0]
    rw [mul_pow, Real.sq_sqrt (kSq_nonneg _)]
    have hq := sq_nonneg ‖Ψ pv‖
    have hk := kSq_nonneg (pv 0)
    calc totWeight 2 pv * (kSq (pv 0) * ‖Ψ pv‖ ^ 2)
        ≤ (2 * (1 + kSq (totalMom pv) ^ 2)) * ((1 + kSqN pv) * ‖Ψ pv‖ ^ 2) := by
          gcongr
      _ = _ := by ring
  refine (Summable.tsum_le_tsum hle (summable_totWeight_two_kSq hΨ) (hΨ.mul_left 2)).trans_eq ?_
  rw [tsum_mul_left, normH12Sq]

/-- Quantitative Lemma 3.3 for the density (`D ≤ 3`): `‖ρ_Ψ‖²_{H²} ≤ C ‖Ψ‖⁴_{H¹₂}`. -/
theorem du_density_bound (hD : D ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ψ : Wf N D, MemH12 Ψ →
      MemHs 2 (density Ψ) ∧ normHsSq 2 (density Ψ) ≤ C * normH12Sq Ψ ^ 2 := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨C, hC, hb⟩ := rhoBil_bound (N := N) (D := D) (s := 2) (s₁ := 2) (s₂ := 2)
    (by norm_num) (by norm_num) (by push_cast; linarith)
  refine ⟨4 * C, by positivity, fun Ψ hΨ => ?_⟩
  have hw := summable_totWeight_two hΨ
  obtain ⟨h1, h2⟩ := hb Ψ Ψ hw hw
  refine ⟨h1, h2.trans ?_⟩
  have ht := du_totNormSq_le hΨ
  have hH := du_normH12Sq_nonneg Ψ
  have ht0 : 0 ≤ totNormSq 2 (fun pv => ‖Ψ pv‖) :=
    tsum_nonneg fun pv => mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (sq_nonneg _)
  calc C * totNormSq 2 (fun pv => ‖Ψ pv‖) * totNormSq 2 (fun pv => ‖Ψ pv‖)
      ≤ C * (2 * normH12Sq Ψ) * (2 * normH12Sq Ψ) := by gcongr
    _ = 4 * C * normH12Sq Ψ ^ 2 := by ring

/-- The pointwise bound behind `divCurrent_memHs_zero`:
`|∇·j_Ψ(k)| ≤ |k| (ρ_{|p₁| |Ψ|, |Ψ|}(k) + ρ_{|Ψ|, |p₁| |Ψ|}(k))`. -/
theorem du_norm_divCurrent_le (Ψ : Wf N D) (u r : (Fin N → Mom D) → ℝ)
    (hu : u = fun pv => ‖Ψ pv‖) (hr : r = fun pv => √(kSq (pv 0)) * ‖Ψ pv‖)
    (hru : ∀ m, Summable fun pv => r pv * u (Function.update pv 0 (pv 0 + m)))
    (hur : ∀ m, Summable fun pv => u pv * r (Function.update pv 0 (pv 0 + m)))
    (hrr : ∀ m, Summable fun pv => r pv * r (Function.update pv 0 (pv 0 + m))) (m : Mom D) :
    ‖divCurrent Ψ m‖ ≤ √(kSq m) * (rhoAbs r u m + rhoAbs u r m) := by
  have hupd : ∀ pv : Fin N → Mom D, Function.update pv 0 (pv 0 + m) 0 = pv 0 + m :=
    fun pv => Function.update_self _ _ _
  have hru' : ∀ pv, r pv * u (Function.update pv 0 (pv 0 + m))
      = √(kSq (pv 0)) * ‖Ψ pv‖ * ‖Ψ (Function.update pv 0 (pv 0 + m))‖ := fun pv => by
    rw [hr, hu]
  have hur' : ∀ pv, u pv * r (Function.update pv 0 (pv 0 + m))
      = ‖Ψ pv‖ * (√(kSq (pv 0 + m)) * ‖Ψ (Function.update pv 0 (pv 0 + m))‖) := fun pv => by
    rw [hr, hu]; simp only [hupd]
  have hrr' : ∀ pv, r pv * r (Function.update pv 0 (pv 0 + m))
      = √(kSq (pv 0)) * ‖Ψ pv‖
        * (√(kSq (pv 0 + m)) * ‖Ψ (Function.update pv 0 (pv 0 + m))‖) := fun pv => by
    rw [hr]; simp only [hupd]
  have ht₁ : ∀ p : Mom D, √(kSq (p + m)) ≤ √(kSq p) + √(kSq m) := fun p => sqrt_kSq_add_le p m
  have ht₂ : ∀ p : Mom D, √(kSq p) ≤ √(kSq (p + m)) + √(kSq m) := fun p => by
    have := sqrt_kSq_add_le (p + m) (-m)
    rwa [add_neg_cancel_right, kSq_neg] at this
  have hsq : ∀ p : Mom D, kSq p = √(kSq p) * √(kSq p) := fun p =>
    (Real.mul_self_sqrt (kSq_nonneg p)).symm
  have h₁ : Summable fun pv => conj (Ψ pv) * lapOne Ψ (Function.update pv 0 (pv 0 + m)) := by
    refine Summable.of_norm_bounded ((hrr m).add ((hur m).mul_left √(kSq m))) fun pv => ?_
    simp only [hrr', hur', lapOne, hupd, norm_mul, norm_neg, Complex.norm_conj,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kSq_nonneg _)]
    have h1 := ht₁ (pv 0)
    have hp : 0 ≤ √(kSq (pv 0 + m)) := Real.sqrt_nonneg _
    have hx : 0 ≤ ‖Ψ pv‖ * ‖Ψ (Function.update pv 0 (pv 0 + m))‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hp hx)
    have e := hsq (pv 0 + m)
    set q := √(kSq (pv 0 + m))
    rw [e]
    nlinarith
  have h₂ : Summable fun pv => conj (lapOne Ψ pv) * Ψ (Function.update pv 0 (pv 0 + m)) := by
    refine Summable.of_norm_bounded ((hrr m).add ((hru m).mul_left √(kSq m))) fun pv => ?_
    simp only [hrr', hru', lapOne, norm_mul, norm_neg, Complex.norm_conj,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kSq_nonneg _)]
    have h1 := ht₂ (pv 0)
    have hp : 0 ≤ √(kSq (pv 0)) := Real.sqrt_nonneg _
    have hx : 0 ≤ ‖Ψ pv‖ * ‖Ψ (Function.update pv 0 (pv 0 + m))‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hp hx)
    have e := hsq (pv 0)
    set q := √(kSq (pv 0))
    rw [e]
    nlinarith
  have hsum_rhs : Summable fun pv => √(kSq m) * (r pv * u (Function.update pv 0 (pv 0 + m))
      + u pv * r (Function.update pv 0 (pv 0 + m))) := ((hru m).add (hur m)).mul_left _
  have hle : ∀ pv, ‖((kDot m (pv 0) + kDot m (pv 0 + m) : ℝ) : ℂ)
      * (conj (Ψ pv) * Ψ (Function.update pv 0 (pv 0 + m)))‖
      ≤ √(kSq m) * (r pv * u (Function.update pv 0 (pv 0 + m))
        + u pv * r (Function.update pv 0 (pv 0 + m))) := fun pv => by
    rw [hru', hur', norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have hc : |kDot m (pv 0) + kDot m (pv 0 + m)|
        ≤ √(kSq m) * √(kSq (pv 0)) + √(kSq m) * √(kSq (pv 0 + m)) :=
      (abs_add_le _ _).trans (add_le_add (abs_kDot_le _ _) (abs_kDot_le _ _))
    have hx : 0 ≤ ‖Ψ pv‖ * ‖Ψ (Function.update pv 0 (pv 0 + m))‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc |kDot m (pv 0) + kDot m (pv 0 + m)| * (‖Ψ pv‖ * ‖Ψ (Function.update pv 0 (pv 0 + m))‖)
        ≤ (√(kSq m) * √(kSq (pv 0)) + √(kSq m) * √(kSq (pv 0 + m)))
          * (‖Ψ pv‖ * ‖Ψ (Function.update pv 0 (pv 0 + m))‖) :=
          mul_le_mul_of_nonneg_right hc hx
      _ = _ := by ring
  rw [divCurrent_eq Ψ m h₁ h₂, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_natCast]
  calc (N : ℝ) * ‖∑' pv, ((kDot m (pv 0) + kDot m (pv 0 + m) : ℝ) : ℂ)
        * (conj (Ψ pv) * Ψ (Function.update pv 0 (pv 0 + m)))‖
      ≤ (N : ℝ) * ∑' pv, √(kSq m) * (r pv * u (Function.update pv 0 (pv 0 + m))
        + u pv * r (Function.update pv 0 (pv 0 + m))) := by
        gcongr
        exact (norm_tsum_le_tsum_norm (hsum_rhs.of_nonneg_of_le (fun _ => norm_nonneg _)
          hle)).trans (Summable.tsum_le_tsum hle (hsum_rhs.of_nonneg_of_le
            (fun _ => norm_nonneg _) hle) hsum_rhs)
    _ = √(kSq m) * (rhoAbs r u m + rhoAbs u r m) := by
        rw [tsum_mul_left, (hru m).tsum_add (hur m)]
        simp only [rhoAbs]
        ring

/-- Quantitative Lemma 3.3 for the current (`D ≤ 3`): `‖∇·j_Ψ‖²_{H¹} ≤ C ‖Ψ‖⁴_{H¹₂}`. -/
theorem du_divCurrent_bound (hD : D ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ψ : Wf N D, MemH12 Ψ →
      MemHs 1 (divCurrent Ψ) ∧ normHsSq 1 (divCurrent Ψ) ≤ C * normH12Sq Ψ ^ 2 := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨C, hC, hb⟩ := rhoAbs_bound (N := N) (D := D) (s := 2) (s₁ := 2) (s₂ := 2)
    (by norm_num) (by norm_num) (by push_cast; linarith)
  refine ⟨32 * C, by positivity, fun Ψ hΨ => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : (Fin N → Mom D) → ℝ, u = fun pv => ‖Ψ pv‖ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : (Fin N → Mom D) → ℝ, r = fun pv => √(kSq (pv 0)) * ‖Ψ pv‖ :=
    ⟨_, rfl⟩
  have hu2 : Summable fun pv => totWeight 2 pv * u pv ^ 2 := by
    rw [hu]; exact summable_totWeight_two hΨ
  have hr2 : Summable fun pv => totWeight 2 pv * r pv ^ 2 := by
    rw [hr]; exact summable_totWeight_two_kSq hΨ
  have hu0 : ∀ pv, 0 ≤ u pv := fun pv => by rw [hu]; exact norm_nonneg _
  have hr0 : ∀ pv, 0 ≤ r pv := fun pv => by rw [hr]; positivity
  obtain ⟨hru, hru_s, hru_le⟩ := hb r u hr0 hu0 hr2 hu2
  obtain ⟨hur, hur_s, hur_le⟩ := hb u r hu0 hr0 hu2 hr2
  obtain ⟨hrr, -, -⟩ := hb r r hr0 hr0 hr2 hr2
  have hR0 : ∀ a b : (Fin N → Mom D) → ℝ, (∀ pv, 0 ≤ a pv) → (∀ pv, 0 ≤ b pv) →
      ∀ m, 0 ≤ rhoAbs a b m := fun a b ha hb m =>
    mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun pv => mul_nonneg (ha _) (hb _))
  have hle : ∀ m, (1 + kSq m ^ 1) * ‖divCurrent Ψ m‖ ^ 2
      ≤ 4 * ((1 + kSq m ^ 2) * rhoAbs r u m ^ 2 + (1 + kSq m ^ 2) * rhoAbs u r m ^ 2) := by
    intro m
    have hk := kSq_nonneg m
    have h := du_norm_divCurrent_le Ψ u r hu hr hru hur hrr m
    have hR₁ := hR0 r u hr0 hu0 m
    have hR₂ := hR0 u r hu0 hr0 m
    set R₁ := rhoAbs r u m
    set R₂ := rhoAbs u r m
    have hsq2 : (R₁ + R₂) ^ 2 ≤ 2 * (R₁ ^ 2 + R₂ ^ 2) := by nlinarith [sq_nonneg (R₁ - R₂)]
    have hw : (1 + kSq m) * kSq m ≤ 2 * (1 + kSq m ^ 2) := by nlinarith [sq_nonneg (kSq m - 1)]
    have hR12 : 0 ≤ R₁ ^ 2 + R₂ ^ 2 := by positivity
    calc (1 + kSq m ^ 1) * ‖divCurrent Ψ m‖ ^ 2
        ≤ (1 + kSq m) * (√(kSq m) * (R₁ + R₂)) ^ 2 := by
          rw [pow_one]; gcongr
      _ = (1 + kSq m) * kSq m * (R₁ + R₂) ^ 2 := by rw [mul_pow, Real.sq_sqrt hk]; ring
      _ ≤ (1 + kSq m) * kSq m * (2 * (R₁ ^ 2 + R₂ ^ 2)) := by gcongr
      _ ≤ 2 * (1 + kSq m ^ 2) * (2 * (R₁ ^ 2 + R₂ ^ 2)) := by gcongr
      _ = 4 * ((1 + kSq m ^ 2) * R₁ ^ 2 + (1 + kSq m ^ 2) * R₂ ^ 2) := by ring
  have hRs := (hru_s.add hur_s).mul_left 4
  have hs : MemHs 1 (divCurrent Ψ) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (by have := kSq_nonneg m; positivity)
      (sq_nonneg _)) hle hRs
  refine ⟨hs, (Summable.tsum_le_tsum hle hs hRs).trans ?_⟩
  rw [tsum_mul_left, hru_s.tsum_add hur_s]
  have htu := du_totNormSq_le hΨ
  have htr := du_totNormSq_kSq_le hΨ
  rw [← hu] at htu
  rw [← hr] at htr
  have htu0 : 0 ≤ totNormSq 2 u :=
    tsum_nonneg fun pv => mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (sq_nonneg _)
  have htr0 : 0 ≤ totNormSq 2 r :=
    tsum_nonneg fun pv => mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (sq_nonneg _)
  have hH := du_normH12Sq_nonneg Ψ
  calc 4 * (∑' m, (1 + kSq m ^ 2) * rhoAbs r u m ^ 2 + ∑' m, (1 + kSq m ^ 2) * rhoAbs u r m ^ 2)
      ≤ 4 * (C * totNormSq 2 r * totNormSq 2 u + C * totNormSq 2 u * totNormSq 2 r) := by
        gcongr
    _ = 8 * C * totNormSq 2 r * totNormSq 2 u := by ring
    _ ≤ 8 * C * (2 * normH12Sq Ψ) * (2 * normH12Sq Ψ) := by gcongr
    _ = 32 * C * normH12Sq Ψ ^ 2 := by ring

end DFT.Continuum.Torus.TimeDependent.Density
