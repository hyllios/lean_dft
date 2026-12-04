/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Damped.Bounds
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Basic.Compactness
import QM.ManyBody.Torus.ContinuityEq
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Basic.NonlinearPotential
import ForMathlib.Analysis.Fourier.TorusMomenta

/-!
# The current `∇·j_Ψ` is Lipschitz in `H¹₁` (for Lemma 3.9)

In the proof of Lemma 3.9 of arXiv:2611.22942 the regularized solutions converge in
`C⁰([0,T']; H¹₁)`, and "by Lemma 3.3 and the convergence of `Ψ_L` in `H¹₁`, we find
`∇·j_{Ψ_L} → ∇·j_{Ψ_∞}` in `C⁰([0,T']; L²)`". This file proves the estimate behind that sentence
(for `D ≤ 3`):
`‖∇·j_a - ∇·j_b‖²₂ ≤ C ‖a - b‖²_{H¹₁} (‖a‖²_{H¹₁} + ‖b‖²_{H¹₁})` for `a, b ∈ H²`,
from the pointwise bound `|∇·j_a(k) - ∇·j_b(k)| ≤ |k| ∑ ρ_{|·|,|·|}(k)` and Lemma 3.3 at `s = 1`,
`(s₁, s₂) = (1, 2)`.

## Main results

* `nx_norm_dj_sub_le`: the pointwise bound.
* `nx_dj_lip`: the `L²` estimate.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ} [NeZero N]

/-- `Φ ∈ H¹₁` in the equivalent form `∑ (1 + |P|²)(1 + |p⃗|²) |Φ̂|² < ∞`. -/
abbrev NxH11 (Φ : Wf N D) : Prop :=
  Summable fun pv => (1 + kSq (totalMom pv)) * (1 + kSqN pv) * ‖Φ pv‖ ^ 2

omit [NeZero N] in
theorem NxH11.sub {a b : Wf N D} (ha : NxH11 a) (hb : NxH11 b) : NxH11 (a - b) :=
  summable_weighted_sub (fun pv => mul_nonneg (bracket_pos _).le
    (by have := kSqN_nonneg pv; linarith)) ha hb

omit [NeZero N] in
theorem normH11Sq_nonneg' (Φ : Wf N D) : 0 ≤ normH11Sq Φ :=
  tsum_nonneg fun pv => mul_nonneg (mul_nonneg (bracket_pos _).le
    (by have := kSqN_nonneg pv; linarith)) (sq_nonneg _)

/-- `‖⟨𝒫⟩ |p₁| Φ‖² ≤ ‖Φ‖²_{H¹₁}`. -/
theorem nx_totNormSq_r_le {Φ : Wf N D} (hΦ : NxH11 Φ) :
    Summable (fun pv => totWeight 1 pv * (√(kSq (pv 0)) * ‖Φ pv‖) ^ 2) ∧
    totNormSq 1 (fun pv => √(kSq (pv 0)) * ‖Φ pv‖) ≤ normH11Sq Φ := by
  have hle : ∀ pv, totWeight 1 pv * (√(kSq (pv 0)) * ‖Φ pv‖) ^ 2
      ≤ (1 + kSq (totalMom pv)) * (1 + kSqN pv) * ‖Φ pv‖ ^ 2 := fun pv => by
    rw [totWeight, Real.rpow_one, mul_pow, Real.sq_sqrt (kSq_nonneg _)]
    have h1 := kSq_le_kSqN pv 0
    have h2 := bracket_pos (totalMom pv)
    have := sq_nonneg ‖Φ pv‖
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg h2.le this)]
  have hs := Summable.of_nonneg_of_le (fun pv => mul_nonneg
    (Real.rpow_nonneg (bracket_pos _).le _) (sq_nonneg _)) hle hΦ
  exact ⟨hs, Summable.tsum_le_tsum hle hs hΦ⟩

/-- `‖⟨𝒫⟩² Φ‖² ≤ N ‖Φ‖²_{H¹₁}`. -/
theorem nx_totNormSq_u_le {Φ : Wf N D} (hΦ : NxH11 Φ) :
    Summable (fun pv => totWeight 2 pv * ‖Φ pv‖ ^ 2) ∧
    totNormSq 2 (fun pv => ‖Φ pv‖) ≤ N * normH11Sq Φ := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hle : ∀ pv, totWeight 2 pv * ‖Φ pv‖ ^ 2
      ≤ N * ((1 + kSq (totalMom pv)) * (1 + kSqN pv) * ‖Φ pv‖ ^ 2) := fun pv => by
    rw [totWeight, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1 := kSq_totalMom_le pv
    have h2 := bracket_pos (totalMom pv)
    have h3 := kSqN_nonneg pv
    have : (1 + kSq (totalMom pv)) ^ 2 ≤ N * ((1 + kSq (totalMom pv)) * (1 + kSqN pv)) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 h2.le]
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg ‖Φ pv‖)]
  have hs := Summable.of_nonneg_of_le (fun pv => mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _)
    (sq_nonneg _)) hle (hΦ.mul_left (N : ℝ))
  refine ⟨hs, ?_⟩
  rw [totNormSq, normH11Sq, ← tsum_mul_left]
  exact Summable.tsum_le_tsum hle hs (hΦ.mul_left (N : ℝ))

/-- The current of an `H²` function as one series:
`∇·j_a(k) = i N ∑ (k·p₁ + k·(p₁+k)) conj â(p⃗) â(p⃗ + k e₁)`. -/
theorem nx_divCurrent_eq {a : Wf N D} (ha : MemHsN 2 a) (m : Mom D) :
    divCurrent a m = Complex.I * (N : ℂ) * ∑' pv, ((kDot m (pv 0) + kDot m (pv 0 + m) : ℝ) : ℂ)
      * (conj (a pv) * a (Function.update pv 0 (pv 0 + m))) := by
  refine divCurrent_eq a m ?_ ?_
  · simpa only [update_zero_add] using summable_pairS ha.memL2N ha.lapOne (Pi.single 0 m)
  · simpa only [update_zero_add] using summable_pairS ha.lapOne ha.memL2N (Pi.single 0 m)

/-- **The pointwise bound for the difference of currents**, with `δ = a - b`, `u_Φ = |Φ̂|` and
`r_Φ = |p₁| |Φ̂|`:
`|∇·j_a(k) - ∇·j_b(k)| ≤ |k| (ρ_{r_δ,u_a} + ρ_{u_δ,r_a} + ρ_{r_b,u_δ} + ρ_{u_b,r_δ})(k)`. -/
theorem nx_norm_dj_sub_le {a b : Wf N D} (ha : MemHsN 2 a) (hb : MemHsN 2 b) (m : Mom D)
    (hs1 : ∀ x y : Wf N D, (x = a - b ∨ x = a ∨ x = b) → (y = a - b ∨ y = a ∨ y = b) →
      Summable fun pv => √(kSq (pv 0)) * ‖x pv‖ * ‖y (Function.update pv 0 (pv 0 + m))‖)
    (hs2 : ∀ x y : Wf N D, (x = a - b ∨ x = a ∨ x = b) → (y = a - b ∨ y = a ∨ y = b) →
      Summable fun pv => ‖x pv‖ * (√(kSq (pv 0 + m)) * ‖y (Function.update pv 0 (pv 0 + m))‖)) :
    ‖divCurrent a m - divCurrent b m‖ ≤ √(kSq m) *
      (rhoAbs (fun pv => √(kSq (pv 0)) * ‖(a - b) pv‖) (fun pv => ‖a pv‖) m
        + rhoAbs (fun pv => ‖(a - b) pv‖) (fun pv => √(kSq (pv 0)) * ‖a pv‖) m
        + rhoAbs (fun pv => √(kSq (pv 0)) * ‖b pv‖) (fun pv => ‖(a - b) pv‖) m
        + rhoAbs (fun pv => ‖b pv‖) (fun pv => √(kSq (pv 0)) * ‖(a - b) pv‖) m) := by
  set sh : (Fin N → Mom D) → (Fin N → Mom D) := fun pv => Function.update pv 0 (pv 0 + m)
  have hsh : ∀ pv, sh pv 0 = pv 0 + m := fun pv => Function.update_self _ _ _
  set w : (Fin N → Mom D) → ℝ := fun pv => kDot m (pv 0) + kDot m (pv 0 + m)
  set δ := a - b
  -- the summands
  set F : (Fin N → Mom D) → ℝ := fun pv =>
    √(kSq (pv 0)) * ‖δ pv‖ * ‖a (sh pv)‖ + ‖δ pv‖ * (√(kSq (pv 0 + m)) * ‖a (sh pv)‖)
      + √(kSq (pv 0)) * ‖b pv‖ * ‖δ (sh pv)‖ + ‖b pv‖ * (√(kSq (pv 0 + m)) * ‖δ (sh pv)‖)
    with hF
  have hFs : Summable F :=
    (((hs1 δ a (Or.inl rfl) (Or.inr (Or.inl rfl))).add
      (hs2 δ a (Or.inl rfl) (Or.inr (Or.inl rfl)))).add
      (hs1 b δ (Or.inr (Or.inr rfl)) (Or.inl rfl))).add
      (hs2 b δ (Or.inr (Or.inr rfl)) (Or.inl rfl))
  have hpt : ∀ pv, ‖(w pv : ℂ) * (conj (a pv) * a (sh pv)) - (w pv : ℂ) * (conj (b pv) * b (sh pv))‖
      ≤ √(kSq m) * F pv := by
    intro pv
    have hsplit : conj (a pv) * a (sh pv) - conj (b pv) * b (sh pv)
        = conj (δ pv) * a (sh pv) + conj (b pv) * δ (sh pv) := by
      simp only [δ, Pi.sub_apply, map_sub]; ring
    rw [← mul_sub, hsplit, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hw := nx_abs_w_le m (pv 0)
    have hn : ‖conj (δ pv) * a (sh pv) + conj (b pv) * δ (sh pv)‖
        ≤ ‖δ pv‖ * ‖a (sh pv)‖ + ‖b pv‖ * ‖δ (sh pv)‖ := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_conj, le_refl]
    have hX : 0 ≤ ‖δ pv‖ * ‖a (sh pv)‖ + ‖b pv‖ * ‖δ (sh pv)‖ := by positivity
    calc |w pv| * ‖conj (δ pv) * a (sh pv) + conj (b pv) * δ (sh pv)‖
        ≤ (√(kSq m) * (√(kSq (pv 0)) + √(kSq (pv 0 + m))))
          * (‖δ pv‖ * ‖a (sh pv)‖ + ‖b pv‖ * ‖δ (sh pv)‖) :=
          mul_le_mul hw hn (norm_nonneg _) (by positivity)
      _ ≤ √(kSq m) * F pv := by
          rw [hF, mul_assoc]
          refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (Real.sqrt_nonneg _)
          ring
  have hL1 : Summable fun pv => (w pv : ℂ) * (conj (a pv) * a (sh pv)) := by
    refine Summable.of_norm_bounded ((hs1 a a (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))).add
      (hs2 a a (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))) |>.mul_left √(kSq m)) fun pv => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    have hw := nx_abs_w_le m (pv 0)
    calc |w pv| * (‖a pv‖ * ‖a (sh pv)‖)
        ≤ (√(kSq m) * (√(kSq (pv 0)) + √(kSq (pv 0 + m)))) * (‖a pv‖ * ‖a (sh pv)‖) :=
          mul_le_mul_of_nonneg_right hw (by positivity)
      _ = _ := by ring
  have hL2 : Summable fun pv => (w pv : ℂ) * (conj (b pv) * b (sh pv)) := by
    refine Summable.of_norm_bounded ((hs1 b b (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))).add
      (hs2 b b (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))) |>.mul_left √(kSq m)) fun pv => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    have hw := nx_abs_w_le m (pv 0)
    calc |w pv| * (‖b pv‖ * ‖b (sh pv)‖)
        ≤ (√(kSq m) * (√(kSq (pv 0)) + √(kSq (pv 0 + m)))) * (‖b pv‖ * ‖b (sh pv)‖) :=
          mul_le_mul_of_nonneg_right hw (by positivity)
      _ = _ := by ring
  rw [nx_divCurrent_eq ha, nx_divCurrent_eq hb, ← mul_sub, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_natCast, one_mul, ← hL1.tsum_sub hL2]
  have hsum := Summable.of_norm_bounded (hFs.mul_left √(kSq m)) hpt
  calc (N : ℝ) * ‖∑' pv, ((w pv : ℂ) * (conj (a pv) * a (sh pv))
        - (w pv : ℂ) * (conj (b pv) * b (sh pv)))‖
      ≤ N * ∑' pv, √(kSq m) * F pv := by
        refine mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsum.norm).trans
          (Summable.tsum_le_tsum hpt hsum.norm (hFs.mul_left _))) (Nat.cast_nonneg N)
    _ = _ := by
        rw [tsum_mul_left]
        have e : ∑' pv, F pv = ∑' pv, √(kSq (pv 0)) * ‖δ pv‖ * ‖a (sh pv)‖
            + ∑' pv, ‖δ pv‖ * (√(kSq (pv 0 + m)) * ‖a (sh pv)‖)
            + ∑' pv, √(kSq (pv 0)) * ‖b pv‖ * ‖δ (sh pv)‖
            + ∑' pv, ‖b pv‖ * (√(kSq (pv 0 + m)) * ‖δ (sh pv)‖) := by
          rw [hF, (((hs1 δ a (Or.inl rfl) (Or.inr (Or.inl rfl))).add
            (hs2 δ a (Or.inl rfl) (Or.inr (Or.inl rfl)))).add
            (hs1 b δ (Or.inr (Or.inr rfl)) (Or.inl rfl))).tsum_add
            (hs2 b δ (Or.inr (Or.inr rfl)) (Or.inl rfl)),
            ((hs1 δ a (Or.inl rfl) (Or.inr (Or.inl rfl))).add
            (hs2 δ a (Or.inl rfl) (Or.inr (Or.inl rfl)))).tsum_add
            (hs1 b δ (Or.inr (Or.inr rfl)) (Or.inl rfl)),
            (hs1 δ a (Or.inl rfl) (Or.inr (Or.inl rfl))).tsum_add
            (hs2 δ a (Or.inl rfl) (Or.inr (Or.inl rfl)))]
        rw [e]
        simp only [rhoAbs, sh, hsh]
        ring

/-- **The current is Lipschitz in `H¹₁`** (`D ≤ 3`): for `a, b ∈ H² ∩ H¹₁`,
`‖∇·j_a - ∇·j_b‖²₂ ≤ C ‖a - b‖²_{H¹₁} (‖a‖²_{H¹₁} + ‖b‖²_{H¹₁})`. -/
theorem nx_dj_lip (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ a b : Wf N D, MemHsN 2 a → MemHsN 2 b → NxH11 a → NxH11 b →
      MemL2 (divCurrent a - divCurrent b) ∧
      normL2Sq (divCurrent a - divCurrent b)
        ≤ C * normH11Sq (a - b) * (normH11Sq a + normH11Sq b) := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨C₁, hC₁, hb₁⟩ := rhoAbs_bound (N := N) (D := D) (s := 1) (s₁ := 1) (s₂ := 2)
    (by norm_num) (by norm_num) (by push_cast; linarith)
  obtain ⟨C₂, hC₂, hb₂⟩ := rhoAbs_bound (N := N) (D := D) (s := 1) (s₁ := 2) (s₂ := 1)
    (by norm_num) (by norm_num) (by push_cast; linarith)
  refine ⟨4 * N * (C₁ + C₂), by positivity, fun a b ha hb ha' hb' => ?_⟩
  set r : Wf N D → (Fin N → Mom D) → ℝ := fun x pv => √(kSq (pv 0)) * ‖x pv‖ with hr
  set u : Wf N D → (Fin N → Mom D) → ℝ := fun x pv => ‖x pv‖ with hu
  have hr0 : ∀ x pv, 0 ≤ r x pv := fun x pv => by positivity
  have hu0 : ∀ x pv, 0 ≤ u x pv := fun x pv => norm_nonneg _
  have B₁ := fun x y (hx : NxH11 x) (hy : NxH11 y) =>
    hb₁ (r x) (u y) (hr0 x) (hu0 y) (nx_totNormSq_r_le hx).1 (nx_totNormSq_u_le hy).1
  have B₂ := fun x y (hx : NxH11 x) (hy : NxH11 y) =>
    hb₂ (u x) (r y) (hu0 x) (hr0 y) (nx_totNormSq_u_le hx).1 (nx_totNormSq_r_le hy).1
  have hd' : NxH11 (a - b) := ha'.sub hb'
  have hmem : ∀ x : Wf N D, (x = a - b ∨ x = a ∨ x = b) → NxH11 x := by
    rintro x (rfl | rfl | rfl)
    exacts [hd', ha', hb']
  have hsh : ∀ (m : Mom D) (pv : Fin N → Mom D), Function.update pv 0 (pv 0 + m) 0 = pv 0 + m :=
    fun m pv => Function.update_self _ _ _
  have hpt : ∀ m, ‖(divCurrent a - divCurrent b) m‖ ^ 2 ≤ 4 * ((1 + kSq m ^ 1) *
      (rhoAbs (r (a - b)) (u a) m ^ 2 + rhoAbs (u (a - b)) (r a) m ^ 2
        + rhoAbs (r b) (u (a - b)) m ^ 2 + rhoAbs (u b) (r (a - b)) m ^ 2)) := by
    intro m
    have h := nx_norm_dj_sub_le ha hb m
      (fun x y hx hy => (B₁ x y (hmem x hx) (hmem y hy)).1 m)
      (fun x y hx hy => ((B₂ x y (hmem x hx) (hmem y hy)).1 m).congr fun pv => by
        simp only [hr, hu, hsh])
    have hR : ∀ x y : (Fin N → Mom D) → ℝ, (∀ pv, 0 ≤ x pv) → (∀ pv, 0 ≤ y pv) →
        0 ≤ rhoAbs x y m := fun x y hx hy =>
      mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun pv => mul_nonneg (hx _) (hy _))
    set R₁ := rhoAbs (r (a - b)) (u a) m
    set R₂ := rhoAbs (u (a - b)) (r a) m
    set R₃ := rhoAbs (r b) (u (a - b)) m
    set R₄ := rhoAbs (u b) (r (a - b)) m
    have h1 := hR _ _ (hr0 (a - b)) (hu0 a)
    have h2 := hR _ _ (hu0 (a - b)) (hr0 a)
    have h3 := hR _ _ (hr0 b) (hu0 (a - b))
    have h4 := hR _ _ (hu0 b) (hr0 (a - b))
    have hk := kSq_nonneg m
    have hsq : (R₁ + R₂ + R₃ + R₄) ^ 2 ≤ 4 * (R₁ ^ 2 + R₂ ^ 2 + R₃ ^ 2 + R₄ ^ 2) := by
      nlinarith [sq_nonneg (R₁ - R₂), sq_nonneg (R₁ - R₃), sq_nonneg (R₁ - R₄),
        sq_nonneg (R₂ - R₃), sq_nonneg (R₂ - R₄), sq_nonneg (R₃ - R₄)]
    rw [Pi.sub_apply]
    calc ‖divCurrent a m - divCurrent b m‖ ^ 2 ≤ (√(kSq m) * (R₁ + R₂ + R₃ + R₄)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = kSq m * (R₁ + R₂ + R₃ + R₄) ^ 2 := by rw [mul_pow, Real.sq_sqrt hk]
      _ ≤ kSq m * (4 * (R₁ ^ 2 + R₂ ^ 2 + R₃ ^ 2 + R₄ ^ 2)) := by gcongr
      _ ≤ _ := by
          rw [pow_one]
          have : 0 ≤ R₁ ^ 2 + R₂ ^ 2 + R₃ ^ 2 + R₄ ^ 2 := by positivity
          nlinarith
  obtain ⟨-, s1, l1⟩ := B₁ (a - b) a hd' ha'
  obtain ⟨-, s2, l2⟩ := B₂ (a - b) a hd' ha'
  obtain ⟨-, s3, l3⟩ := B₁ b (a - b) hb' hd'
  obtain ⟨-, s4, l4⟩ := B₂ b (a - b) hb' hd'
  have hS : Summable fun m => 4 * ((1 + kSq m ^ 1) *
      (rhoAbs (r (a - b)) (u a) m ^ 2 + rhoAbs (u (a - b)) (r a) m ^ 2
        + rhoAbs (r b) (u (a - b)) m ^ 2 + rhoAbs (u b) (r (a - b)) m ^ 2)) :=
    ((((s1.add s2).add s3).add s4).mul_left 4).congr fun m => by ring
  have hL : MemL2 (divCurrent a - divCurrent b) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt hS
  refine ⟨hL, (Summable.tsum_le_tsum hpt hL hS).trans ?_⟩
  have e : ∑' m, 4 * ((1 + kSq m ^ 1) *
      (rhoAbs (r (a - b)) (u a) m ^ 2 + rhoAbs (u (a - b)) (r a) m ^ 2
        + rhoAbs (r b) (u (a - b)) m ^ 2 + rhoAbs (u b) (r (a - b)) m ^ 2))
      = 4 * (∑' m, (1 + kSq m ^ 1) * rhoAbs (r (a - b)) (u a) m ^ 2
        + ∑' m, (1 + kSq m ^ 1) * rhoAbs (u (a - b)) (r a) m ^ 2
        + ∑' m, (1 + kSq m ^ 1) * rhoAbs (r b) (u (a - b)) m ^ 2
        + ∑' m, (1 + kSq m ^ 1) * rhoAbs (u b) (r (a - b)) m ^ 2) := by
    rw [← s1.tsum_add s2, ← (s1.add s2).tsum_add s3, ← ((s1.add s2).add s3).tsum_add s4,
      ← tsum_mul_left]
    exact tsum_congr fun m => by ring
  rw [e]
  obtain ⟨-, rd⟩ := nx_totNormSq_r_le hd'
  obtain ⟨-, ra⟩ := nx_totNormSq_r_le ha'
  obtain ⟨-, rb⟩ := nx_totNormSq_r_le hb'
  obtain ⟨-, ud⟩ := nx_totNormSq_u_le hd'
  obtain ⟨-, ua⟩ := nx_totNormSq_u_le ha'
  obtain ⟨-, ub⟩ := nx_totNormSq_u_le hb'
  have t0 : ∀ x : (Fin N → Mom D) → ℝ, ∀ σ : ℝ, 0 ≤ totNormSq σ x := fun x σ =>
    tsum_nonneg fun pv => mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (sq_nonneg _)
  have Hd := normH11Sq_nonneg' (a - b)
  have Ha := normH11Sq_nonneg' a
  have Hb := normH11Sq_nonneg' b
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have k1 : C₁ * totNormSq 1 (r (a - b)) * totNormSq 2 (u a)
      ≤ C₁ * normH11Sq (a - b) * (N * normH11Sq a) := by
    gcongr; exact t0 _ _
  have k2 : C₂ * totNormSq 2 (u (a - b)) * totNormSq 1 (r a)
      ≤ C₂ * (N * normH11Sq (a - b)) * normH11Sq a := by
    gcongr; exact t0 _ _
  have k3 : C₁ * totNormSq 1 (r b) * totNormSq 2 (u (a - b))
      ≤ C₁ * normH11Sq b * (N * normH11Sq (a - b)) := by
    gcongr; exact t0 _ _
  have k4 : C₂ * totNormSq 2 (u b) * totNormSq 1 (r (a - b))
      ≤ C₂ * (N * normH11Sq b) * normH11Sq (a - b) := by
    gcongr; exact t0 _ _
  nlinarith [l1.trans k1, l2.trans k2, l3.trans k3, l4.trans k4]

end DFT.Continuum.Torus.TimeDependent.Density
