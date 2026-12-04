/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.VeeOpN
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Krho.Estimate
import QM.ManyBody.Torus.ContinuityEq
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Basic.NonlinearPotential
import ForMathlib.Analysis.SpecialFunctions.Inequalities
import ForMathlib.GroupTheory.Perm.FinPairs
import ForMathlib.Analysis.Fourier.TorusMomenta
import ForMathlib.Analysis.Fourier.TorusSobolevBounds

/-!
# Lemma 3.5 (3.3): `Q_Ψ` is a bounded sesquilinear map `H¹₂ × H¹₂ → L²`

`Q_Ψ` of (2.5) (`qPsi`) is `-4N Q_kin(Ψ,Ψ) - 2N(N-1) Q_ee(Ψ,Ψ)` with
`Q_kin(a,b)(k) = ∑_{p⃗} (k·p₁)(k·(p₁+k)) conj â(p⃗) b̂(p⃗ + k e₁)` (`qKin`) and
`Q_ee(a,b)(k) = ∑_{p⃗} ∑_q V̂_ee(q) (k·q) conj â(p⃗) b̂(p₁ + k - q, p₂ + q, p₃, …)` (`qVee`).
For `D ≤ 3` both satisfy `‖Q(a,b)‖²₂ ≤ C ‖a‖²_{H¹₂} ‖b‖²_{H¹₂}`; this is the case `s = 2`,
`s₁ = s₂ = 2` of the bound in the proof of Lemma 3.5 of arXiv:2611.22942.

The kinetic part follows from Lemma 3.3 (`rhoAbs_bound`) with `|k·p₁||k·(p₁+k)| ≤ |k|²|p₁||p₁+k|`.
For the interaction part the paper moves the derivative off `V_ee`; here, with
`p⃗' = p⃗ + k e₁` and `k·q = k·p₁' - k·(p₁' - q)`,
`Q_ee(a,b)(k) = ∑ conj â(p⃗) (k·p₁') (𝒱 b)(p⃗') - ∑ conj (𝒱 a)(p⃗) (k·p₁') b̂(p⃗')`,
using the symmetry of the two-body operator `𝒱` (`von_sym`) and its bound
`‖⟨𝒫⟩² 𝒱 b‖₂ ≤ C ‖b‖_{H¹₂}` (`von_bound`, `𝒱` commutes with the total momentum).

## Main results

* `qKin_bound`, `qVee_bound`: the two `L²` bounds.
* `contHs_zero_qPsi`: for `D ≤ 3` and Assumption 2.1, `Ψ ∈ C⁰([0,T]; H¹₂)` gives
  `Q_{Ψ(t)} ∈ C⁰([0,T]; L²)`.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Filter Set Topology Complex
open scoped ComplexConjugate

variable {D N : ℕ} [NeZero N]

/-! ## Weights from `H¹₂` -/

omit [NeZero N] in
/-- `(1 + |P|²)² ≤ 2 (1 + |P|⁴)`. -/
theorem qb_totWeight_two_le (pv : Fin N → Mom D) :
    totWeight 2 pv ≤ 2 * (1 + kSq (totalMom pv) ^ 2) := by
  have := kSq_nonneg (totalMom pv)
  rw [totWeight, Real.rpow_two]; nlinarith [sq_nonneg (kSq (totalMom pv) - 1)]

omit [NeZero N] in
theorem qb_one_le_totWeight (pv : Fin N → Mom D) : 1 ≤ totWeight 2 pv :=
  ne_one_le_totWeight (by norm_num) pv

/-- `⟨P⟩⁴ (1 + |p₁|²) ≤ 2 (1 + |P|⁴)(1 + |p⃗|²)`. -/
theorem qb_weight_le (pv : Fin N → Mom D) :
    totWeight 2 pv * (1 + kSq (pv 0)) ≤
      2 * ((1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv)) := by
  have h1 := qb_totWeight_two_le pv
  have h0 : 0 ≤ totWeight 2 pv := (zero_le_one.trans (qb_one_le_totWeight pv))
  have h2 : 1 + kSq (pv 0) ≤ 1 + kSqN pv := by linarith [kSq_le_kSqN pv 0]
  have h3 : 0 ≤ 1 + kSq (pv 0) := (bracket_pos _).le
  calc totWeight 2 pv * (1 + kSq (pv 0)) ≤ 2 * (1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv) :=
        mul_le_mul h1 h2 h3 (by positivity)
    _ = _ := by ring

/-- The `H¹₂` facts used below: `⟨P⟩²(1 + |p₁|)Ψ ∈ L²` with norm `≤ 2‖Ψ‖²_{H¹₂}`. -/
theorem qb_summable_weight {Ψ : Wf N D} (hΨ : MemH12 Ψ) :
    Summable (fun pv => totWeight 2 pv * ((1 + kSq (pv 0)) * ‖Ψ pv‖ ^ 2)) ∧
      ∑' pv, totWeight 2 pv * ((1 + kSq (pv 0)) * ‖Ψ pv‖ ^ 2) ≤ 2 * normH12Sq Ψ := by
  have hle : ∀ pv, totWeight 2 pv * ((1 + kSq (pv 0)) * ‖Ψ pv‖ ^ 2) ≤
      2 * ((1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv) * ‖Ψ pv‖ ^ 2) := fun pv => by
    have := mul_le_mul_of_nonneg_right (qb_weight_le pv) (sq_nonneg ‖Ψ pv‖)
    linarith
  have h0 : ∀ pv, 0 ≤ totWeight 2 pv * ((1 + kSq (pv 0)) * ‖Ψ pv‖ ^ 2) := fun pv =>
    mul_nonneg (zero_le_one.trans (qb_one_le_totWeight pv))
      (mul_nonneg (bracket_pos _).le (sq_nonneg _))
  have hs := Summable.of_nonneg_of_le h0 hle (hΨ.mul_left 2)
  refine ⟨hs, (Summable.tsum_le_tsum hle hs (hΨ.mul_left 2)).trans_eq ?_⟩
  rw [tsum_mul_left]; rfl

/-- The three weighted families of `Ψ ∈ H¹₂`: `‖Ψ‖`, `|p₁| ‖Ψ‖` with `⟨P⟩⁴`, and `(1 + |p₁|²)`. -/
theorem qb_summable_parts {Ψ : Wf N D} (hΨ : MemH12 Ψ) :
    Summable (fun pv => totWeight 2 pv * ‖Ψ pv‖ ^ 2) ∧
      totNormSq 2 (fun pv => ‖Ψ pv‖) ≤ 2 * normH12Sq Ψ ∧
      Summable (fun pv => totWeight 2 pv * (√(kSq (pv 0)) * ‖Ψ pv‖) ^ 2) ∧
      totNormSq 2 (fun pv => √(kSq (pv 0)) * ‖Ψ pv‖) ≤ 2 * normH12Sq Ψ ∧
      Summable (fun pv => (1 + kSq (pv 0)) * ‖Ψ pv‖ ^ 2) ∧ MemL2N Ψ := by
  obtain ⟨hs, hb⟩ := qb_summable_weight hΨ
  have hw1 := qb_one_le_totWeight (N := N) (D := D)
  have l1 : ∀ pv, totWeight 2 pv * ‖Ψ pv‖ ^ 2 ≤
      totWeight 2 pv * ((1 + kSq (pv 0)) * ‖Ψ pv‖ ^ 2) := fun pv => by
    have := kSq_nonneg (pv 0); have := hw1 pv
    nlinarith [sq_nonneg ‖Ψ pv‖, mul_nonneg (kSq_nonneg (pv 0)) (sq_nonneg ‖Ψ pv‖)]
  have l2 : ∀ pv, totWeight 2 pv * (√(kSq (pv 0)) * ‖Ψ pv‖) ^ 2 ≤
      totWeight 2 pv * ((1 + kSq (pv 0)) * ‖Ψ pv‖ ^ 2) := fun pv => by
    rw [mul_pow, Real.sq_sqrt (kSq_nonneg _)]
    have := hw1 pv
    nlinarith [sq_nonneg ‖Ψ pv‖]
  have l3 : ∀ pv, (1 + kSq (pv 0)) * ‖Ψ pv‖ ^ 2 ≤
      totWeight 2 pv * ((1 + kSq (pv 0)) * ‖Ψ pv‖ ^ 2) := fun pv =>
    le_mul_of_one_le_left (mul_nonneg (bracket_pos _).le (sq_nonneg _)) (hw1 pv)
  have l4 : ∀ pv, ‖Ψ pv‖ ^ 2 ≤ (1 + kSq (pv 0)) * ‖Ψ pv‖ ^ 2 := fun pv =>
    le_mul_of_one_le_left (sq_nonneg _) (one_le_bracket _)
  have n1 : ∀ pv, 0 ≤ totWeight 2 pv * ‖Ψ pv‖ ^ 2 := fun pv =>
    mul_nonneg (zero_le_one.trans (hw1 pv)) (sq_nonneg _)
  have n2 : ∀ pv, 0 ≤ totWeight 2 pv * (√(kSq (pv 0)) * ‖Ψ pv‖) ^ 2 := fun pv =>
    mul_nonneg (zero_le_one.trans (hw1 pv)) (sq_nonneg _)
  have s1 := Summable.of_nonneg_of_le n1 l1 hs
  have s2 := Summable.of_nonneg_of_le n2 l2 hs
  have s3 := Summable.of_nonneg_of_le (fun pv => mul_nonneg (bracket_pos _).le (sq_nonneg _))
    l3 hs
  refine ⟨s1, ((Summable.tsum_le_tsum l1 s1 hs).trans hb), s2,
    ((Summable.tsum_le_tsum l2 s2 hs).trans hb), s3,
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) l4 s3⟩

omit [NeZero N] in
theorem normH12Sq_nonneg' {Ψ : Wf N D} (_hΨ : MemH12 Ψ) : 0 ≤ normH12Sq Ψ :=
  du_normH12Sq_nonneg Ψ

/-! ## Pairings controlled by `rhoAbs` -/

/-- A pairing bounded termwise by `K α(p⃗) β(p⃗ + k e₁)` is bounded by `K · rhoAbs α β k / N`. -/
theorem qb_norm_tsum_le {F : (Fin N → Mom D) → ℂ} {α β : (Fin N → Mom D) → ℝ} {K : ℝ}
    {m : Mom D} (hαβ : Summable fun pv => α pv * β (Function.update pv 0 (pv 0 + m)))
    (hF : ∀ pv, ‖F pv‖ ≤ K * (α pv * β (Function.update pv 0 (pv 0 + m)))) :
    Summable (fun pv => ‖F pv‖) ∧ ‖∑' pv, F pv‖ ≤ K * (rhoAbs α β m / N) := by
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF (hαβ.mul_left K)
  refine ⟨hs, (norm_tsum_le_tsum_norm hs).trans ((Summable.tsum_le_tsum hF hs
    (hαβ.mul_left K)).trans_eq ?_)⟩
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [tsum_mul_left, rhoAbs]
  field_simp

/-- `rhoAbs_bound` at `s = s₁ = s₂ = 2` (`D ≤ 3`). -/
theorem qb_rho_bound (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ α β : (Fin N → Mom D) → ℝ, (∀ pv, 0 ≤ α pv) → (∀ pv, 0 ≤ β pv) →
      Summable (fun pv => totWeight 2 pv * α pv ^ 2) →
      Summable (fun pv => totWeight 2 pv * β pv ^ 2) →
      (∀ m, Summable fun pv => α pv * β (Function.update pv 0 (pv 0 + m))) ∧
      Summable (fun m => (1 + kSq m ^ 2) * rhoAbs α β m ^ 2) ∧
      ∑' m, (1 + kSq m ^ 2) * rhoAbs α β m ^ 2 ≤ C * totNormSq 2 α * totNormSq 2 β := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  exact_mod_cast rhoAbs_bound (N := N) (D := D) (s := 2) (s₁ := 2) (s₂ := 2)
    (by norm_num) (by norm_num) (by push_cast; linarith)

/-! ## The kinetic part -/

/-- The kinetic part of `Q`: `∑_{p⃗} (k·p₁)(k·(p₁+k)) conj â(p⃗) b̂(p⃗ + k e₁)`. -/
noncomputable def qKin (a b : Wf N D) : Fn D := fun m =>
  ∑' pv, ((kDot m (pv 0) * kDot m (pv 0 + m) : ℝ) : ℂ)
    * (conj (a pv) * b (Function.update pv 0 (pv 0 + m)))

/-- The interaction part of `Q`:
`∑_{p⃗} ∑_q V̂(q) (k·q) conj â(p⃗) b̂(p₁ + k - q, p₂ + q, p₃, …)`. -/
noncomputable def qVee (V : Fn D) (a b : Wf N D) : Fn D := fun m =>
  ∑' pv, ∑' q, V q * (kDot m q : ℂ) * (conj (a pv) *
    b (Function.update (Function.update pv 0 (pv 0 + m - q)) 1 (pv 1 + q)))

theorem qPsi_eq_qKin_qVee (V : Fn D) (Ψ : Wf N D) :
    qPsi V Ψ = fun m => -4 * (N : ℂ) * qKin Ψ Ψ m
      - 2 * (N : ℂ) * ((N : ℂ) - 1) * qVee V Ψ Ψ m := rfl

/-- The termwise bound for `qKin`. -/
theorem qb_norm_qKin_term (a b : Wf N D) (m : Mom D) (pv : Fin N → Mom D) :
    ‖((kDot m (pv 0) * kDot m (pv 0 + m) : ℝ) : ℂ)
      * (conj (a pv) * b (Function.update pv 0 (pv 0 + m)))‖ ≤
    kSq m * ((√(kSq (pv 0)) * ‖a pv‖) * (fun r : Fin N → Mom D => √(kSq (r 0)) * ‖b r‖)
      (Function.update pv 0 (pv 0 + m))) := by
  simp only [Function.update_self, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_conj]
  have h1 := abs_kDot_le m (pv 0)
  have h2 := abs_kDot_le m (pv 0 + m)
  have hm := Real.mul_self_sqrt (kSq_nonneg m)
  have := norm_nonneg (a pv)
  have := norm_nonneg (b (Function.update pv 0 (pv 0 + m)))
  calc |kDot m (pv 0)| * |kDot m (pv 0 + m)| * (‖a pv‖ * ‖b (Function.update pv 0 (pv 0 + m))‖)
      ≤ (√(kSq m) * √(kSq (pv 0))) * (√(kSq m) * √(kSq (pv 0 + m)))
          * (‖a pv‖ * ‖b (Function.update pv 0 (pv 0 + m))‖) := by
        gcongr
    _ = (√(kSq m) * √(kSq m)) * ((√(kSq (pv 0)) * ‖a pv‖)
          * (√(kSq (pv 0 + m)) * ‖b (Function.update pv 0 (pv 0 + m))‖)) := by ring
    _ = _ := by rw [hm]

/-- **The kinetic part of Lemma 3.5 (3.3)**: `‖Q_kin(a,b)‖²₂ ≤ C ‖a‖²_{H¹₂} ‖b‖²_{H¹₂}`, with
the pairing series absolutely convergent. -/
theorem qKin_bound (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ a b : Wf N D, MemH12 a → MemH12 b →
      (∀ m, Summable fun pv => ‖((kDot m (pv 0) * kDot m (pv 0 + m) : ℝ) : ℂ)
        * (conj (a pv) * b (Function.update pv 0 (pv 0 + m)))‖) ∧
      MemL2 (qKin a b) ∧ normL2Sq (qKin a b) ≤ C * normH12Sq a * normH12Sq b := by
  obtain ⟨C, hC, hb⟩ := qb_rho_bound (N := N) hD
  refine ⟨4 * C, by positivity, fun a b ha hb' => ?_⟩
  obtain ⟨-, -, sa, na, -, -⟩ := qb_summable_parts ha
  obtain ⟨-, -, sb, nb, -, -⟩ := qb_summable_parts hb'
  obtain ⟨hpt, hsm, hle⟩ := hb (fun pv => √(kSq (pv 0)) * ‖a pv‖)
    (fun pv => √(kSq (pv 0)) * ‖b pv‖) (fun _ => by positivity) (fun _ => by positivity) sa sb
  have hterm : ∀ m, Summable (fun pv => ‖((kDot m (pv 0) * kDot m (pv 0 + m) : ℝ) : ℂ)
        * (conj (a pv) * b (Function.update pv 0 (pv 0 + m)))‖) ∧
      ‖qKin a b m‖ ≤ kSq m * (rhoAbs (fun pv => √(kSq (pv 0)) * ‖a pv‖)
        (fun pv => √(kSq (pv 0)) * ‖b pv‖) m / N) := fun m =>
    qb_norm_tsum_le (F := fun pv => ((kDot m (pv 0) * kDot m (pv 0 + m) : ℝ) : ℂ)
        * (conj (a pv) * b (Function.update pv 0 (pv 0 + m))))
      (α := fun pv => √(kSq (pv 0)) * ‖a pv‖) (β := fun pv => √(kSq (pv 0)) * ‖b pv‖)
      (hpt m) (qb_norm_qKin_term a b m)
  refine ⟨fun m => (hterm m).1, ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hpt2 : ∀ m, ‖qKin a b m‖ ^ 2 ≤ (1 + kSq m ^ 2) *
      rhoAbs (fun pv => √(kSq (pv 0)) * ‖a pv‖) (fun pv => √(kSq (pv 0)) * ‖b pv‖) m ^ 2 := by
    intro m
    set R := rhoAbs (fun pv => √(kSq (pv 0)) * ‖a pv‖) (fun pv => √(kSq (pv 0)) * ‖b pv‖) m
    have hR0 : 0 ≤ R := by
      simp only [R, rhoAbs]
      exact mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun pv => by positivity)
    have h1 : ‖qKin a b m‖ ≤ kSq m * (R / N) := (hterm m).2
    have h2 : R / N ≤ R := div_le_self hR0 hN1
    have h3 : ‖qKin a b m‖ ≤ kSq m * R :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (kSq_nonneg m))
    have h4 : ‖qKin a b m‖ ^ 2 ≤ (kSq m * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    nlinarith [sq_nonneg R, sq_nonneg (kSq m)]
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt2 hsm
  refine ⟨hs, (Summable.tsum_le_tsum hpt2 hs hsm).trans (hle.trans ?_)⟩
  have h0a : 0 ≤ totNormSq 2 (fun pv => √(kSq (pv 0)) * ‖a pv‖) :=
    tsum_nonneg fun pv => mul_nonneg (zero_le_one.trans (qb_one_le_totWeight pv)) (sq_nonneg _)
  calc C * totNormSq 2 (fun pv => √(kSq (pv 0)) * ‖a pv‖)
        * totNormSq 2 (fun pv => √(kSq (pv 0)) * ‖b pv‖)
      ≤ C * (2 * normH12Sq a) * (2 * normH12Sq b) := by
        have h0b : 0 ≤ totNormSq 2 (fun pv => √(kSq (pv 0)) * ‖b pv‖) :=
          tsum_nonneg fun pv => mul_nonneg (zero_le_one.trans (qb_one_le_totWeight pv))
            (sq_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left na hC) nb h0b
          (mul_nonneg hC (h0a.trans na))
    _ = 4 * C * normH12Sq a * normH12Sq b := by ring

/-! ## The interaction part -/

/-- The coefficients `(k·r₁) ĉ(r⃗)` (that is `-i k·∇₁ c`). -/
noncomputable def qbDm (m : Mom D) (c : Wf N D) : Wf N D := fun r => (kDot m (r 0) : ℂ) * c r

/-- The inner sum of `qVee`: `J(p⃗) = ∑_q V̂(q) (k·q) b̂(p₁ + k - q, p₂ + q, …)`. -/
noncomputable def qbJ (V : Fn D) (b : Wf N D) (m : Mom D) (pv : Fin N → Mom D) : ℂ :=
  ∑' q, V q * (kDot m q : ℂ) * b (Function.update (Function.update pv 0 (pv 0 + m - q)) 1
    (pv 1 + q))

theorem qVee_eq_qbJ (V : Fn D) (a b : Wf N D) (m : Mom D) :
    qVee V a b m = ∑' pv, conj (a pv) * qbJ V b m pv := by
  refine tsum_congr fun pv => ?_
  rw [qbJ, ← tsum_mul_left]
  refine tsum_congr fun q => ?_
  ring

/-- `‖(k·r₁) c‖² ≤ |k|² (1 + |r₁|²) |c|²`: `qbDm m c ∈ L²` for `c` in `H¹` in `r₁`. -/
theorem qb_memL2N_qbDm (m : Mom D) {c : Wf N D}
    (hc : Summable fun r => (1 + kSq (r 0)) * ‖c r‖ ^ 2) : MemL2N (qbDm m c) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun r => ?_) (hc.mul_left (kSq m))
  rw [qbDm, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have h := abs_kDot_le m (r 0)
  have h2 : kDot m (r 0) ^ 2 ≤ kSq m * kSq (r 0) := by
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt (kSq_nonneg _), Real.sq_sqrt (kSq_nonneg _)] at this
  have := kSq_nonneg m
  have := sq_nonneg ‖c r‖
  nlinarith [mul_nonneg this (sq_nonneg ‖c r‖)]

section Vee

variable (h01 : (1 : Fin N) ≠ 0)
include h01

theorem qb_vonShift_shift (q m : Mom D) (pv : Fin N → Mom D) :
    vonShift q (Function.update pv 0 (pv 0 + m)) =
      Function.update (Function.update pv 0 (pv 0 + m - q)) 1 (pv 1 + q) := by
  simp only [vonShift, Function.update_self, Function.update_idem,
    Function.update_of_ne h01]

theorem qb_vonShift_comm (q m : Mom D) (r : Fin N → Mom D) :
    vonShift q (Function.update r 0 (r 0 + m)) =
      Function.update (vonShift q r) 0 (vonShift q r 0 + m) := by
  funext i
  simp only [vonShift, Function.update_apply]
  by_cases h0 : i = 0
  · subst h0; simp [h01.symm]; abel
  · by_cases h1 : i = 1
    · subst h1; simp [h01]
    · simp [h0, h1]

/-- `𝒱` commutes with the shift `p₁ ↦ p₁ + k`. -/
theorem qb_vonOp_shift (V : Fn D) (c : Wf N D) (m : Mom D) (pv : Fin N → Mom D) :
    vonOp V c (Function.update pv 0 (pv 0 + m)) =
      vonOp V (fun r => c (Function.update r 0 (r 0 + m))) pv := by
  simp only [vonOp, qb_vonShift_comm h01]

/-- `J(p⃗) = (k·p₁') (𝒱 b)(p⃗') - (𝒱 ((k·r₁) b))(p⃗')`, `p⃗' = p⃗ + k e₁`, with the series
absolutely convergent. -/
theorem qb_J_eq {V : Fn D} (hV : MemL2 V) {m : Mom D} {b : Wf N D} (hb : MemL2N b)
    (hDb : MemL2N (qbDm m b)) (pv : Fin N → Mom D) :
    Summable (fun q => V q * (kDot m q : ℂ) * b (Function.update (Function.update pv 0
      (pv 0 + m - q)) 1 (pv 1 + q))) ∧
    qbJ V b m pv = (kDot m (pv 0 + m) : ℂ) * vonOp V b (Function.update pv 0 (pv 0 + m))
      - vonOp V (qbDm m b) (Function.update pv 0 (pv 0 + m)) := by
  set pv' := Function.update pv 0 (pv 0 + m)
  have h1 := von_summable h01 hV hb pv'
  have h2 := von_summable h01 hV hDb pv'
  have hterm : ∀ q, V q * (kDot m q : ℂ) * b (Function.update (Function.update pv 0
      (pv 0 + m - q)) 1 (pv 1 + q)) =
      (kDot m (pv 0 + m) : ℂ) * (V q * b (vonShift q pv')) - V q * qbDm m b (vonShift q pv') := by
    intro q
    rw [qb_vonShift_shift h01, qbDm]
    have h0 : (Function.update (Function.update pv 0 (pv 0 + m - q)) 1 (pv 1 + q)) 0
        = pv 0 + m - q := by
      rw [Function.update_of_ne h01.symm, Function.update_self]
    rw [h0, ← qb_kDot_sub m (pv 0 + m) q]
    push_cast
    ring
  have hs : Summable fun q => (kDot m (pv 0 + m) : ℂ) * (V q * b (vonShift q pv'))
      - V q * qbDm m b (vonShift q pv') := (h1.mul_left _).sub h2
  refine ⟨hs.congr fun q => (hterm q).symm, ?_⟩
  rw [qbJ, tsum_congr hterm, (h1.mul_left _).tsum_sub h2, tsum_mul_left]
  rfl

/-- `J` is additive in `b`. -/
theorem qb_J_sub {V : Fn D} (hV : MemL2 V) (m : Mom D) {b b' : Wf N D}
    (hb : Summable fun r => (1 + kSq (r 0)) * ‖b r‖ ^ 2)
    (hb' : Summable fun r => (1 + kSq (r 0)) * ‖b' r‖ ^ 2) (pv : Fin N → Mom D) :
    qbJ V (b - b') m pv = qbJ V b m pv - qbJ V b' m pv := by
  have hl : ∀ c : Wf N D, Summable (fun r => (1 + kSq (r 0)) * ‖c r‖ ^ 2) → MemL2N c :=
    fun c hc => Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun r => le_mul_of_one_le_left (sq_nonneg _) (one_le_bracket _)) hc
  have s1 := (qb_J_eq h01 hV (hl b hb) (qb_memL2N_qbDm m hb) pv).1
  have s2 := (qb_J_eq h01 hV (hl b' hb') (qb_memL2N_qbDm m hb') pv).1
  rw [qbJ, qbJ, qbJ, ← s1.tsum_sub s2]
  refine tsum_congr fun q => ?_
  simp only [Pi.sub_apply]
  ring

section Bound

variable {V : Fn D} (hreal : ∀ q, conj (V q) = V q) (heven : ∀ q, V (-q) = V q)
  (hV : MemL2 V) {Cf : ℝ} (hCf0 : 0 ≤ Cf) (hCf : VoFormBound V Cf)
include hreal heven hV hCf0 hCf

/-- `‖⟨𝒫⟩² 𝒱 b‖²₂ ≤ 2 C ‖b‖²_{H¹₂}`. -/
theorem qb_vonOp_weight {b : Wf N D} (hb : MemH12 b) :
    Summable (fun pv => totWeight 2 pv * ‖vonOp V b pv‖ ^ 2) ∧
      totNormSq 2 (fun pv => ‖vonOp V b pv‖) ≤ 2 * Cf * normH12Sq b := by
  obtain ⟨hs, hle⟩ := qb_summable_weight hb
  obtain ⟨h1, h2⟩ := von_bound h01 hreal heven hV hCf0 hCf (W := totWeight 2)
    (fun r => zero_lt_one.trans_le (qb_one_le_totWeight r))
    (fun q r => by rw [totWeight, totWeight, totalMom_vonShift h01]) hs
  refine ⟨h1, h2.trans ?_⟩
  have := mul_le_mul_of_nonneg_left hle hCf0
  linarith

/-- **The interaction part of Lemma 3.5 (3.3)**: for `D ≤ 3`, `N ≥ 2` and `V̂` real, even, in
`ℓ²` with the form bound, `‖Q_ee(a,b)‖²₂ ≤ C ‖a‖²_{H¹₂} ‖b‖²_{H¹₂}`, with the pairing series
absolutely convergent. -/
theorem qVee_bound (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ a b : Wf N D, MemH12 a → MemH12 b →
      (∀ m, Summable fun pv => conj (a pv) * qbJ V b m pv) ∧
      MemL2 (qVee V a b) ∧ normL2Sq (qVee V a b) ≤ C * normH12Sq a * normH12Sq b := by
  obtain ⟨Cb, hCb, hrb⟩ := qb_rho_bound (N := N) hD
  refine ⟨36 * Cb * Cf, by positivity, fun a b ha hb => ?_⟩
  obtain ⟨sa1, na1, sa2, na2, sa3, la⟩ := qb_summable_parts ha
  obtain ⟨sb1, nb1, sb2, nb2, sb3, lb⟩ := qb_summable_parts hb
  obtain ⟨sVa, nVa⟩ := qb_vonOp_weight h01 hreal heven hV hCf0 hCf ha
  obtain ⟨sVb, nVb⟩ := qb_vonOp_weight h01 hreal heven hV hCf0 hCf hb
  set α1 : (Fin N → Mom D) → ℝ := fun pv => ‖a pv‖ with hα1
  set α2 : (Fin N → Mom D) → ℝ := fun pv => √(kSq (pv 0)) * ‖a pv‖ with hα2
  set αV : (Fin N → Mom D) → ℝ := fun pv => ‖vonOp V a pv‖ with hαV
  set β2 : (Fin N → Mom D) → ℝ := fun pv => √(kSq (pv 0)) * ‖b pv‖ with hβ2
  set βV : (Fin N → Mom D) → ℝ := fun pv => ‖vonOp V b pv‖ with hβV
  obtain ⟨p1, r1, l1⟩ := hrb α1 βV (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) sa1 sVb
  obtain ⟨p2, r2, l2⟩ := hrb α2 βV (fun _ => by positivity) (fun _ => norm_nonneg _) sa2 sVb
  obtain ⟨p3, r3, l3⟩ := hrb αV β2 (fun _ => norm_nonneg _) (fun _ => by positivity) sVa sb2
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans_le hN1
  -- the formula and the pointwise bound
  have key : ∀ m, Summable (fun pv => conj (a pv) * qbJ V b m pv) ∧
      ‖qVee V a b m‖ ≤ kSq m * rhoAbs α1 βV m + √(kSq m) * rhoAbs α2 βV m
        + √(kSq m) * rhoAbs αV β2 m := by
    intro m
    set c : Wf N D := fun r => qbDm m b (Function.update r 0 (r 0 + m)) with hc
    have hDb := qb_memL2N_qbDm m sb3
    have hcL : MemL2N c := ((shiftFirst m).summable_iff (f := fun r => ‖qbDm m b r‖ ^ 2)).mpr hDb
    obtain ⟨sy1, sy2, hsym⟩ := von_sym h01 hreal heven hV hCf0 hCf sa3 hcL
    set X : (Fin N → Mom D) → ℂ := fun pv =>
      conj (a pv) * ((kDot m (pv 0 + m) : ℂ) * vonOp V b (Function.update pv 0 (pv 0 + m)))
      with hX
    set Y : (Fin N → Mom D) → ℂ := fun pv => conj (a pv) * vonOp V c pv with hY
    have hXb : ∀ pv, ‖X pv‖ ≤ √(kSq m) * (α2 pv * βV (Function.update pv 0 (pv 0 + m)))
        + kSq m * (α1 pv * βV (Function.update pv 0 (pv 0 + m))) := by
      intro pv
      simp only [hX, hα1, hα2, hβV, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs]
      have hk : |kDot m (pv 0 + m)| ≤ √(kSq m) * (√(kSq (pv 0)) + √(kSq m)) :=
        (abs_kDot_le m _).trans (mul_le_mul_of_nonneg_left (sqrt_kSq_add_le _ _)
          (Real.sqrt_nonneg _))
      have hm := Real.mul_self_sqrt (kSq_nonneg m)
      have h0 : 0 ≤ ‖a pv‖ * ‖vonOp V b (Function.update pv 0 (pv 0 + m))‖ := by positivity
      calc ‖a pv‖ * (|kDot m (pv 0 + m)| * ‖vonOp V b (Function.update pv 0 (pv 0 + m))‖)
          = |kDot m (pv 0 + m)| * (‖a pv‖ * ‖vonOp V b (Function.update pv 0 (pv 0 + m))‖) := by
            ring
        _ ≤ √(kSq m) * (√(kSq (pv 0)) + √(kSq m)) *
              (‖a pv‖ * ‖vonOp V b (Function.update pv 0 (pv 0 + m))‖) :=
            mul_le_mul_of_nonneg_right hk h0
        _ = √(kSq m) * (√(kSq (pv 0)) * ‖a pv‖ * ‖vonOp V b (Function.update pv 0 (pv 0 + m))‖)
            + (√(kSq m) * √(kSq m)) * (‖a pv‖ * ‖vonOp V b (Function.update pv 0 (pv 0 + m))‖) := by
            ring
        _ = _ := by rw [hm]
    have hRs : Summable fun pv => √(kSq m) * (α2 pv * βV (Function.update pv 0 (pv 0 + m)))
        + kSq m * (α1 pv * βV (Function.update pv 0 (pv 0 + m))) :=
      ((p2 m).mul_left _).add ((p1 m).mul_left _)
    have hXs : Summable fun pv => ‖X pv‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hXb hRs
    have hYs : Summable fun pv => ‖Y pv‖ := sy1
    have hJ : ∀ pv, conj (a pv) * qbJ V b m pv = X pv - Y pv := fun pv => by
      have e : vonOp V (qbDm m b) (Function.update pv 0 (pv 0 + m)) = vonOp V c pv :=
        qb_vonOp_shift h01 V (qbDm m b) m pv
      rw [(qb_J_eq h01 hV lb hDb pv).2, hX, hY, e]
      ring
    have hsum : Summable fun pv => conj (a pv) * qbJ V b m pv :=
      ((Summable.of_norm hXs).sub (Summable.of_norm hYs)).congr fun pv => (hJ pv).symm
    refine ⟨hsum, ?_⟩
    rw [qVee_eq_qbJ, tsum_congr hJ, (Summable.of_norm hXs).tsum_sub (Summable.of_norm hYs), hY,
      hsym]
    -- the two remaining sums
    have hT1 : ‖∑' pv, X pv‖ ≤ kSq m * rhoAbs α1 βV m + √(kSq m) * rhoAbs α2 βV m := by
      refine (norm_tsum_le_tsum_norm hXs).trans ((Summable.tsum_le_tsum hXb hXs hRs).trans ?_)
      rw [((p2 m).mul_left _).tsum_add ((p1 m).mul_left _), tsum_mul_left, tsum_mul_left]
      have e1 : ∑' pv, α1 pv * βV (Function.update pv 0 (pv 0 + m)) = rhoAbs α1 βV m / N := by
        rw [rhoAbs]; field_simp
      have e2 : ∑' pv, α2 pv * βV (Function.update pv 0 (pv 0 + m)) = rhoAbs α2 βV m / N := by
        rw [rhoAbs]; field_simp
      have hR1 : 0 ≤ rhoAbs α1 βV m := mul_nonneg hN0.le (tsum_nonneg fun pv => by positivity)
      have hR2 : 0 ≤ rhoAbs α2 βV m := mul_nonneg hN0.le (tsum_nonneg fun pv => by positivity)
      rw [e1, e2]
      have := div_le_self hR1 hN1
      have := div_le_self hR2 hN1
      have := kSq_nonneg m
      have := Real.sqrt_nonneg (kSq m)
      nlinarith
    have hT2 : ‖∑' pv, conj (vonOp V a pv) * c pv‖ ≤ √(kSq m) * rhoAbs αV β2 m := by
      have hb2 : ∀ pv, ‖conj (vonOp V a pv) * c pv‖ ≤
          √(kSq m) * (αV pv * β2 (Function.update pv 0 (pv 0 + m))) := by
        intro pv
        simp only [hc, qbDm, hαV, hβ2, Function.update_self, norm_mul, Complex.norm_conj,
          Complex.norm_real, Real.norm_eq_abs]
        have hk := abs_kDot_le m (pv 0 + m)
        have h0 : 0 ≤ ‖vonOp V a pv‖ * ‖b (Function.update pv 0 (pv 0 + m))‖ := by positivity
        calc ‖vonOp V a pv‖ * (|kDot m (pv 0 + m)| * ‖b (Function.update pv 0 (pv 0 + m))‖)
            = |kDot m (pv 0 + m)| * (‖vonOp V a pv‖ * ‖b (Function.update pv 0 (pv 0 + m))‖) := by
              ring
          _ ≤ √(kSq m) * √(kSq (pv 0 + m)) *
                (‖vonOp V a pv‖ * ‖b (Function.update pv 0 (pv 0 + m))‖) :=
              mul_le_mul_of_nonneg_right hk h0
          _ = _ := by ring
      have h := qb_norm_tsum_le (F := fun pv => conj (vonOp V a pv) * c pv) (α := αV) (β := β2)
        (p3 m) hb2
      have hR3 : 0 ≤ rhoAbs αV β2 m := mul_nonneg hN0.le (tsum_nonneg fun pv => by positivity)
      exact h.2.trans (mul_le_mul_of_nonneg_left (div_le_self hR3 hN1) (Real.sqrt_nonneg _))
    exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨fun m => (key m).1, ?_⟩
  -- the `L²` bound
  have hpt : ∀ m, ‖qVee V a b m‖ ^ 2 ≤ 3 * ((1 + kSq m ^ 2) * rhoAbs α1 βV m ^ 2)
      + 3 * ((1 + kSq m ^ 2) * rhoAbs α2 βV m ^ 2)
      + 3 * ((1 + kSq m ^ 2) * rhoAbs αV β2 m ^ 2) := by
    intro m
    have h := (key m).2
    have hk := kSq_nonneg m
    have hs := Real.sq_sqrt hk
    have hR1 : 0 ≤ rhoAbs α1 βV m := mul_nonneg hN0.le (tsum_nonneg fun pv => by positivity)
    have hR2 : 0 ≤ rhoAbs α2 βV m := mul_nonneg hN0.le (tsum_nonneg fun pv => by positivity)
    have hR3 : 0 ≤ rhoAbs αV β2 m := mul_nonneg hN0.le (tsum_nonneg fun pv => by positivity)
    set x := kSq m * rhoAbs α1 βV m
    set y := √(kSq m) * rhoAbs α2 βV m
    set z := √(kSq m) * rhoAbs αV β2 m
    have h2 : ‖qVee V a b m‖ ^ 2 ≤ (x + y + z) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    have h3 : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
      nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
    have hy : y ^ 2 = kSq m * rhoAbs α2 βV m ^ 2 := by simp only [y]; rw [mul_pow, hs]
    have hz : z ^ 2 = kSq m * rhoAbs αV β2 m ^ 2 := by simp only [z]; rw [mul_pow, hs]
    have hx : x ^ 2 = kSq m ^ 2 * rhoAbs α1 βV m ^ 2 := by simp only [x]; rw [mul_pow]
    have hk1 : kSq m ≤ 1 + kSq m ^ 2 := by nlinarith [sq_nonneg (kSq m - 1)]
    have hk2 : kSq m ^ 2 ≤ 1 + kSq m ^ 2 := by linarith
    have a1 := mul_le_mul_of_nonneg_right hk2 (sq_nonneg (rhoAbs α1 βV m))
    have a2 := mul_le_mul_of_nonneg_right hk1 (sq_nonneg (rhoAbs α2 βV m))
    have a3 := mul_le_mul_of_nonneg_right hk1 (sq_nonneg (rhoAbs αV β2 m))
    nlinarith
  have hR : Summable fun m => 3 * ((1 + kSq m ^ 2) * rhoAbs α1 βV m ^ 2)
      + 3 * ((1 + kSq m ^ 2) * rhoAbs α2 βV m ^ 2)
      + 3 * ((1 + kSq m ^ 2) * rhoAbs αV β2 m ^ 2) :=
    ((r1.mul_left 3).add (r2.mul_left 3)).add (r3.mul_left 3)
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt hR
  refine ⟨hs, (Summable.tsum_le_tsum hpt hs hR).trans ?_⟩
  rw [((r1.mul_left 3).add (r2.mul_left 3)).tsum_add (r3.mul_left 3),
    (r1.mul_left 3).tsum_add (r2.mul_left 3), tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have t0 : ∀ f : (Fin N → Mom D) → ℝ, 0 ≤ totNormSq 2 f := fun f =>
    tsum_nonneg fun pv => mul_nonneg (zero_le_one.trans (qb_one_le_totWeight pv)) (sq_nonneg _)
  have hA := normH12Sq_nonneg' ha
  have hB := normH12Sq_nonneg' hb
  have b1 : Cb * totNormSq 2 α1 * totNormSq 2 βV ≤
      Cb * (2 * normH12Sq a) * (2 * Cf * normH12Sq b) :=
    mul_le_mul (mul_le_mul_of_nonneg_left na1 hCb) nVb (t0 _) (by positivity)
  have b2 : Cb * totNormSq 2 α2 * totNormSq 2 βV ≤
      Cb * (2 * normH12Sq a) * (2 * Cf * normH12Sq b) :=
    mul_le_mul (mul_le_mul_of_nonneg_left na2 hCb) nVb (t0 _) (by positivity)
  have b3 : Cb * totNormSq 2 αV * totNormSq 2 β2 ≤
      Cb * (2 * Cf * normH12Sq a) * (2 * normH12Sq b) :=
    mul_le_mul (mul_le_mul_of_nonneg_left nVa hCb) nb2 (t0 _) (by positivity)
  nlinarith

end Bound

end Vee

/-! ## Additivity -/

omit [NeZero N] in
theorem _root_.QM.ManyBody.Torus.MemH12.sub {a b : Wf N D} (ha : MemH12 a) (hb : MemH12 b) : MemH12 (a - b) :=
  summable_weighted_sub (w := fun pv => (1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv))
    (fun pv => mul_nonneg (by have := kSq_nonneg (totalMom pv); positivity)
      (by linarith [kSqN_nonneg pv])) ha hb

theorem qKin_sub_left {a a' b : Wf N D} (m : Mom D)
    (h : Summable fun pv => ‖((kDot m (pv 0) * kDot m (pv 0 + m) : ℝ) : ℂ)
        * (conj (a pv) * b (Function.update pv 0 (pv 0 + m)))‖)
    (h' : Summable fun pv => ‖((kDot m (pv 0) * kDot m (pv 0 + m) : ℝ) : ℂ)
        * (conj (a' pv) * b (Function.update pv 0 (pv 0 + m)))‖) :
    qKin (a - a') b m = qKin a b m - qKin a' b m := by
  rw [qKin, qKin, qKin, ← (Summable.of_norm h).tsum_sub (Summable.of_norm h')]
  refine tsum_congr fun pv => ?_
  simp only [Pi.sub_apply, map_sub]
  ring

theorem qKin_sub_right {a b b' : Wf N D} (m : Mom D)
    (h : Summable fun pv => ‖((kDot m (pv 0) * kDot m (pv 0 + m) : ℝ) : ℂ)
        * (conj (a pv) * b (Function.update pv 0 (pv 0 + m)))‖)
    (h' : Summable fun pv => ‖((kDot m (pv 0) * kDot m (pv 0 + m) : ℝ) : ℂ)
        * (conj (a pv) * b' (Function.update pv 0 (pv 0 + m)))‖) :
    qKin a (b - b') m = qKin a b m - qKin a b' m := by
  rw [qKin, qKin, qKin, ← (Summable.of_norm h).tsum_sub (Summable.of_norm h')]
  refine tsum_congr fun pv => ?_
  simp only [Pi.sub_apply]
  ring

theorem qVee_sub_left (V : Fn D) {a a' b : Wf N D} (m : Mom D)
    (h : Summable fun pv => conj (a pv) * qbJ V b m pv)
    (h' : Summable fun pv => conj (a' pv) * qbJ V b m pv) :
    qVee V (a - a') b m = qVee V a b m - qVee V a' b m := by
  rw [qVee_eq_qbJ, qVee_eq_qbJ, qVee_eq_qbJ, ← h.tsum_sub h']
  refine tsum_congr fun pv => ?_
  simp only [Pi.sub_apply, map_sub]
  ring

theorem qVee_sub_right (h01 : (1 : Fin N) ≠ 0) {V : Fn D} (hV : MemL2 V) {a b b' : Wf N D}
    (m : Mom D) (hb : MemH12 b) (hb' : MemH12 b')
    (h : Summable fun pv => conj (a pv) * qbJ V b m pv)
    (h' : Summable fun pv => conj (a pv) * qbJ V b' m pv) :
    qVee V a (b - b') m = qVee V a b m - qVee V a b' m := by
  rw [qVee_eq_qbJ, qVee_eq_qbJ, qVee_eq_qbJ, ← h.tsum_sub h']
  refine tsum_congr fun pv => ?_
  rw [qb_J_sub h01 hV m (qb_summable_parts hb).2.2.2.2.1 (qb_summable_parts hb').2.2.2.2.1]
  ring

/-! ## Continuity of `Q_{Ψ(t)}` -/

/-- **The `Q`-part of Lemma 3.5 (3.3)**, in a weaker form sufficient for continuity: for `D ≤ 3`
and Assumption 2.1, `‖Q_a - Q_b‖²₂ ≤ C ‖a - b‖²_{H¹₂} (‖a‖²_{H¹₂} + ‖b‖²_{H¹₂})`, and `Q_a ∈ L²`
(the paper bounds by `‖a - b‖ ‖a + b‖`, which implies this). -/
theorem qPsi_lipschitz (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) :
    ∃ C ≥ 0, ∀ a b : Wf N D, MemH12 a → MemH12 b →
      MemL2 (qPsi Vee a) ∧ MemL2 (qPsi Vee a - qPsi Vee b) ∧
      normL2Sq (qPsi Vee a - qPsi Vee b)
        ≤ C * normH12Sq (a - b) * (normH12Sq a + normH12Sq b) := by
  obtain ⟨Ck, hCk, hK⟩ := qKin_bound (N := N) hD
  have hVL : MemL2 Vee := hVee.summable_sq
  obtain ⟨Cf, hCf0, hCf⟩ := hVee.voFormBound
  have hre : ∀ q, conj (Vee q) = Vee q := hVee.real
  -- the interaction constant (zero when `N = 1`)
  obtain ⟨Cv, hCv, hVb⟩ : ∃ Cv ≥ 0, (1 : Fin N) ≠ 0 → ∀ a b : Wf N D, MemH12 a → MemH12 b →
      (∀ m, Summable fun pv => conj (a pv) * qbJ Vee b m pv) ∧
      MemL2 (qVee Vee a b) ∧ normL2Sq (qVee Vee a b) ≤ Cv * normH12Sq a * normH12Sq b := by
    by_cases h01 : (1 : Fin N) = 0
    · exact ⟨0, le_rfl, fun h => absurd h01 h⟩
    · obtain ⟨Cv, hCv, hb⟩ := qVee_bound h01 hre hVee.even hVL hCf0 hCf hD
      exact ⟨Cv, hCv, fun _ => hb⟩
  set c1 : ℂ := -4 * (N : ℂ)
  set c2 : ℂ := -2 * (N : ℂ) * ((N : ℂ) - 1)
  refine ⟨4 * ‖c1‖ ^ 2 * Ck + 4 * ‖c2‖ ^ 2 * Cv, by positivity, fun a b ha hb => ?_⟩
  have hd := ha.sub hb
  have hA := normH12Sq_nonneg' ha
  have hB := normH12Sq_nonneg' hb
  have hδ := normH12Sq_nonneg' hd
  obtain ⟨kaa, kaaL, -⟩ := hK a a ha ha
  obtain ⟨kba, -, -⟩ := hK b a hb ha
  obtain ⟨kbb, -, -⟩ := hK b b hb hb
  obtain ⟨-, k1L, k1b⟩ := hK (a - b) a hd ha
  obtain ⟨-, k2L, k2b⟩ := hK b (a - b) hb hd
  -- the interaction differences, with the coefficient `c2`
  obtain ⟨W, hW, hWL, hWb⟩ : ∃ W : Fn D, (∀ m, c2 * qVee Vee a a m - c2 * qVee Vee b b m =
      c2 * W m) ∧ MemL2 (fun m => c2 * qVee Vee a a m) ∧
      ∑' m, ‖c2 * W m‖ ^ 2 ≤ 2 * ‖c2‖ ^ 2 * Cv * normH12Sq (a - b) * (normH12Sq a + normH12Sq b)
        := by
    by_cases h01 : (1 : Fin N) = 0
    · have hc2 : c2 = 0 := by
        simp only [c2, qb_eq_one_of_one_eq_zero h01, Nat.cast_one, sub_self, mul_zero]
      refine ⟨0, fun m => by simp [hc2], by simp [hc2, MemL2], ?_⟩
      simp only [hc2, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, tsum_zero]
      positivity
    · obtain ⟨vaa, vaaL, -⟩ := hVb h01 a a ha ha
      obtain ⟨vba, -, -⟩ := hVb h01 b a hb ha
      obtain ⟨vbb, -, -⟩ := hVb h01 b b hb hb
      obtain ⟨-, v1L, v1b⟩ := hVb h01 (a - b) a hd ha
      obtain ⟨-, v2L, v2b⟩ := hVb h01 b (a - b) hb hd
      refine ⟨fun m => qVee Vee (a - b) a m + qVee Vee b (a - b) m, fun m => ?_, ?_, ?_⟩
      · change c2 * qVee Vee a a m - c2 * qVee Vee b b m =
          c2 * (qVee Vee (a - b) a m + qVee Vee b (a - b) m)
        rw [qVee_sub_left Vee m (vaa m) (vba m), qVee_sub_right h01 hVL m ha hb (vba m) (vbb m)]
        ring
      · simpa [MemL2, norm_mul, mul_pow] using vaaL.mul_left (‖c2‖ ^ 2)
      · have hpt : ∀ m, ‖c2 * (qVee Vee (a - b) a m + qVee Vee b (a - b) m)‖ ^ 2 ≤
            ‖c2‖ ^ 2 * (2 * ‖qVee Vee (a - b) a m‖ ^ 2 + 2 * ‖qVee Vee b (a - b) m‖ ^ 2) := by
          intro m
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_left (norm_add_sq_le _ _) (sq_nonneg _)
        have hR := ((v1L.mul_left 2).add (v2L.mul_left 2)).mul_left (‖c2‖ ^ 2)
        refine (Summable.tsum_le_tsum hpt (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt hR)
          hR).trans ?_
        rw [tsum_mul_left, (v1L.mul_left 2).tsum_add (v2L.mul_left 2), tsum_mul_left,
          tsum_mul_left]
        have e1 : normL2Sq (qVee Vee (a - b) a) = ∑' m, ‖qVee Vee (a - b) a m‖ ^ 2 := rfl
        have e2 : normL2Sq (qVee Vee b (a - b)) = ∑' m, ‖qVee Vee b (a - b) m‖ ^ 2 := rfl
        rw [← e1, ← e2]
        have := sq_nonneg ‖c2‖
        nlinarith [mul_le_mul_of_nonneg_left (v1b.trans_eq (by ring) :
            normL2Sq (qVee Vee (a - b) a) ≤ Cv * normH12Sq (a - b) * normH12Sq a)
            (sq_nonneg ‖c2‖), mul_le_mul_of_nonneg_left (v2b.trans_eq (by ring) :
            normL2Sq (qVee Vee b (a - b)) ≤ Cv * normH12Sq (a - b) * normH12Sq b)
            (sq_nonneg ‖c2‖), mul_nonneg hCv (mul_nonneg hδ hA), mul_nonneg hCv (mul_nonneg hδ hB)]
  -- the kinetic differences
  have hkin : ∀ m, qKin a a m - qKin b b m = qKin (a - b) a m + qKin b (a - b) m := fun m => by
    rw [qKin_sub_left m (kaa m) (kba m), qKin_sub_right m (kba m) (kbb m)]
    ring
  have hQ : ∀ m, (qPsi Vee a - qPsi Vee b) m =
      c1 * (qKin (a - b) a m + qKin b (a - b) m) + c2 * W m := fun m => by
    simp only [Pi.sub_apply, qPsi_eq_qKin_qVee]
    rw [← hW m, ← hkin m]
    ring
  have hQa : MemL2 (qPsi Vee a) := by
    have h1 : MemL2 (fun m => c1 * qKin a a m) := by
      simpa [MemL2, norm_mul, mul_pow] using kaaL.mul_left (‖c1‖ ^ 2)
    have h2 := qb_memL2_add h1 hWL
    have e : qPsi Vee a = (fun m => c1 * qKin a a m) + fun m => c2 * qVee Vee a a m := by
      funext m
      simp only [qPsi_eq_qKin_qVee, Pi.add_apply, c1, c2]
      ring
    rw [e]
    exact h2
  have hpt : ∀ m, ‖(qPsi Vee a - qPsi Vee b) m‖ ^ 2 ≤
      4 * ‖c1‖ ^ 2 * (‖qKin (a - b) a m‖ ^ 2 + ‖qKin b (a - b) m‖ ^ 2) + 2 * ‖c2 * W m‖ ^ 2 := by
    intro m
    rw [hQ m]
    have h1 := norm_add_sq_le (c1 * (qKin (a - b) a m + qKin b (a - b) m)) (c2 * W m)
    have h2 := norm_add_sq_le (qKin (a - b) a m) (qKin b (a - b) m)
    rw [norm_mul, mul_pow] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖c1‖)]
  have hWs : Summable fun m => ‖c2 * W m‖ ^ 2 := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hWb
    exact hns (by
      have : ∀ m, c2 * W m = c2 * qVee Vee a a m - c2 * qVee Vee b b m := fun m => (hW m).symm
      by_cases h01 : (1 : Fin N) = 0
      · have hc2 : c2 = 0 := by
          simp only [c2, qb_eq_one_of_one_eq_zero h01, Nat.cast_one, sub_self, mul_zero]
        simp [hc2]
      · obtain ⟨-, vbbL, -⟩ := hVb h01 b b hb hb
        have hb2 : MemL2 (fun m => c2 * qVee Vee b b m) := by
          simpa [MemL2, norm_mul, mul_pow] using vbbL.mul_left (‖c2‖ ^ 2)
        exact (qb_memL2_sub hWL hb2).congr fun m => by simp [this])
  have hR : Summable fun m =>
      4 * ‖c1‖ ^ 2 * (‖qKin (a - b) a m‖ ^ 2 + ‖qKin b (a - b) m‖ ^ 2) + 2 * ‖c2 * W m‖ ^ 2 :=
    ((k1L.add k2L).mul_left _).add (hWs.mul_left 2)
  have hsL := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt hR
  refine ⟨hQa, hsL, (Summable.tsum_le_tsum hpt hsL hR).trans ?_⟩
  rw [((k1L.add k2L).mul_left _).tsum_add (hWs.mul_left 2), tsum_mul_left, tsum_mul_left,
    k1L.tsum_add k2L]
  have e1 : normL2Sq (qKin (a - b) a) = ∑' m, ‖qKin (a - b) a m‖ ^ 2 := rfl
  have e2 : normL2Sq (qKin b (a - b)) = ∑' m, ‖qKin b (a - b) m‖ ^ 2 := rfl
  rw [← e1, ← e2]
  have := sq_nonneg ‖c1‖
  have := sq_nonneg ‖c2‖
  nlinarith [mul_le_mul_of_nonneg_left (k1b.trans_eq (by ring) :
      normL2Sq (qKin (a - b) a) ≤ Ck * normH12Sq (a - b) * normH12Sq a) (sq_nonneg ‖c1‖),
    mul_le_mul_of_nonneg_left (k2b.trans_eq (by ring) :
      normL2Sq (qKin b (a - b)) ≤ Ck * normH12Sq (a - b) * normH12Sq b) (sq_nonneg ‖c1‖),
    mul_nonneg hCk (mul_nonneg hδ hA), mul_nonneg hCk (mul_nonneg hδ hB),
    mul_nonneg (mul_nonneg (sq_nonneg ‖c2‖) hCv) (mul_nonneg hδ (add_nonneg hA hB))]

/-- **`Q_{Ψ(t)}` is continuous in `L²`**: for `D ≤ 3` and Assumption 2.1, `Ψ ∈ C⁰([0,T]; H¹₂)`
gives `t ↦ Q_{Ψ(t)} ∈ C⁰([0,T]; L²)`. -/
theorem contHs_zero_qPsi (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee)
    {Ψ : ℝ → Wf N D} {T : ℝ} (hΨ : ContH12 Ψ T) : ContHs 0 (fun t => qPsi Vee (Ψ t)) T := by
  obtain ⟨C, hC, hL⟩ := qPsi_lipschitz (N := N) hD hVee
  obtain ⟨B, hB⟩ := hΨ.bdd
  refine ⟨fun t ht => (qb_memHs_zero (hL _ _ (hΨ.1 t ht) (hΨ.1 t ht)).1).1, fun t ht => ?_⟩
  have hB0 : 0 ≤ B := (normH12Sq_nonneg' (hB t ht).1).trans (hB t ht).2
  have hlim : Tendsto (fun t' => 2 * (C * normH12Sq (Ψ t' - Ψ t) * (B + B)))
      (𝓝[Icc 0 T] t) (𝓝 0) := by
    simpa using (((hΨ.2 t ht).const_mul C).mul_const (B + B)).const_mul 2
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with t' ht'
    obtain ⟨-, hm, -⟩ := hL _ _ (hΨ.1 t' ht') (hΨ.1 t ht)
    rw [(qb_memHs_zero hm).2]
    exact mul_nonneg zero_le_two (tsum_nonneg fun _ => sq_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with t' ht'
    obtain ⟨-, hm, hle⟩ := hL _ _ (hΨ.1 t' ht') (hΨ.1 t ht)
    rw [(qb_memHs_zero hm).2]
    have hδ := normH12Sq_nonneg' ((hΨ.1 t' ht').sub (hΨ.1 t ht))
    have h1 : normH12Sq (Ψ t') + normH12Sq (Ψ t) ≤ B + B := add_le_add (hB t' ht').2 (hB t ht).2
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC hδ)
    linarith

end DFT.Continuum.Torus.TimeDependent.Density
