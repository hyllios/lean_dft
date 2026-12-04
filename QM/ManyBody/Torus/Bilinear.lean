/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Defs
import ForMathlib.Analysis.Fourier.TorusSobolevRealExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import ForMathlib.Analysis.Normed.NonnegSeries

/-!
# Lemma 3.3 of Lauritsen–Lewin–Oldenburg: the asymmetric bilinear density bound

For `N`-body coefficient functions `Ψ₁, Ψ₂` and `0 ≤ s ≤ s₁, s₂` with `s₁ + s₂ > s + D/2`,
`‖ρ_{Ψ₁,Ψ₂}‖_{H^s} ≤ C ‖⟨𝒫⟩^{s₁} Ψ₁‖₂ ‖⟨𝒫⟩^{s₂} Ψ₂‖₂` (arXiv:2611.22942, Lemma 3.3), where `⟨𝒫⟩` is
the Japanese bracket of the total momentum. In momentum space `⟨P⟩^{2σ} = (1 + |P|²)^σ`.

The core estimate is stated for nonnegative real sequences (`rhoAbs`), which also covers the
current: `∇·j_Ψ(k) = iN ∑_{p⃗} k·(2p₁ + k) conj Ψ̂(p⃗) Ψ̂(p⃗ + k e₁)`.

The proof starts as in the paper: Peetre `⟨k⟩^s ≤ 2^s max(⟨P⟩, ⟨P + k⟩)^s` and the splitting (3.1),
`max(⟨P⟩, ⟨P + k⟩)^s ≤ ⟨P⟩^{s₁} ⟨P + k⟩^{s₂} (⟨P⟩^{-σ} + ⟨P + k⟩^{-σ})`, `σ = s₁ + s₂ - s`
(`peetre_split`). Instead of Young's inequality in `p₁` and Cauchy–Schwarz in `X = (p₂, …, p_N)`,
each of the two pieces is then bounded by a single Cauchy–Schwarz in `p⃗`, putting the weight
`⟨·⟩^{-σ}` on one factor; summing over `k` and shifting `p⃗ ↦ p⃗ + k e₁` leaves
`∑_{m ∈ ℤ^D} ⟨m⟩^{-2σ} < ∞` (`summable_bracket_rpow_neg`, `2σ > D`). The one-body facts
(`peetre_split`, `summable_bracket_rpow_neg`, bounds on `kSq`) are in
`ForMathlib/Analysis/Fourier/TorusSobolev.lean`.

All statements here are *pending approval* (repository rule `docs/AGENTS.md` §4).

## Main results

* `rhoAbs_bound`: the weighted `ℓ²` estimate for nonnegative sequences.
* `rhoBil_bound`: Lemma 3.3.
* `density_memHs_two`: `Ψ ∈ H¹₂` gives `ρ_Ψ ∈ H²` (`D ≤ 3`).
* `divCurrent_memHs_zero`: `Ψ ∈ H¹₂` gives `∇·j_Ψ ∈ L²` (`D ≤ 3`).
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open scoped ComplexConjugate

variable {D N : ℕ} [NeZero N]

/-- The weight `⟨P⟩^{2σ} = (1 + |P|²)^σ` of the total momentum. -/
noncomputable def totWeight (σ : ℝ) (pv : Fin N → Mom D) : ℝ :=
  (1 + kSq (totalMom pv)) ^ σ

omit [NeZero N] in
/-- `1 ≤ ⟨P⟩^{2s}` for `s ≥ 0`. -/
theorem ne_one_le_totWeight {s : ℝ} (hs : 0 ≤ s) (p : Fin N → Mom D) : 1 ≤ totWeight s p :=
  Real.one_le_rpow (one_le_bracket _) hs

/-- `∑_{p⃗} ⟨P⟩^{2σ} a(p⃗)²`, the squared norm `‖⟨𝒫⟩^σ a‖₂²`. -/
noncomputable def totNormSq (σ : ℝ) (a : (Fin N → Mom D) → ℝ) : ℝ :=
  ∑' pv, totWeight σ pv * a pv ^ 2

/-- The bilinear density of nonnegative sequences: `N ∑_{p⃗} a(p⃗) b(p⃗ + k e₁)`. -/
noncomputable def rhoAbs (a b : (Fin N → Mom D) → ℝ) (m : Mom D) : ℝ :=
  (N : ℝ) * ∑' pv, a pv * b (Function.update pv 0 (pv 0 + m))

/-! ### Elementary facts about `N`-body momenta -/

omit [NeZero N] in
theorem kSqN_nonneg (pv : Fin N → Mom D) : 0 ≤ kSqN pv :=
  Finset.sum_nonneg fun j _ => kSq_nonneg (pv j)

omit [NeZero N] in
theorem kSq_le_kSqN (pv : Fin N → Mom D) (j : Fin N) : kSq (pv j) ≤ kSqN pv :=
  Finset.single_le_sum (f := fun j => kSq (pv j)) (fun j _ => kSq_nonneg (pv j))
    (Finset.mem_univ j)

/-- Shifting particle `0` by `m` shifts the total momentum by `m`. -/
theorem totalMom_add_single (pv : Fin N → Mom D) (m : Mom D) :
    totalMom (pv + Pi.single 0 m) = totalMom pv + m := by
  simp [totalMom, Finset.sum_add_distrib]

/-! ### Lemma 3.3 -/

/-- The asymmetric density estimate for nonnegative sequences and a real Sobolev exponent. -/
theorem paper_aux_rhoAbs_bound_real {s s₁ s₂ : ℝ} (hs : 0 ≤ s) (h₁ : s ≤ s₁) (h₂ : s ≤ s₂)
    (hsum : s + D / 2 < s₁ + s₂) :
    ∃ C ≥ 0, ∀ a b : (Fin N → Mom D) → ℝ, (∀ pv, 0 ≤ a pv) → (∀ pv, 0 ≤ b pv) →
      Summable (fun pv => totWeight s₁ pv * a pv ^ 2) →
      Summable (fun pv => totWeight s₂ pv * b pv ^ 2) →
      (∀ m, Summable fun pv => a pv * b (Function.update pv 0 (pv 0 + m))) ∧
      Summable (fun m => (1 + kSq m ^ s) * rhoAbs a b m ^ 2) ∧
      ∑' m, (1 + kSq m ^ s) * rhoAbs a b m ^ 2 ≤ C * totNormSq s₁ a * totNormSq s₂ b := by
  set σ : ℝ := s₁ + s₂ - s with hσ
  have hs0 : (0 : ℝ) ≤ s := hs
  have hDσ : (D : ℝ) < 2 * σ := by rw [hσ]; linarith
  have hσ0 : 0 < σ := by have : (0 : ℝ) ≤ D := Nat.cast_nonneg D; linarith
  have hφ := summable_bracket_rpow_neg hDσ
  have hφ0 : ∀ x : Mom D, 0 ≤ (1 + kSq x) ^ (-σ) := fun x => Real.rpow_nonneg (bracket_pos x).le _
  have hφ1 : ∀ x : Mom D, (1 + kSq x) ^ (-σ) ≤ 1 := fun x =>
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket x) (by linarith)
  set c2 := ∑' x : Mom D, (1 + kSq x) ^ (-σ) with hc2
  have hc20 : 0 ≤ c2 := tsum_nonneg hφ0
  refine ⟨8 * (N : ℝ) ^ 2 * (2 ^ s) ^ 2 * c2, by positivity, ?_⟩
  intro a b ha hb hAs hBs
  -- weighted sequences and the splitting weight
  obtain ⟨A, hAdef⟩ : ∃ A : (Fin N → Mom D) → ℝ,
      A = fun pv => (1 + kSq (totalMom pv)) ^ (s₁ / 2) * a pv := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : (Fin N → Mom D) → ℝ,
      B = fun pv => (1 + kSq (totalMom pv)) ^ (s₂ / 2) * b pv := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w : Mom D → ℝ, w = fun x => (1 + kSq x) ^ (-σ / 2) := ⟨_, rfl⟩
  have hA0 : ∀ pv, 0 ≤ A pv := fun pv => by
    rw [hAdef]; exact mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (ha pv)
  have hB0 : ∀ pv, 0 ≤ B pv := fun pv => by
    rw [hBdef]; exact mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (hb pv)
  have hw0 : ∀ x, 0 ≤ w x := fun x => by rw [hwdef]; exact Real.rpow_nonneg (bracket_pos _).le _
  have hA2 : ∀ pv, A pv ^ 2 = totWeight s₁ pv * a pv ^ 2 := fun pv => by
    rw [hAdef, mul_pow, rpow_half_sq (bracket_pos _).le]; rfl
  have hB2 : ∀ pv, B pv ^ 2 = totWeight s₂ pv * b pv ^ 2 := fun pv => by
    rw [hBdef, mul_pow, rpow_half_sq (bracket_pos _).le]; rfl
  have hw2 : ∀ x, w x ^ 2 = (1 + kSq x) ^ (-σ) := fun x => by
    rw [hwdef, rpow_half_sq (bracket_pos _).le]
  have hA2s : Summable fun pv => A pv ^ 2 := hAs.congr fun pv => (hA2 pv).symm
  have hB2s : Summable fun pv => B pv ^ 2 := hBs.congr fun pv => (hB2 pv).symm
  have hnA : totNormSq s₁ a = ∑' pv, A pv ^ 2 := tsum_congr fun pv => (hA2 pv).symm
  have hnB : totNormSq s₂ b = ∑' pv, B pv ^ 2 := tsum_congr fun pv => (hB2 pv).symm
  have hBsh : ∀ m : Mom D,
      Summable fun pv => B (pv + (Pi.single 0 m : Fin N → Mom D)) ^ 2 := fun m =>
    (Equiv.addRight (Pi.single (0 : Fin N) m : Fin N → Mom D)).summable_iff
      (f := fun q => B q ^ 2) |>.mpr hB2s
  have hBsh_eq : ∀ m : Mom D,
      ∑' pv, B (pv + (Pi.single 0 m : Fin N → Mom D)) ^ 2 = ∑' pv, B pv ^ 2 := fun m =>
    (Equiv.addRight (Pi.single (0 : Fin N) m : Fin N → Mom D)).tsum_eq fun q => B q ^ 2
  -- the pointwise Peetre/splitting bound
  have hpt : ∀ (m : Mom D) (pv : Fin N → Mom D),
      (1 + kSq m) ^ (s / 2) * (a pv * b (pv + (Pi.single 0 m : Fin N → Mom D)))
        ≤ 2 ^ s * (A pv * (w (totalMom pv) * B (pv + (Pi.single 0 m : Fin N → Mom D)))
          + A pv * w (totalMom pv + m) * B (pv + (Pi.single 0 m : Fin N → Mom D))) := by
    intro m pv
    have hP := totalMom_add_single pv m
    have hz : 1 + kSq m
        ≤ 2 * (1 + kSq (totalMom pv)) + 2 * (1 + kSq (totalMom pv + m)) := by
      have := kSq_sub_le (totalMom pv + m) (totalMom pv)
      rw [add_sub_cancel_left] at this
      linarith [kSq_nonneg (totalMom pv), kSq_nonneg (totalMom pv + m)]
    have key := peetre_split hs0 h₁ h₂ hσ (one_le_bracket (totalMom pv))
      (one_le_bracket (totalMom pv + m)) (bracket_pos m).le hz
    have hab : 0 ≤ a pv * b (pv + (Pi.single 0 m : Fin N → Mom D)) := mul_nonneg (ha _) (hb _)
    calc (1 + kSq m) ^ (s / 2) * (a pv * b (pv + (Pi.single 0 m : Fin N → Mom D)))
        ≤ (2 ^ s * ((1 + kSq (totalMom pv)) ^ (s₁ / 2)
            * (1 + kSq (totalMom pv + m)) ^ (s₂ / 2))
            * ((1 + kSq (totalMom pv)) ^ (-σ / 2) + (1 + kSq (totalMom pv + m)) ^ (-σ / 2)))
            * (a pv * b (pv + (Pi.single 0 m : Fin N → Mom D))) :=
          mul_le_mul_of_nonneg_right key hab
      _ = _ := by rw [hAdef, hBdef, hwdef]; simp only [hP]; ring
  -- Cauchy–Schwarz for the two pieces
  have hCS₁ : ∀ m : Mom D,
      (Summable fun pv => A pv * (w (totalMom pv) * B (pv + (Pi.single 0 m : Fin N → Mom D)))) ∧
      (∑' pv, A pv * (w (totalMom pv) * B (pv + (Pi.single 0 m : Fin N → Mom D)))) ^ 2
        ≤ (∑' pv, A pv ^ 2)
          * ∑' pv, (w (totalMom pv) * B (pv + (Pi.single 0 m : Fin N → Mom D))) ^ 2 := by
    intro m
    refine ForMathlib.summable_mul_and_tsum_mul_sq_le hA0
      (fun pv => mul_nonneg (hw0 _) (hB0 _)) hA2s ?_
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun pv => ?_) (hBsh m)
    rw [mul_pow, hw2]
    exact mul_le_of_le_one_left (sq_nonneg _) (hφ1 _)
  have hCS₂ : ∀ m : Mom D,
      (Summable fun pv => A pv * w (totalMom pv + m) * B (pv + (Pi.single 0 m : Fin N → Mom D))) ∧
      (∑' pv, A pv * w (totalMom pv + m) * B (pv + (Pi.single 0 m : Fin N → Mom D))) ^ 2
        ≤ (∑' pv, (A pv * w (totalMom pv + m)) ^ 2)
          * ∑' pv, B (pv + (Pi.single 0 m : Fin N → Mom D)) ^ 2 := by
    intro m
    refine ForMathlib.summable_mul_and_tsum_mul_sq_le
      (fun pv => mul_nonneg (hA0 _) (hw0 _)) (fun pv => hB0 _) ?_ (hBsh m)
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun pv => ?_) hA2s
    rw [mul_pow, hw2]
    exact mul_le_of_le_one_right (sq_nonneg _) (hφ1 _)
  -- the shift-invariant sums over `m`
  obtain ⟨hG₁s, hG₁⟩ := ForMathlib.summable_tsum_mul_add_and_eq (fun pv => sq_nonneg (B pv))
    hφ0 hB2s hφ (fun q => -totalMom q)
  obtain ⟨hG₂s, hG₂⟩ := ForMathlib.summable_tsum_mul_add_and_eq (fun pv => sq_nonneg (A pv))
    hφ0 hA2s hφ totalMom
  have hG₁eq : ∀ m : Mom D, ∑' pv, (w (totalMom pv) * B (pv + (Pi.single 0 m : Fin N → Mom D))) ^ 2
      = ∑' q, B q ^ 2 * (1 + kSq (-totalMom q + m)) ^ (-σ) := by
    intro m
    rw [← (Equiv.addRight (Pi.single (0 : Fin N) m : Fin N → Mom D)).tsum_eq
      (fun q => B q ^ 2 * (1 + kSq (-totalMom q + m)) ^ (-σ))]
    refine tsum_congr fun pv => ?_
    have e : -totalMom (pv + (Pi.single 0 m : Fin N → Mom D)) + m = -totalMom pv := by
      rw [totalMom_add_single]; abel
    simp only [Equiv.coe_addRight]
    rw [e, kSq_neg, mul_pow, hw2, mul_comm]
  have hG₂eq : ∀ m : Mom D, ∑' pv, (A pv * w (totalMom pv + m)) ^ 2
      = ∑' pv, A pv ^ 2 * (1 + kSq (totalMom pv + m)) ^ (-σ) := fun m =>
    tsum_congr fun pv => by rw [mul_pow, hw2]
  have hab : ∀ m : Mom D, Summable fun pv => a pv * b (pv + (Pi.single 0 m : Fin N → Mom D)) := by
    intro m
    have hX1 : 1 ≤ (1 + kSq m) ^ (s / 2) :=
      Real.one_le_rpow (one_le_bracket m) (by linarith)
    refine Summable.of_nonneg_of_le (fun pv => mul_nonneg (ha _) (hb _)) (fun pv => ?_)
      (((hCS₁ m).1.add (hCS₂ m).1).mul_left (2 ^ s))
    exact (le_mul_of_one_le_left (mul_nonneg (ha _) (hb _)) hX1).trans (hpt m pv)
  -- the pointwise bound in `m`
  set K : ℝ := 4 * (N : ℝ) ^ 2 * (2 ^ s) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hrho : ∀ m, rhoAbs a b m
      = (N : ℝ) * ∑' pv, a pv * b (pv + (Pi.single 0 m : Fin N → Mom D)) := fun m => by
    simp only [rhoAbs, update_zero_add]
  have hmain : ∀ m : Mom D, (1 + kSq m ^ s) * rhoAbs a b m ^ 2
      ≤ K * ((∑' pv, A pv ^ 2) * ∑' q, B q ^ 2 * (1 + kSq (-totalMom q + m)) ^ (-σ)
        + (∑' pv, A pv ^ 2 * (1 + kSq (totalMom pv + m)) ^ (-σ)) * ∑' pv, B pv ^ 2) := by
    intro m
    obtain ⟨hs1, hT1⟩ := hCS₁ m
    obtain ⟨hs2, hT2⟩ := hCS₂ m
    rw [hG₁eq] at hT1
    rw [hG₂eq, hBsh_eq] at hT2
    set T₁ := ∑' pv, A pv * (w (totalMom pv) * B (pv + (Pi.single 0 m : Fin N → Mom D)))
    set T₂ := ∑' pv, A pv * w (totalMom pv + m) * B (pv + (Pi.single 0 m : Fin N → Mom D))
    have hT₁0 : 0 ≤ T₁ := tsum_nonneg fun pv => mul_nonneg (hA0 _) (mul_nonneg (hw0 _) (hB0 _))
    have hT₂0 : 0 ≤ T₂ := tsum_nonneg fun pv => mul_nonneg (mul_nonneg (hA0 _) (hw0 _)) (hB0 _)
    have hab := hab m
    set S := ∑' pv, a pv * b (pv + (Pi.single 0 m : Fin N → Mom D))
    have hS0 : 0 ≤ S := tsum_nonneg fun pv => mul_nonneg (ha _) (hb _)
    have hXS : (1 + kSq m) ^ (s / 2) * S ≤ 2 ^ s * (T₁ + T₂) := by
      rw [← tsum_mul_left, ← hs1.tsum_add hs2, ← tsum_mul_left]
      exact Summable.tsum_le_tsum (hpt m) (hab.mul_left _) ((hs1.add hs2).mul_left _)
    have hW : 1 + kSq m ^ s ≤ 2 * ((1 + kSq m) ^ (s / 2)) ^ 2 := by
      rw [rpow_half_sq (bracket_pos m).le]
      exact hsR_weight_le hs m
    have hsq2 : (T₁ + T₂) ^ 2 ≤ 2 * (T₁ ^ 2 + T₂ ^ 2) := by nlinarith [sq_nonneg (T₁ - T₂)]
    have hXS0 : 0 ≤ (1 + kSq m) ^ (s / 2) * S :=
      mul_nonneg (Real.rpow_nonneg (bracket_pos m).le _) hS0
    rw [hrho]
    calc (1 + kSq m ^ s) * ((N : ℝ) * S) ^ 2
        ≤ 2 * ((1 + kSq m) ^ (s / 2)) ^ 2 * ((N : ℝ) * S) ^ 2 := by gcongr
      _ = 2 * (N : ℝ) ^ 2 * ((1 + kSq m) ^ (s / 2) * S) ^ 2 := by ring
      _ ≤ 2 * (N : ℝ) ^ 2 * (2 ^ s * (T₁ + T₂)) ^ 2 := by gcongr
      _ = 2 * (N : ℝ) ^ 2 * (2 ^ s) ^ 2 * (T₁ + T₂) ^ 2 := by ring
      _ ≤ 2 * (N : ℝ) ^ 2 * (2 ^ s) ^ 2 * (2 * (T₁ ^ 2 + T₂ ^ 2)) := by gcongr
      _ = K * (T₁ ^ 2 + T₂ ^ 2) := by rw [hK]; ring
      _ ≤ _ := by gcongr
  have hRs : Summable fun m : Mom D =>
      K * ((∑' pv, A pv ^ 2) * ∑' q, B q ^ 2 * (1 + kSq (-totalMom q + m)) ^ (-σ)
        + (∑' pv, A pv ^ 2 * (1 + kSq (totalMom pv + m)) ^ (-σ)) * ∑' pv, B pv ^ 2) :=
    ((hG₁s.mul_left _).add (hG₂s.mul_right _)).mul_left K
  have hL0 : ∀ m : Mom D, 0 ≤ (1 + kSq m ^ s) * rhoAbs a b m ^ 2 := fun m =>
    mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (kSq_nonneg m) s)) (sq_nonneg _)
  have hLs := Summable.of_nonneg_of_le hL0 hmain hRs
  refine ⟨fun m => ?_, hLs, ?_⟩
  · simp only [update_zero_add]
    exact hab m
  · refine (Summable.tsum_le_tsum hmain hLs hRs).trans_eq ?_
    rw [tsum_mul_left, (hG₁s.mul_left _).tsum_add (hG₂s.mul_right _), tsum_mul_left,
      tsum_mul_right, hG₁, hG₂, hnA, hnB, hK]
    ring

/-- The core of Lemma 3.3 for nonnegative sequences. -/
theorem rhoAbs_bound {s : ℕ} {s₁ s₂ : ℝ} (h₁ : (s : ℝ) ≤ s₁) (h₂ : (s : ℝ) ≤ s₂)
    (hsum : (s : ℝ) + D / 2 < s₁ + s₂) :
    ∃ C ≥ 0, ∀ a b : (Fin N → Mom D) → ℝ, (∀ pv, 0 ≤ a pv) → (∀ pv, 0 ≤ b pv) →
      Summable (fun pv => totWeight s₁ pv * a pv ^ 2) →
      Summable (fun pv => totWeight s₂ pv * b pv ^ 2) →
      (∀ m, Summable fun pv => a pv * b (Function.update pv 0 (pv 0 + m))) ∧
      Summable (fun m => (1 + kSq m ^ s) * rhoAbs a b m ^ 2) ∧
      ∑' m, (1 + kSq m ^ s) * rhoAbs a b m ^ 2 ≤ C * totNormSq s₁ a * totNormSq s₂ b := by
  simpa only [Real.rpow_natCast] using
    paper_aux_rhoAbs_bound_real (N := N) (D := D) (Nat.cast_nonneg s) h₁ h₂ hsum

omit [NeZero N] in
/-- `(1 + |P|²)² ≤ 2 (1 + |P|⁴)(1 + |p⃗|²)`. -/
theorem totWeight_two_le (pv : Fin N → Mom D) :
    totWeight 2 pv ≤ 2 * ((1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv)) := by
  have hP := kSq_nonneg (totalMom pv)
  have hN := kSqN_nonneg pv
  rw [totWeight, Real.rpow_two]
  nlinarith [sq_nonneg (kSq (totalMom pv) - 1), mul_nonneg (sq_nonneg (kSq (totalMom pv))) hN]

omit [NeZero N] in
/-- `Ψ ∈ H¹₂` gives `⟨𝒫⟩² Ψ ∈ L²`. -/
theorem summable_totWeight_two {Ψ : Wf N D} (hΨ : MemH12 Ψ) :
    Summable fun pv => totWeight 2 pv * ‖Ψ pv‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun pv => mul_nonneg (Real.rpow_nonneg
    (bracket_pos _).le _) (sq_nonneg _)) (fun pv => ?_) (hΨ.mul_left 2)
  have h1 := totWeight_two_le pv
  have h2 : (1 : ℝ) ≤ 1 + kSqN pv := by linarith [kSqN_nonneg pv]
  calc totWeight 2 pv * ‖Ψ pv‖ ^ 2
      ≤ 2 * ((1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv)) * ‖Ψ pv‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- `Ψ ∈ H¹₂` gives `⟨𝒫⟩² |p₁| Ψ ∈ L²`. -/
theorem summable_totWeight_two_kSq {Ψ : Wf N D} (hΨ : MemH12 Ψ) :
    Summable fun pv => totWeight 2 pv * (√(kSq (pv 0)) * ‖Ψ pv‖) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun pv => mul_nonneg (Real.rpow_nonneg
    (bracket_pos _).le _) (sq_nonneg _)) (fun pv => ?_) (hΨ.mul_left 2)
  have h1 := totWeight_two_le pv
  have h0 : 0 ≤ totWeight 2 pv := Real.rpow_nonneg (bracket_pos _).le _
  have h2 : kSq (pv 0) ≤ 1 + kSqN pv := by linarith [kSq_le_kSqN pv 0]
  rw [mul_pow, Real.sq_sqrt (kSq_nonneg _)]
  calc totWeight 2 pv * (kSq (pv 0) * ‖Ψ pv‖ ^ 2)
      ≤ totWeight 2 pv * ((1 + kSqN pv) * ‖Ψ pv‖ ^ 2) := by gcongr
    _ ≤ 2 * (1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv) * ‖Ψ pv‖ ^ 2 := by
        have h3 : 0 ≤ (1 + kSqN pv) * ‖Ψ pv‖ ^ 2 :=
          mul_nonneg (by linarith [kSqN_nonneg pv]) (sq_nonneg _)
        have h4 : totWeight 2 pv ≤ 2 * (1 + kSq (totalMom pv) ^ 2) := by
          have := kSq_nonneg (totalMom pv)
          rw [totWeight, Real.rpow_two]; nlinarith [sq_nonneg (kSq (totalMom pv) - 1)]
        calc totWeight 2 pv * ((1 + kSqN pv) * ‖Ψ pv‖ ^ 2)
            ≤ 2 * (1 + kSq (totalMom pv) ^ 2) * ((1 + kSqN pv) * ‖Ψ pv‖ ^ 2) := by gcongr
          _ = _ := by ring
    _ = _ := by ring

/-- **Lemma 3.3** (asymmetric bilinear density bound):
`‖ρ_{Ψ₁,Ψ₂}‖²_{H^s} ≤ C ‖⟨𝒫⟩^{s₁} Ψ₁‖₂² ‖⟨𝒫⟩^{s₂} Ψ₂‖₂²` for `s ≤ s₁, s₂`, `s₁ + s₂ > s + D/2`. -/
theorem rhoBil_bound {s : ℕ} {s₁ s₂ : ℝ} (h₁ : (s : ℝ) ≤ s₁) (h₂ : (s : ℝ) ≤ s₂)
    (hsum : (s : ℝ) + D / 2 < s₁ + s₂) :
    ∃ C ≥ 0, ∀ Ψ₁ Ψ₂ : Wf N D,
      Summable (fun pv => totWeight s₁ pv * ‖Ψ₁ pv‖ ^ 2) →
      Summable (fun pv => totWeight s₂ pv * ‖Ψ₂ pv‖ ^ 2) →
      MemHs s (rhoBil Ψ₁ Ψ₂) ∧
      normHsSq s (rhoBil Ψ₁ Ψ₂)
        ≤ C * totNormSq s₁ (fun pv => ‖Ψ₁ pv‖) * totNormSq s₂ (fun pv => ‖Ψ₂ pv‖) := by
  obtain ⟨C, hC, hb⟩ := rhoAbs_bound (N := N) (D := D) h₁ h₂ hsum
  refine ⟨C, hC, fun Ψ₁ Ψ₂ hΨ₁ hΨ₂ => ?_⟩
  obtain ⟨hpt, hsm, hle⟩ := hb (fun pv => ‖Ψ₁ pv‖) (fun pv => ‖Ψ₂ pv‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hΨ₁ hΨ₂
  have hnorm : ∀ m, ‖rhoBil Ψ₁ Ψ₂ m‖
      ≤ rhoAbs (fun pv => ‖Ψ₁ pv‖) (fun pv => ‖Ψ₂ pv‖) m := by
    intro m
    have hs : Summable fun pv =>
        ‖conj (Ψ₁ pv) * Ψ₂ (Function.update pv 0 (pv 0 + m))‖ := by
      simpa only [norm_mul, Complex.norm_conj] using hpt m
    simp only [rhoBil, rhoAbs]
    rw [norm_mul, Complex.norm_natCast]
    gcongr
    refine (norm_tsum_le_tsum_norm hs).trans_eq ?_
    simp only [norm_mul, Complex.norm_conj]
  have hle' : ∀ m, (1 + kSq m ^ s) * ‖rhoBil Ψ₁ Ψ₂ m‖ ^ 2
      ≤ (1 + kSq m ^ s) * rhoAbs (fun pv => ‖Ψ₁ pv‖) (fun pv => ‖Ψ₂ pv‖) m ^ 2 := fun m => by
    have : 0 ≤ 1 + kSq m ^ s := by have := kSq_nonneg m; positivity
    gcongr
    exact hnorm m
  have hs : MemHs s (rhoBil Ψ₁ Ψ₂) := Summable.of_nonneg_of_le
    (fun m => mul_nonneg (by have := kSq_nonneg m; positivity) (sq_nonneg _)) hle' hsm
  exact ⟨hs, (Summable.tsum_le_tsum hle' hs hsm).trans hle⟩

/-- `∇·j_Ψ(k) = iN ∑_{p⃗} k·(2p₁ + k) conj Ψ̂(p⃗) Ψ̂(p⃗ + k e₁)` when the sums converge, with the
imaginary unit written as `Complex.I`. -/
theorem divCurrent_eq (Ψ : Wf N D) (m : Mom D)
    (h₁ : Summable fun pv => conj (Ψ pv) * lapOne Ψ (Function.update pv 0 (pv 0 + m)))
    (h₂ : Summable fun pv => conj (lapOne Ψ pv) * Ψ (Function.update pv 0 (pv 0 + m))) :
    divCurrent Ψ m = Complex.I * (N : ℂ) * ∑' pv, ((kDot m (pv 0) + kDot m (pv 0 + m) : ℝ) : ℂ)
      * (conj (Ψ pv) * Ψ (Function.update pv 0 (pv 0 + m))) := by
  have key : ∀ pv, conj (Ψ pv) * lapOne Ψ (Function.update pv 0 (pv 0 + m))
      - conj (lapOne Ψ pv) * Ψ (Function.update pv 0 (pv 0 + m))
      = -(((kDot m (pv 0) + kDot m (pv 0 + m) : ℝ) : ℂ)
        * (conj (Ψ pv) * Ψ (Function.update pv 0 (pv 0 + m)))) := by
    intro pv
    have h : ((kSq (pv 0 + m) : ℝ) : ℂ) - (kSq (pv 0) : ℂ)
        = ((kDot m (pv 0) + kDot m (pv 0 + m) : ℝ) : ℂ) := by
      rw [← kSq_add_sub]; push_cast; ring
    simp only [lapOne, Function.update_self, map_mul, map_neg, Complex.conj_ofReal]
    linear_combination (-(conj (Ψ pv) * Ψ (Function.update pv 0 (pv 0 + m)))) * h
  simp only [divCurrent, rhoBil]
  rw [← mul_sub, ← h₁.tsum_sub h₂, tsum_congr key, tsum_neg]
  ring

/-- `Ψ ∈ H¹₂` gives `ρ_Ψ ∈ H²` (for `D ≤ 3`). -/
theorem density_memHs_two (hD : D ≤ 3) {Ψ : Wf N D} (hΨ : MemH12 Ψ) : MemHs 2 (density Ψ) := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨C, -, hb⟩ := rhoBil_bound (N := N) (D := D) (s := 2) (s₁ := 2) (s₂ := 2)
    (by norm_num) (by norm_num) (by push_cast; linarith)
  have hw := summable_totWeight_two hΨ
  exact (hb Ψ Ψ hw hw).1

/-- `Ψ ∈ H¹₂` gives `∇·j_Ψ ∈ L²` (for `D ≤ 3`). -/
theorem divCurrent_memHs_zero (hD : D ≤ 3) {Ψ : Wf N D} (hΨ : MemH12 Ψ) :
    MemHs 0 (divCurrent Ψ) := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨C, -, hb⟩ := rhoAbs_bound (N := N) (D := D) (s := 1) (s₁ := 2) (s₂ := 2)
    (by norm_num) (by norm_num) (by push_cast; linarith)
  obtain ⟨u, hu⟩ : ∃ u : (Fin N → Mom D) → ℝ, u = fun pv => ‖Ψ pv‖ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : (Fin N → Mom D) → ℝ, r = fun pv => √(kSq (pv 0)) * ‖Ψ pv‖ :=
    ⟨_, rfl⟩
  have hu2 : Summable fun pv => totWeight 2 pv * u pv ^ 2 := by
    rw [hu]; exact summable_totWeight_two hΨ
  have hr2 : Summable fun pv => totWeight 2 pv * r pv ^ 2 := by
    rw [hr]; exact summable_totWeight_two_kSq hΨ
  have hu0 : ∀ pv, 0 ≤ u pv := fun pv => by rw [hu]; exact norm_nonneg _
  have hr0 : ∀ pv, 0 ≤ r pv := fun pv => by rw [hr]; positivity
  obtain ⟨hru, hru_s, -⟩ := hb r u hr0 hu0 hr2 hu2
  obtain ⟨hur, hur_s, -⟩ := hb u r hu0 hr0 hu2 hr2
  obtain ⟨hrr, -, -⟩ := hb r r hr0 hr0 hr2 hr2
  have hR0 : ∀ a b : (Fin N → Mom D) → ℝ, (∀ pv, 0 ≤ a pv) → (∀ pv, 0 ≤ b pv) →
      ∀ m, 0 ≤ rhoAbs a b m := fun a b ha hb m =>
    mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun pv => mul_nonneg (ha _) (hb _))
  have hbound : ∀ m, ‖divCurrent Ψ m‖ ≤ √(kSq m) * (rhoAbs r u m + rhoAbs u r m) := by
    intro m
    have hsk : 0 ≤ √(kSq m) := Real.sqrt_nonneg _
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
    -- the triangle inequalities `|p + k| ≤ |p| + |k|` and `|p| ≤ |p + k| + |k|`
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
  unfold MemHs
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (by norm_num) (sq_nonneg _))
    (fun m => ?_) ((hru_s.add hur_s).mul_left 4)
  have hk := kSq_nonneg m
  have h := hbound m
  have hR₁ := hR0 r u hr0 hu0 m
  have hR₂ := hR0 u r hu0 hr0 m
  set R₁ := rhoAbs r u m
  set R₂ := rhoAbs u r m
  have hsq2 : (R₁ + R₂) ^ 2 ≤ 2 * (R₁ ^ 2 + R₂ ^ 2) := by nlinarith [sq_nonneg (R₁ - R₂)]
  calc (1 + kSq m ^ 0) * ‖divCurrent Ψ m‖ ^ 2 = 2 * ‖divCurrent Ψ m‖ ^ 2 := by norm_num
    _ ≤ 2 * (√(kSq m) * (R₁ + R₂)) ^ 2 := by gcongr
    _ = 2 * kSq m * (R₁ + R₂) ^ 2 := by rw [mul_pow, Real.sq_sqrt hk]; ring
    _ ≤ 2 * kSq m * (2 * (R₁ ^ 2 + R₂ ^ 2)) := by gcongr
    _ = 4 * (kSq m * R₁ ^ 2 + kSq m * R₂ ^ 2) := by ring
    _ ≤ 4 * ((1 + kSq m ^ 1) * R₁ ^ 2 + (1 + kSq m ^ 1) * R₂ ^ 2) := by
        rw [pow_one]; gcongr <;> linarith

end QM.ManyBody.Torus
