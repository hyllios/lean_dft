/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Bilinear
import QM.ManyBody.Torus.SobolevRealExp
import ForMathlib.Analysis.SpecialFunctions.Inequalities
import ForMathlib.Analysis.Fourier.TorusMomenta

/-!
# Lemma 3.4 of Lauritsen–Lewin–Oldenburg: one-body products

For a one-body function `f` and an `N`-body function `Ψ`, `(fΨ)(x, X) = f(x) Ψ(x, X)` multiplies by
`f` in the coordinate of the first particle. In momentum space
`(fΨ)^(p⃗) = ∑_q f̂(q) Ψ̂(p⃗ - q e₁)` (`mulOne`, the `j = 0` summand of `potAct`).
Lemma 3.4 of arXiv:2611.22942: for `0 ≤ s ≤ s₁`, `s₂ ≥ 0`, `s₁ + s₂ > D/2`,
`‖fΨ‖_{H^s} ≤ C ‖f‖_{H^{s₁}} ‖⟨𝒫⟩^{s₂} Ψ‖_{H^s}`, with `⟨𝒫⟩` the bracket of the total momentum.
Here `s` is an integer (the project's `H^s` norms `∑ (1 + |p⃗|^{2s}) |Ψ̂|²`), while `s₁, s₂` are
real; the `H^{s₁}` norm of `f` is written with the equivalent weight `(1 + |q|²)^{s₁}`.

The proof follows the paper's sketch. With `r⃗ = p⃗ - q e₁` and `R = P - q` its total momentum,
`⟨p⃗⟩^s ≤ C (⟨r⃗⟩^s + ⟨q⟩^s)`, `⟨R⟩ ≤ √N ⟨r⃗⟩` and the splitting (3.1) give
`⟨p⃗⟩^s ≤ C ⟨q⟩^{s₁} ⟨R⟩^{s₂} ⟨r⃗⟩^s (⟨q⟩^{-σ} + ⟨P - q⟩^{-σ})`, `σ = s₁ + s₂`
(`one_body_split`). Each of the two pieces is bounded by Cauchy–Schwarz in `q`, putting all of
`⟨·⟩^{-σ}` on one factor (`∑_q ⟨q⟩^{-2σ} = ∑_q ⟨P - q⟩^{-2σ} < ∞` since `2σ > D`); summing over
`p⃗` and shifting `p⃗ ↦ p⃗ + q e₁` (instead of the discrete Young inequality) factorizes the rest.

All statements here are *pending approval* (repository rule `docs/AGENTS.md` §4).

## Main results

* `mulOne`: the product `(fΨ)^(p⃗) = ∑_q f̂(q) Ψ̂(p⃗ - q e₁)`.
* `summable_mulOne`: the defining series converges absolutely for `f ∈ L²`, `Ψ ∈ L²`.
* `mulAbs_bound`: the weighted `ℓ²` estimate for nonnegative sequences.
* `mulOne_bound`: Lemma 3.4.
* `mulOne_bound_L2`, `mulOne_bound_Hs`: the "in particular" cases (`D ≤ 3`),
  `‖fΨ‖₂ ≤ C ‖f‖_{H¹} ‖⟨𝒫⟩Ψ‖₂` and `‖fΨ‖_{H^s} ≤ C ‖f‖_{H^s} ‖⟨𝒫⟩^{2-s}Ψ‖_{H^s}`, `s ≤ 2`.
* `potAct_eq_mulOne_add`, `potAct_eq_mulOne`: `mulOne V Ψ` is the `j = 0` summand of
  `potAct V Ψ`, and all of it for `N = 1`.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

variable {D N : ℕ}

/-! ### Definitions -/

section Defs

variable [NeZero N]

/-- The one-body product `(f(x₁) Ψ)^(p⃗) = ∑_q f̂(q) Ψ̂(p⃗ - q e₁)` (first particle). -/
noncomputable def mulOne (f : Fn D) (Ψ : Wf N D) : Wf N D := fun pv =>
  ∑' q, f q * Ψ (Function.update pv 0 (pv 0 - q))

/-- The one-body product of nonnegative sequences: `∑_q a(q) b(p⃗ - q e₁)`. -/
noncomputable def mulAbs (a : Mom D → ℝ) (b : (Fin N → Mom D) → ℝ) (pv : Fin N → Mom D) : ℝ :=
  ∑' q, a q * b (Function.update pv 0 (pv 0 - q))

end Defs

/-! ### Elementary facts -/

/-- `|∑ⱼ pⱼ|² ≤ N ∑ⱼ |pⱼ|²`. -/
theorem kSq_totalMom_le (pv : Fin N → Mom D) : kSq (totalMom pv) ≤ N * kSqN pv := by
  unfold kSqN totalMom kSq
  simp only [Finset.sum_apply, Int.cast_sum]
  have h : ∀ a, (∑ j, ((pv j a : ℤ) : ℝ)) ^ 2 ≤ N * ∑ j, ((pv j a : ℤ) : ℝ) ^ 2 := fun a => by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ((pv j a : ℤ) : ℝ))
      (fun _ => (1 : ℝ))
    simpa [mul_comm] using this
  calc (2 * Real.pi) ^ 2 * ∑ a, (∑ j, ((pv j a : ℤ) : ℝ)) ^ 2
      ≤ (2 * Real.pi) ^ 2 * ∑ a, (N : ℝ) * ∑ j, ((pv j a : ℤ) : ℝ) ^ 2 := by
        gcongr with a; exact h a
    _ = _ := by
        simp only [← Finset.mul_sum]
        rw [Finset.sum_comm]
        ring

/-- Shifting particle `0` by `q`: `|r⃗ + q e₁|² ≤ 2|r⃗|² + 2|q|²`. -/
theorem kSqN_add_single_le [NeZero N] (rv : Fin N → Mom D) (q : Mom D) :
    kSqN (rv + Pi.single 0 q) ≤ 2 * kSqN rv + 2 * kSq q := by
  unfold kSqN
  have h0 : kSq (0 : Mom D) = 0 := by simp [kSq]
  have hs : ∑ j, kSq ((Pi.single 0 q : Fin N → Mom D) j) = kSq q := by
    rw [Finset.sum_eq_single (0 : Fin N)]
    · simp
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, h0]
    · simp
  have hle : ∀ j, kSq ((rv + (Pi.single 0 q : Fin N → Mom D)) j)
      ≤ 2 * kSq (rv j) + 2 * kSq ((Pi.single 0 q : Fin N → Mom D) j) := fun j => by
    rw [Pi.add_apply]; exact kSq_add_le _ _
  refine (Finset.sum_le_sum fun j _ => hle j).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs]

/-! ### Lemma 3.4 -/

section Main

variable [NeZero N]

/-- The defining series of `mulOne f Ψ` converges absolutely for `f ∈ L²(Λ)`, `Ψ ∈ L²(Λ^N)`. -/
theorem summable_mulOne {f : Fn D} {Ψ : Wf N D} (hf : MemL2 f) (hΨ : MemL2N Ψ)
    (pv : Fin N → Mom D) :
    Summable fun q => ‖f q * Ψ (Function.update pv 0 (pv 0 - q))‖ := by
  have hinj : Function.Injective fun q : Mom D => Function.update pv 0 (pv 0 - q) := by
    intro q₁ q₂ h
    have := congrFun h 0
    simpa using this
  have hg : Summable fun q => ‖Ψ (Function.update pv 0 (pv 0 - q))‖ ^ 2 :=
    hΨ.comp_injective hinj
  simp only [norm_mul]
  exact (ForMathlib.summable_mul_and_tsum_mul_sq_le (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) hf hg).1

/-- The one-body product estimate for nonnegative sequences and a real Sobolev exponent. -/
theorem paper_aux_mulAbs_bound_real {s s₁ s₂ : ℝ} (hs : 0 ≤ s) (h₁ : s ≤ s₁) (h₂ : 0 ≤ s₂)
    (hsum : (D : ℝ) / 2 < s₁ + s₂) :
    ∃ C ≥ 0, ∀ (a : Mom D → ℝ) (b : (Fin N → Mom D) → ℝ), (∀ q, 0 ≤ a q) → (∀ pv, 0 ≤ b pv) →
      Summable (fun q => (1 + kSq q) ^ s₁ * a q ^ 2) →
      Summable (fun pv => (1 + kSqN pv ^ s) * totWeight s₂ pv * b pv ^ 2) →
      (∀ pv, Summable fun q => a q * b (Function.update pv 0 (pv 0 - q))) ∧
      Summable (fun pv => (1 + kSqN pv ^ s) * mulAbs a b pv ^ 2) ∧
      ∑' pv, (1 + kSqN pv ^ s) * mulAbs a b pv ^ 2
        ≤ C * (∑' q, (1 + kSq q) ^ s₁ * a q ^ 2)
          * ∑' pv, (1 + kSqN pv ^ s) * totWeight s₂ pv * b pv ^ 2 := by
  set σ : ℝ := s₁ + s₂ with hσ
  have hs0 : (0 : ℝ) ≤ s := hs
  have hDσ : (D : ℝ) < 2 * σ := by rw [hσ]; linarith
  have hφ := summable_bracket_rpow_neg hDσ
  have hφ0 : ∀ x : Mom D, 0 ≤ (1 + kSq x) ^ (-σ) := fun x => Real.rpow_nonneg (bracket_pos x).le _
  set c2 := ∑' x : Mom D, (1 + kSq x) ^ (-σ) with hc2
  have hc20 : 0 ≤ c2 := tsum_nonneg hφ0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  set K : ℝ := 2 ^ s * (1 + (N : ℝ) ^ (s / 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨8 * K ^ 2 * c2 * 2 ^ s, by positivity, ?_⟩
  intro a b ha hb hAs hBs
  -- the shifted configuration `r⃗ = p⃗ - q e₁`
  obtain ⟨r, hr⟩ : ∃ r : (Fin N → Mom D) → Mom D → (Fin N → Mom D),
      r = fun pv q => pv + (Pi.single 0 (-q) : Fin N → Mom D) := ⟨_, rfl⟩
  have hupd : ∀ (pv : Fin N → Mom D) (q : Mom D), Function.update pv 0 (pv 0 - q) = r pv q :=
    fun pv q => by rw [hr, sub_eq_add_neg, update_zero_add]
  have hrP : ∀ (pv : Fin N → Mom D) (q : Mom D), totalMom (r pv q) = totalMom pv - q :=
    fun pv q => by rw [hr, totalMom_add_single, sub_eq_add_neg]
  have hrpv : ∀ (pv : Fin N → Mom D) (q : Mom D), pv = r pv q + Pi.single 0 q := fun pv q => by
    rw [hr]; simp only
    rw [add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero]
  have hrc : ∀ (pv : Fin N → Mom D) (q : Mom D), r pv q = Pi.single 0 (-q) + pv := fun pv q => by
    rw [hr, add_comm]
  -- weighted sequences and the splitting weight
  obtain ⟨F, hFdef⟩ : ∃ F : Mom D → ℝ, F = fun q => (1 + kSq q) ^ (s₁ / 2) * a q := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : (Fin N → Mom D) → ℝ, G = fun pv =>
      (1 + kSqN pv) ^ (s / 2) * (1 + kSq (totalMom pv)) ^ (s₂ / 2) * b pv := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w : Mom D → ℝ, w = fun x => (1 + kSq x) ^ (-σ / 2) := ⟨_, rfl⟩
  have hY1 : ∀ pv : Fin N → Mom D, 1 ≤ 1 + kSqN pv := fun pv => by linarith [kSqN_nonneg pv]
  have hF0 : ∀ q, 0 ≤ F q := fun q => by
    rw [hFdef]; exact mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (ha q)
  have hG0 : ∀ pv, 0 ≤ G pv := fun pv => by
    rw [hGdef]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hY1 pv]) _)
      (Real.rpow_nonneg (bracket_pos _).le _)) (hb pv)
  have hw0 : ∀ x, 0 ≤ w x := fun x => by rw [hwdef]; exact Real.rpow_nonneg (bracket_pos _).le _
  have hF2 : ∀ q, F q ^ 2 = (1 + kSq q) ^ s₁ * a q ^ 2 := fun q => by
    rw [hFdef, mul_pow, rpow_half_sq (bracket_pos _).le]
  have hG2 : ∀ pv, G pv ^ 2 = (1 + kSqN pv) ^ s * totWeight s₂ pv * b pv ^ 2 := fun pv => by
    rw [hGdef, mul_pow, mul_pow, rpow_half_sq (by linarith [hY1 pv]),
      rpow_half_sq (bracket_pos _).le]
    rfl
  have hw2 : ∀ x, w x ^ 2 = (1 + kSq x) ^ (-σ) := fun x => by
    rw [hwdef, rpow_half_sq (bracket_pos _).le]
  have hG2le : ∀ pv, G pv ^ 2 ≤ 2 ^ s * ((1 + kSqN pv ^ s) * totWeight s₂ pv * b pv ^ 2) :=
    fun pv => by
      rw [hG2]
      have h1 := paper_aux_rpow_le (kSqN_nonneg pv) hs
      have h2 : 0 ≤ totWeight s₂ pv * b pv ^ 2 :=
        mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (sq_nonneg _)
      calc (1 + kSqN pv) ^ s * totWeight s₂ pv * b pv ^ 2
          = (1 + kSqN pv) ^ s * (totWeight s₂ pv * b pv ^ 2) := by ring
        _ ≤ 2 ^ s * (1 + kSqN pv ^ s) * (totWeight s₂ pv * b pv ^ 2) := by gcongr
        _ = _ := by ring
  have hF2s : Summable fun q => F q ^ 2 := hAs.congr fun q => (hF2 q).symm
  have hG2s : Summable fun pv => G pv ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hG2le (hBs.mul_left _)
  have hnF : ∑' q, F q ^ 2 = ∑' q, (1 + kSq q) ^ s₁ * a q ^ 2 := tsum_congr hF2
  have hnG : ∑' pv, G pv ^ 2
      ≤ 2 ^ s * ∑' pv, (1 + kSqN pv ^ s) * totWeight s₂ pv * b pv ^ 2 := by
    rw [← tsum_mul_left]; exact Summable.tsum_le_tsum hG2le hG2s (hBs.mul_left _)
  -- the pointwise splitting bound
  have hpt : ∀ (pv : Fin N → Mom D) (q : Mom D),
      (1 + kSqN pv) ^ (s / 2) * (a q * b (r pv q))
        ≤ K * (w q * (F q * G (r pv q)) + w (totalMom pv - q) * (F q * G (r pv q))) := by
    intro pv q
    have hX : 1 + kSqN pv ≤ 2 * (1 + kSqN (r pv q)) + 2 * (1 + kSq q) := by
      have := kSqN_add_single_le (r pv q) q
      rw [← hrpv] at this
      linarith [kSqN_nonneg (r pv q), kSq_nonneg q]
    have hZY : 1 + kSq (totalMom (r pv q)) ≤ N * (1 + kSqN (r pv q)) := by
      have := kSq_totalMom_le (r pv q)
      nlinarith [kSqN_nonneg (r pv q)]
    have key := one_body_split (s := s) hs0 h₁ h₂ hσ hN1 (hY1 (r pv q)) (one_le_bracket q)
      (one_le_bracket (totalMom (r pv q))) (by linarith [hY1 pv]) hX hZY
    have hab : 0 ≤ a q * b (r pv q) := mul_nonneg (ha q) (hb (r pv q))
    rw [← hrP pv q]
    calc (1 + kSqN pv) ^ (s / 2) * (a q * b (r pv q))
        ≤ (K * ((1 + kSq q) ^ (s₁ / 2) * (1 + kSq (totalMom (r pv q))) ^ (s₂ / 2)
            * (1 + kSqN (r pv q)) ^ (s / 2))
            * ((1 + kSq q) ^ (-σ / 2) + (1 + kSq (totalMom (r pv q))) ^ (-σ / 2)))
            * (a q * b (r pv q)) := mul_le_mul_of_nonneg_right key hab
      _ = _ := by rw [hFdef, hGdef, hwdef]; ring
  -- inner summability and the sums of the weights
  have hS : ∀ pv, Summable fun q => (F q * G (r pv q)) ^ 2 := fun pv =>
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun q => by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (hG2s.le_tsum _ fun _ _ => sq_nonneg _) (sq_nonneg _))
      (hF2s.mul_right (∑' x, G x ^ 2))
  have hw2s : Summable fun q => w q ^ 2 := hφ.congr fun q => (hw2 q).symm
  have hw2eq : ∑' q, w q ^ 2 = c2 := tsum_congr hw2
  have hw2s' : ∀ P : Mom D, Summable fun q => w (P - q) ^ 2 := fun P =>
    ((Equiv.subLeft P).summable_iff (f := fun x => w x ^ 2)).mpr hw2s
  have hw2eq' : ∀ P : Mom D, ∑' q, w (P - q) ^ 2 = c2 := fun P => by
    rw [← hw2eq]; exact (Equiv.subLeft P).tsum_eq (fun x => w x ^ 2)
  -- Cauchy–Schwarz in `q` for the two pieces
  have hCS₁ : ∀ pv, (Summable fun q => w q * (F q * G (r pv q))) ∧
      (∑' q, w q * (F q * G (r pv q))) ^ 2 ≤ c2 * ∑' q, (F q * G (r pv q)) ^ 2 := fun pv => by
    have := ForMathlib.summable_mul_and_tsum_mul_sq_le hw0 (fun q => mul_nonneg (hF0 q) (hG0 _))
      hw2s (hS pv)
    rwa [hw2eq] at this
  have hCS₂ : ∀ pv, (Summable fun q => w (totalMom pv - q) * (F q * G (r pv q))) ∧
      (∑' q, w (totalMom pv - q) * (F q * G (r pv q))) ^ 2
        ≤ c2 * ∑' q, (F q * G (r pv q)) ^ 2 := fun pv => by
    have := ForMathlib.summable_mul_and_tsum_mul_sq_le (fun q => hw0 (totalMom pv - q))
      (fun q => mul_nonneg (hF0 q) (hG0 _)) (hw2s' (totalMom pv)) (hS pv)
    rwa [hw2eq'] at this
  have hab : ∀ pv, Summable fun q => a q * b (r pv q) := fun pv => by
    have hX1 : 1 ≤ (1 + kSqN pv) ^ (s / 2) := Real.one_le_rpow (hY1 pv) (by linarith)
    refine Summable.of_nonneg_of_le (fun q => mul_nonneg (ha _) (hb _)) (fun q => ?_)
      (((hCS₁ pv).1.add (hCS₂ pv).1).mul_left K)
    exact (le_mul_of_one_le_left (mul_nonneg (ha _) (hb _)) hX1).trans (hpt pv q)
  -- the shift-invariant double sum
  obtain ⟨hSs, hSsum⟩ := ForMathlib.summable_tsum_mul_add_and_eq (fun q => sq_nonneg (F q))
    (fun pv => sq_nonneg (G pv)) hF2s hG2s (fun q => (Pi.single 0 (-q) : Fin N → Mom D))
  have hSeq : ∀ pv, ∑' q, (F q * G (r pv q)) ^ 2
      = ∑' q, F q ^ 2 * G (Pi.single 0 (-q) + pv) ^ 2 := fun pv =>
    tsum_congr fun q => by rw [mul_pow, hrc]
  -- the pointwise bound in `p⃗`
  have hmain : ∀ pv, (1 + kSqN pv ^ s) * mulAbs a b pv ^ 2
      ≤ 8 * K ^ 2 * c2 * ∑' q, F q ^ 2 * G (Pi.single 0 (-q) + pv) ^ 2 := by
    intro pv
    obtain ⟨hs1, hT1⟩ := hCS₁ pv
    obtain ⟨hs2, hT2⟩ := hCS₂ pv
    rw [hSeq] at hT1 hT2
    have hM : mulAbs a b pv = ∑' q, a q * b (r pv q) := by simp only [mulAbs, hupd]
    set S := ∑' q, F q ^ 2 * G (Pi.single 0 (-q) + pv) ^ 2
    set T₁ := ∑' q, w q * (F q * G (r pv q))
    set T₂ := ∑' q, w (totalMom pv - q) * (F q * G (r pv q))
    have hT₁0 : 0 ≤ T₁ := tsum_nonneg fun q => mul_nonneg (hw0 _) (mul_nonneg (hF0 _) (hG0 _))
    have hT₂0 : 0 ≤ T₂ := tsum_nonneg fun q => mul_nonneg (hw0 _) (mul_nonneg (hF0 _) (hG0 _))
    set M := ∑' q, a q * b (r pv q)
    have hM0 : 0 ≤ M := tsum_nonneg fun q => mul_nonneg (ha _) (hb _)
    have hXM : (1 + kSqN pv) ^ (s / 2) * M ≤ K * (T₁ + T₂) := by
      rw [← tsum_mul_left, ← hs1.tsum_add hs2, ← tsum_mul_left]
      exact Summable.tsum_le_tsum (hpt pv) ((hab pv).mul_left _) ((hs1.add hs2).mul_left _)
    have hW : 1 + kSqN pv ^ s ≤ 2 * ((1 + kSqN pv) ^ (s / 2)) ^ 2 := by
      rw [rpow_half_sq (by linarith [hY1 pv])]
      have hk := kSqN_nonneg pv
      have h1 : kSqN pv ^ s ≤ (1 + kSqN pv) ^ s := Real.rpow_le_rpow hk (by linarith) hs
      have h2 : 1 ≤ (1 + kSqN pv) ^ s := Real.one_le_rpow (by linarith) hs
      linarith
    have hsq2 : (T₁ + T₂) ^ 2 ≤ 2 * (T₁ ^ 2 + T₂ ^ 2) := by nlinarith [sq_nonneg (T₁ - T₂)]
    have hXM0 : 0 ≤ (1 + kSqN pv) ^ (s / 2) * M :=
      mul_nonneg (Real.rpow_nonneg (by linarith [hY1 pv]) _) hM0
    rw [hM]
    calc (1 + kSqN pv ^ s) * M ^ 2 ≤ 2 * ((1 + kSqN pv) ^ (s / 2)) ^ 2 * M ^ 2 := by
          gcongr
      _ = 2 * ((1 + kSqN pv) ^ (s / 2) * M) ^ 2 := by ring
      _ ≤ 2 * (K * (T₁ + T₂)) ^ 2 := by gcongr
      _ = 2 * K ^ 2 * (T₁ + T₂) ^ 2 := by ring
      _ ≤ 2 * K ^ 2 * (2 * (T₁ ^ 2 + T₂ ^ 2)) := by gcongr
      _ ≤ 2 * K ^ 2 * (2 * (c2 * S + c2 * S)) := by gcongr
      _ = 8 * K ^ 2 * c2 * S := by ring
  have hL0 : ∀ pv, 0 ≤ (1 + kSqN pv ^ s) * mulAbs a b pv ^ 2 := fun pv =>
    mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (kSqN_nonneg pv) s)) (sq_nonneg _)
  have hRs := hSs.mul_left (8 * K ^ 2 * c2)
  have hLs := Summable.of_nonneg_of_le hL0 hmain hRs
  refine ⟨fun pv => ?_, hLs, ?_⟩
  · simp only [hupd]; exact hab pv
  · refine (Summable.tsum_le_tsum hmain hLs hRs).trans ?_
    rw [tsum_mul_left, hSsum, hnF]
    have hA0 : 0 ≤ ∑' q, (1 + kSq q) ^ s₁ * a q ^ 2 :=
      tsum_nonneg fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (sq_nonneg _)
    calc 8 * K ^ 2 * c2 * ((∑' q, (1 + kSq q) ^ s₁ * a q ^ 2) * ∑' x, G x ^ 2)
        ≤ 8 * K ^ 2 * c2 * ((∑' q, (1 + kSq q) ^ s₁ * a q ^ 2)
          * (2 ^ s * ∑' pv, (1 + kSqN pv ^ s) * totWeight s₂ pv * b pv ^ 2)) := by gcongr
      _ = _ := by ring

/-- The core of Lemma 3.4 for nonnegative sequences:
`∑_{p⃗} (1 + |p⃗|^{2s}) (∑_q a(q) b(p⃗ - q e₁))²
  ≤ C (∑_q ⟨q⟩^{2s₁} a(q)²) (∑_{p⃗} (1 + |p⃗|^{2s}) ⟨P⟩^{2s₂} b(p⃗)²)`. -/
theorem mulAbs_bound {s : ℕ} {s₁ s₂ : ℝ} (h₁ : (s : ℝ) ≤ s₁) (h₂ : 0 ≤ s₂)
    (hsum : (D : ℝ) / 2 < s₁ + s₂) :
    ∃ C ≥ 0, ∀ (a : Mom D → ℝ) (b : (Fin N → Mom D) → ℝ), (∀ q, 0 ≤ a q) → (∀ pv, 0 ≤ b pv) →
      Summable (fun q => (1 + kSq q) ^ s₁ * a q ^ 2) →
      Summable (fun pv => (1 + kSqN pv ^ s) * totWeight s₂ pv * b pv ^ 2) →
      (∀ pv, Summable fun q => a q * b (Function.update pv 0 (pv 0 - q))) ∧
      Summable (fun pv => (1 + kSqN pv ^ s) * mulAbs a b pv ^ 2) ∧
      ∑' pv, (1 + kSqN pv ^ s) * mulAbs a b pv ^ 2
        ≤ C * (∑' q, (1 + kSq q) ^ s₁ * a q ^ 2)
          * ∑' pv, (1 + kSqN pv ^ s) * totWeight s₂ pv * b pv ^ 2 := by
  simpa only [Real.rpow_natCast] using
    paper_aux_mulAbs_bound_real (N := N) (D := D) (Nat.cast_nonneg s) h₁ h₂ hsum

/-- The one-body product estimate in the many-body Sobolev class of real order. -/
theorem paper_aux_mulOne_bound_real {s s₁ s₂ : ℝ} (hs : 0 ≤ s) (h₁ : s ≤ s₁) (h₂ : 0 ≤ s₂)
    (hsum : (D : ℝ) / 2 < s₁ + s₂) :
    ∃ C ≥ 0, ∀ (f : Fn D) (Ψ : Wf N D),
      Summable (fun q => (1 + kSq q) ^ s₁ * ‖f q‖ ^ 2) →
      Summable (fun pv => (1 + kSqN pv ^ s) * totWeight s₂ pv * ‖Ψ pv‖ ^ 2) →
      (∀ pv, Summable fun q => ‖f q * Ψ (Function.update pv 0 (pv 0 - q))‖) ∧
      MemHsRN s (mulOne f Ψ) ∧
      normHsRSqN s (mulOne f Ψ)
        ≤ C * (∑' q, (1 + kSq q) ^ s₁ * ‖f q‖ ^ 2)
          * ∑' pv, (1 + kSqN pv ^ s) * totWeight s₂ pv * ‖Ψ pv‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := paper_aux_mulAbs_bound_real (N := N) (D := D) hs h₁ h₂ hsum
  refine ⟨C, hC, fun f Ψ hf hΨ => ?_⟩
  obtain ⟨hpt, hsm, hle⟩ := hb (fun q => ‖f q‖) (fun pv => ‖Ψ pv‖) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) hf hΨ
  have habs : ∀ pv, Summable fun q => ‖f q * Ψ (Function.update pv 0 (pv 0 - q))‖ := fun pv => by
    simpa only [norm_mul] using hpt pv
  have hnorm : ∀ pv, ‖mulOne f Ψ pv‖ ≤ mulAbs (fun q => ‖f q‖) (fun pv => ‖Ψ pv‖) pv :=
    fun pv => by
      refine (norm_tsum_le_tsum_norm (habs pv)).trans_eq ?_
      simp only [mulAbs, norm_mul]
  have hw : ∀ pv : Fin N → Mom D, 0 ≤ 1 + kSqN pv ^ s := fun pv =>
    add_nonneg zero_le_one (Real.rpow_nonneg (kSqN_nonneg pv) s)
  have hle' : ∀ pv, (1 + kSqN pv ^ s) * ‖mulOne f Ψ pv‖ ^ 2
      ≤ (1 + kSqN pv ^ s) * mulAbs (fun q => ‖f q‖) (fun pv => ‖Ψ pv‖) pv ^ 2 := fun pv => by
    have := hw pv
    gcongr
    exact hnorm pv
  have hmem : MemHsRN s (mulOne f Ψ) :=
    Summable.of_nonneg_of_le (fun pv => mul_nonneg (hw pv) (sq_nonneg _)) hle' hsm
  exact ⟨habs, hmem, (Summable.tsum_le_tsum hle' hmem hsm).trans hle⟩

/-- **Lemma 3.4** (one-body products): `‖fΨ‖²_{H^s} ≤ C ‖f‖²_{H^{s₁}} ‖⟨𝒫⟩^{s₂} Ψ‖²_{H^s}` for
`0 ≤ s ≤ s₁`, `0 ≤ s₂`, `s₁ + s₂ > D/2`; the defining series of `fΨ` converges absolutely. -/
theorem mulOne_bound {s : ℕ} {s₁ s₂ : ℝ} (h₁ : (s : ℝ) ≤ s₁) (h₂ : 0 ≤ s₂)
    (hsum : (D : ℝ) / 2 < s₁ + s₂) :
    ∃ C ≥ 0, ∀ (f : Fn D) (Ψ : Wf N D),
      Summable (fun q => (1 + kSq q) ^ s₁ * ‖f q‖ ^ 2) →
      Summable (fun pv => (1 + kSqN pv ^ s) * totWeight s₂ pv * ‖Ψ pv‖ ^ 2) →
      (∀ pv, Summable fun q => ‖f q * Ψ (Function.update pv 0 (pv 0 - q))‖) ∧
      MemHsN s (mulOne f Ψ) ∧
      normHsSqN s (mulOne f Ψ)
        ≤ C * (∑' q, (1 + kSq q) ^ s₁ * ‖f q‖ ^ 2)
          * ∑' pv, (1 + kSqN pv ^ s) * totWeight s₂ pv * ‖Ψ pv‖ ^ 2 := by
  simpa only [Real.rpow_natCast, memHsRN_natCast_iff, normHsRSqN_natCast] using
    paper_aux_mulOne_bound_real (N := N) (D := D) (Nat.cast_nonneg s) h₁ h₂ hsum

/-- Lemma 3.4, first special case (`D ≤ 3`): `‖fΨ‖₂² ≤ C ‖f‖²_{H¹} ‖⟨𝒫⟩Ψ‖₂²`. -/
theorem mulOne_bound_L2 (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ (f : Fn D) (Ψ : Wf N D), MemHs 1 f →
      Summable (fun pv => totWeight 1 pv * ‖Ψ pv‖ ^ 2) →
      MemL2N (mulOne f Ψ) ∧
      normL2SqN (mulOne f Ψ) ≤ C * normHsSq 1 f * totNormSq 1 (fun pv => ‖Ψ pv‖) := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨C, hC, hb⟩ := mulOne_bound (N := N) (D := D) (s := 0) (s₁ := 1) (s₂ := 1)
    (by norm_num) (by norm_num) (by linarith)
  refine ⟨C, hC, fun f Ψ hf hΨ => ?_⟩
  have hf0 : Summable fun m => (1 + kSq m ^ 1) * ‖f m‖ ^ 2 := hf
  have hf' : Summable fun q => (1 + kSq q) ^ (1 : ℝ) * ‖f q‖ ^ 2 := by
    simpa only [Real.rpow_one, pow_one] using hf0
  have hΨ' : Summable fun pv => (1 + kSqN pv ^ 0) * totWeight 1 pv * ‖Ψ pv‖ ^ 2 :=
    (hΨ.mul_left 2).congr fun pv => by norm_num; ring
  obtain ⟨-, hs, hle⟩ := hb f Ψ hf' hΨ'
  have e1 : normHsSqN 0 (mulOne f Ψ) = 2 * normL2SqN (mulOne f Ψ) := by
    unfold normHsSqN normL2SqN
    rw [← tsum_mul_left]
    congr 1; ext pv; norm_num
  have e2 : ∑' q, (1 + kSq q) ^ (1 : ℝ) * ‖f q‖ ^ 2 = normHsSq 1 f := by
    unfold normHsSq; simp only [Real.rpow_one, pow_one]
  have e3 : ∑' pv, (1 + kSqN pv ^ 0) * totWeight 1 pv * ‖Ψ pv‖ ^ 2
      = 2 * totNormSq 1 (fun pv => ‖Ψ pv‖) := by
    unfold totNormSq
    rw [← tsum_mul_left]
    congr 1; ext pv; norm_num; ring
  have hs0 : Summable fun pv => (1 + kSqN pv ^ 0) * ‖mulOne f Ψ pv‖ ^ 2 := hs
  refine ⟨(hs0.mul_left (1 / 2)).congr fun pv => by simp only [pow_zero]; ring, ?_⟩
  rw [e1, e2, e3] at hle
  linarith

/-- Lemma 3.4, second special case (`D ≤ 3`, `s ≤ 2`):
`‖fΨ‖²_{H^s} ≤ C ‖f‖²_{H^s} ‖⟨𝒫⟩^{2-s}Ψ‖²_{H^s}`. -/
theorem mulOne_bound_Hs (hD : D ≤ 3) {s : ℕ} (hs : s ≤ 2) :
    ∃ C ≥ 0, ∀ (f : Fn D) (Ψ : Wf N D), MemHs s f →
      Summable (fun pv => (1 + kSqN pv ^ s) * totWeight (2 - s) pv * ‖Ψ pv‖ ^ 2) →
      MemHsN s (mulOne f Ψ) ∧
      normHsSqN s (mulOne f Ψ)
        ≤ C * normHsSq s f * ∑' pv, (1 + kSqN pv ^ s) * totWeight (2 - s) pv * ‖Ψ pv‖ ^ 2 := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  have hsr : (s : ℝ) ≤ 2 := by exact_mod_cast hs
  obtain ⟨C, hC, hb⟩ := mulOne_bound (N := N) (D := D) (s := s) (s₁ := s) (s₂ := 2 - s) le_rfl
    (by linarith) (by linarith)
  refine ⟨C * 2 ^ s, by positivity, fun f Ψ hf hΨ => ?_⟩
  have hf0 : Summable fun m => (1 + kSq m ^ s) * ‖f m‖ ^ 2 := hf
  have hfle : ∀ q, (1 + kSq q) ^ (s : ℝ) * ‖f q‖ ^ 2 ≤ 2 ^ s * ((1 + kSq q ^ s) * ‖f q‖ ^ 2) :=
    fun q => by
      rw [Real.rpow_natCast, ← mul_assoc]
      gcongr
      exact one_add_pow_le (kSq_nonneg q) s
  have hf' : Summable fun q => (1 + kSq q) ^ (s : ℝ) * ‖f q‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _)
      (sq_nonneg _)) hfle (hf0.mul_left _)
  obtain ⟨-, hs', hle⟩ := hb f Ψ hf' hΨ
  refine ⟨hs', hle.trans ?_⟩
  have hA : ∑' q, (1 + kSq q) ^ (s : ℝ) * ‖f q‖ ^ 2 ≤ 2 ^ s * normHsSq s f := by
    rw [normHsSq, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hfle hf' (hf0.mul_left _)
  have hB0 : 0 ≤ ∑' pv, (1 + kSqN pv ^ s) * totWeight (2 - s) pv * ‖Ψ pv‖ ^ 2 :=
    tsum_nonneg fun pv => mul_nonneg (mul_nonneg (by have := kSqN_nonneg pv; positivity)
      (Real.rpow_nonneg (bracket_pos _).le _)) (sq_nonneg _)
  calc C * (∑' q, (1 + kSq q) ^ (s : ℝ) * ‖f q‖ ^ 2)
        * ∑' pv, (1 + kSqN pv ^ s) * totWeight (2 - s) pv * ‖Ψ pv‖ ^ 2
      ≤ C * (2 ^ s * normHsSq s f)
        * ∑' pv, (1 + kSqN pv ^ s) * totWeight (2 - s) pv * ‖Ψ pv‖ ^ 2 := by gcongr
    _ = _ := by ring

/-! ### Link with the external potential -/

/-- `mulOne V Ψ` is the `j = 0` summand of the external potential `∑ⱼ V(x_j)`. -/
theorem potAct_eq_mulOne_add (V : Fn D) (Ψ : Wf N D) (pv : Fin N → Mom D) :
    potAct V Ψ pv = mulOne V Ψ pv
      + ∑ j ∈ Finset.univ.erase 0, ∑' q, V q * Ψ (Function.update pv j (pv j - q)) :=
  (Finset.add_sum_erase _ (fun j => ∑' q, V q * Ψ (Function.update pv j (pv j - q)))
    (Finset.mem_univ 0)).symm

end Main

/-- For one particle the external potential is the one-body product. -/
theorem potAct_eq_mulOne (V : Fn D) (Ψ : Wf 1 D) : potAct V Ψ = mulOne V Ψ := by
  funext pv
  simp only [potAct, mulOne, Fin.sum_univ_one]

end QM.ManyBody.Torus
