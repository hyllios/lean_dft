/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.NLS.EnergyLip
import ForMathlib.Analysis.Normed.WeightedL2
import ForMathlib.Analysis.SpecialFunctions.Inequalities
import ForMathlib.Analysis.Fourier.TorusMomenta

/-!
# The three estimates in the energy inequality of Lemma 3.11

With `δ = Ψ - Ψ̃`, `u = V_Ψ - V_Ψ̃` and the one-body potential `∑ⱼ f(x_j)` (`potAct`), the time
derivative of the energy of Lemma 3.11 of arXiv:2611.22942 is a sum of pairings controlled here:

* `ne_inner_potAct_bound`: `|⟨∑ⱼ f(x_j) Φ, Y⟩|² ≤ C ‖Y‖²₂ ‖f‖²_{H^{s₁}} ‖⟨𝒫⟩^{s₂} Φ‖²₂`
  (Lemma 3.4, `s₁ + s₂ > D/2`);
* `ne_comm_bound` (the first term of (3.18)): `|Im ⟨∑ⱼ V(x_j) δ, -Δδ⟩| ≤ K ‖V‖_{H²} ‖δ‖²_{H¹}`,
  from the commutator identity: `|p_j - q|² - |p_j|² = |q|² - 2 q·p_j`;
* `ne_kin_rem_bound` (the term `A₁` of (3.19) after the continuity-equation cancellation):
  `|⟨∑ⱼ u(x_j) δ, -ΔΨ⟩| ≤ K ‖u‖₂ ‖Ψ‖_{H¹₂} ‖δ‖_{H¹}`. Here `|p⃗|² ≤ |p⃗||r⃗| + |p_j||q|`,
  `r⃗ = p⃗ - q e_j`, and `|q| ≤ |P| + |P - q|` move every derivative off `u`.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## Elementary facts -/

/-- **The splitting of `|p⃗|²`**: with `r⃗ = p⃗ - q e_j`, `P = ∑ pᵢ`, `R = ∑ rᵢ = P - q`,
`|p⃗|² ≤ |p⃗| |r⃗| + |p_j| (|P| + |R|)`. -/
theorem ne_kSqN_le_split (p : Fin N → Mom D) (j : Fin N) (q : Mom D) :
    kSqN p ≤ √(kSqN p) * √(kSqN (Function.update p j (p j - q)))
      + √(kSq (p j)) * (√(kSq (totalMom p))
        + √(kSq (totalMom (Function.update p j (p j - q))))) := by
  set r := Function.update p j (p j - q) with hr
  -- `|p⃗|² = ∑ᵢ pᵢ·rᵢ + p_j·q`
  have hdot : ∀ i, kDot (p i) (r i)
      = Function.update (fun i => kSq (p i)) j (kDot (p j) (p j - q)) i := by
    intro i
    by_cases h : i = j
    · subst h; simp [hr]
    · simp [hr, h, ne_kDot_self]
  have hsum : ∑ i, kDot (p i) (r i) = kSqN p - kDot (p j) q := by
    simp_rw [hdot]
    rw [Finset.sum_update_of_mem (Finset.mem_univ j), kSqN,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
    have := qb_kDot_sub (p j) (p j) q
    rw [ne_kDot_self] at this
    linarith
  have hcs : ∑ i, kDot (p i) (r i) ≤ √(kSqN p) * √(kSqN r) := by
    refine (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (abs_kDot_le (p i) (r i))).trans ?_
    exact Real.sum_sqrt_mul_sqrt_le _ (fun i => kSq_nonneg (p i)) (fun i => kSq_nonneg (r i))
  have hR : totalMom r = totalMom p - q := by
    simp only [hr, totalMom]
    have := Finset.sum_update_of_mem (Finset.mem_univ j) p (p j - q)
    rw [this, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
    abel
  have hq : √(kSq q) ≤ √(kSq (totalMom p)) + √(kSq (totalMom r)) := by
    have h1 : q = totalMom p + -(totalMom r) := by rw [hR]; abel
    rw [h1]
    refine (sqrt_kSq_add_le _ _).trans ?_
    rw [kSq_neg]
  have hpq : kDot (p j) q ≤ √(kSq (p j)) * (√(kSq (totalMom p)) + √(kSq (totalMom r))) :=
    (le_abs_self _).trans ((abs_kDot_le _ _).trans
      (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _)))
  linarith

/-! ## Pairings with a one-body potential -/

section Pairing

variable [NeZero N]

/-- **Lemma 3.4, paired**: `|⟨∑ⱼ f(x_j) Φ, Y⟩|² ≤ C ‖Y‖²₂ ‖f‖²_{H^{s₁}} ‖⟨𝒫⟩^{s₂} Φ‖²₂`. -/
theorem ne_inner_potAct_bound {s₁ s₂ : ℝ} (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂)
    (hsum : (D : ℝ) / 2 < s₁ + s₂) :
    ∃ C ≥ 0, ∀ (f : Fn D) (Φ Y : Wf N D),
      Summable (fun q => (1 + kSq q) ^ s₁ * ‖f q‖ ^ 2) →
      Summable (fun p => totWeight s₂ p * ‖Φ p‖ ^ 2) → MemL2N Y →
      Summable (fun p => conj (potAct f Φ p) * Y p) ∧
      ‖innerN (potAct f Φ) Y‖ ^ 2 ≤ C * normL2SqN Y * (∑' q, (1 + kSq q) ^ s₁ * ‖f q‖ ^ 2)
        * ∑' p, totWeight s₂ p * ‖Φ p‖ ^ 2 := by
  obtain ⟨C1, hC1, hb⟩ := ne_mulJ_pair (N := N) (D := D) h₁ h₂ hsum
  refine ⟨N * N * C1, by positivity, fun f Φ Y hf hΦ hY => ?_⟩
  have hj := fun j => hb j (fun p => ‖Y p‖) (fun q => ‖f q‖) (fun r => ‖Φ r‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hY hf hΦ
  obtain ⟨hs, hle⟩ := ne_norm_inner_potAct_le (fun j => (hj j).1) (fun j => (hj j).2.1)
  refine ⟨hs, ?_⟩
  set F := ∑' q, (1 + kSq q) ^ s₁ * ‖f q‖ ^ 2
  set B := ∑' p, totWeight s₂ p * ‖Φ p‖ ^ 2
  set T : Fin N → ℝ := fun j =>
    ∑' p, ‖Y p‖ * neMulJ j (fun q => ‖f q‖) (fun r => ‖Φ r‖) p with hT
  have hT0 : ∀ j, 0 ≤ T j := fun j => tsum_nonneg fun p =>
    mul_nonneg (norm_nonneg _) (ne_neMulJ_nonneg j (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _) p)
  have h1 : ‖innerN (potAct f Φ) Y‖ ^ 2 ≤ (∑ j, T j) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have h2 : (∑ j, T j) ^ 2 ≤ N * ∑ j, T j ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := T)
  have h3 : ∑ j, T j ^ 2 ≤ ∑ _j : Fin N, C1 * normL2SqN Y * F * B :=
    Finset.sum_le_sum fun j _ => (hj j).2.2
  have h4 : ∑ _j : Fin N, C1 * normL2SqN Y * F * B = N * (C1 * normL2SqN Y * F * B) := by
    simp
  calc ‖innerN (potAct f Φ) Y‖ ^ 2 ≤ N * ∑ j, T j ^ 2 := h1.trans h2
    _ ≤ N * (N * (C1 * normL2SqN Y * F * B)) :=
        mul_le_mul_of_nonneg_left (h3.trans h4.le) (Nat.cast_nonneg _)
    _ = _ := by ring

end Pairing

section Norms

variable [NeZero N]

/-- `‖⟨𝒫⟩ δ‖²₂ ≤ N ‖δ‖²_{H¹}`. -/
theorem ne_totNormSq_one_le {δ : Wf N D} (hδ : MemHsN 1 δ) :
    Summable (fun p => totWeight 1 p * ‖δ p‖ ^ 2) ∧
      totNormSq 1 (fun p => ‖δ p‖) ≤ N * normHsSqN 1 δ := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hle : ∀ p, totWeight 1 p * ‖δ p‖ ^ 2 ≤ N * ((1 + kSqN p ^ 1) * ‖δ p‖ ^ 2) := fun p => by
    rw [totWeight, Real.rpow_one, pow_one]
    have h1 := kSq_totalMom_le p
    have h2 := kSqN_nonneg p
    have h3 : 1 + kSq (totalMom p) ≤ N * (1 + kSqN p) := by nlinarith
    nlinarith [sq_nonneg ‖δ p‖]
  have hs := Summable.of_nonneg_of_le (fun p => mul_nonneg (ne_totWeight_nonneg 1 p)
    (sq_nonneg _)) hle (hδ.mul_left _)
  refine ⟨hs, (Summable.tsum_le_tsum hle hs (hδ.mul_left _)).trans_eq ?_⟩
  rw [tsum_mul_left]
  rfl

omit [NeZero N] in
/-- `∑ |p_j|² |δ|² ≤ ‖δ‖²_{H¹}`. -/
theorem ne_part_j_le {δ : Wf N D} (hδ : MemHsN 1 δ) (j : Fin N) :
    Summable (fun p => (√(kSq (p j)) * ‖δ p‖) ^ 2) ∧
      ∑' p, (√(kSq (p j)) * ‖δ p‖) ^ 2 ≤ normHsSqN 1 δ := by
  have hle : ∀ p, (√(kSq (p j)) * ‖δ p‖) ^ 2 ≤ (1 + kSqN p ^ 1) * ‖δ p‖ ^ 2 := fun p => by
    rw [mul_pow, Real.sq_sqrt (kSq_nonneg _), pow_one]
    exact mul_le_mul_of_nonneg_right (by linarith [kSq_le_kSqN p j]) (sq_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hδ
  exact ⟨hs, Summable.tsum_le_tsum hle hs hδ⟩

end Norms

/-! ## The commutator term -/

section Comm

variable [NeZero N]

/-- **The first term of (3.18)**: `|Im ⟨∑ⱼ V(x_j) δ, -Δδ⟩| ≤ K ‖V‖_{H²} ‖δ‖²_{H¹}` for real
`V ∈ H²`, `δ ∈ H²` (`D ≤ 3`). -/
theorem ne_comm_bound (hD : D ≤ 3) :
    ∃ K ≥ 0, ∀ (V : Fn D) (δ : Wf N D), IsReal V → MemHs 2 V → MemHsN 2 δ →
      |(innerN (potAct V δ) (kinAct δ)).im| ≤ K * √(normHsSq 2 V) * normHsSqN 1 δ := by
  have hDr : (D : ℝ) / 2 < 1 + 1 := by
    have : (D : ℝ) ≤ 3 := by exact_mod_cast hD
    linarith
  obtain ⟨CA, hCA, hA⟩ := ne_mulJ_pair (N := N) (D := D) zero_le_one zero_le_one hDr
  obtain ⟨CB, hCB, hB⟩ := ne_rhoJ_bound (N := N) (D := D) zero_le_one zero_le_one hDr
  refine ⟨N * (√(CB * N ^ 2) + 2 * √(CA * 2 * N)), by positivity,
    fun V δ hVr hV hδ => ?_⟩
  obtain ⟨hδ1, -⟩ := ne_memHsN_one hδ
  set e := normHsSqN 1 δ with he_def
  have he : 0 ≤ e := ne_normHsSqN_nonneg 1 δ
  set BV := normHsSq 2 V with hBV
  have hBV0 : 0 ≤ BV := tsum_nonneg fun m => mul_nonneg (by
    have := kSq_nonneg m; positivity) (sq_nonneg _)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  obtain ⟨sδ1, nδ1⟩ := ne_totNormSq_one_le hδ1
  -- the norms of `V`
  have lV1 : ∀ q : Mom D, (1 + kSq q) ^ (1 : ℝ) * (√(kSq q) * ‖V q‖) ^ 2
      ≤ 2 * ((1 + kSq q ^ 2) * ‖V q‖ ^ 2) := fun q => by
    rw [Real.rpow_one, mul_pow, Real.sq_sqrt (kSq_nonneg _)]
    have := sq_nonneg (kSq q - 1)
    have := kSq_nonneg q
    nlinarith [sq_nonneg ‖V q‖]
  have sV1 := Summable.of_nonneg_of_le (fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _)
    (sq_nonneg _)) lV1 (hV.mul_left 2)
  have nV1 : ∑' q : Mom D, (1 + kSq q) ^ (1 : ℝ) * (√(kSq q) * ‖V q‖) ^ 2 ≤ 2 * BV := by
    refine (Summable.tsum_le_tsum lV1 sV1 (hV.mul_left 2)).trans_eq ?_
    rw [tsum_mul_left]
    rfl
  have lV2 : ∀ q : Mom D, (kSq q * ‖V q‖) ^ 2 ≤ (1 + kSq q ^ 2) * ‖V q‖ ^ 2 := fun q => by
    rw [mul_pow]; nlinarith [sq_nonneg ‖V q‖]
  have sV2 := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) lV2 hV
  have nV2 : ∑' q : Mom D, (kSq q * ‖V q‖) ^ 2 ≤ BV := Summable.tsum_le_tsum lV2 sV2 hV
  -- the commutator identity
  set Z := innerN (potAct V δ) (kinAct δ)
  have hZ := ne_potAct_kin_sub_conj hD hVr hV.memL2 hδ
  have hIm : |Z.im| = ‖Z - conj Z‖ / 2 := by
    rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_two]
    ring
  rw [hIm, hZ]
  -- each particle
  have hj : ∀ j : Fin N, ‖∑' p, ∑' q, ((kSq (p j - q) - kSq (p j) : ℝ) : ℂ)
      * (conj (δ p) * (V q * δ (Function.update p j (p j - q))))‖
        ≤ 2 * ((√(CB * N ^ 2) + 2 * √(CA * 2 * N)) * √BV * e) := by
    intro j
    obtain ⟨p1, s1, b1⟩ := hB j (fun p => ‖δ p‖) (fun q => kSq q * ‖V q‖) (fun r => ‖δ r‖)
      (fun _ => norm_nonneg _) (fun q => mul_nonneg (kSq_nonneg q) (norm_nonneg _))
      (fun _ => norm_nonneg _) sδ1 sV2 sδ1
    obtain ⟨p2, s2, b2⟩ := hA j (fun p => √(kSq (p j)) * ‖δ p‖) (fun q => √(kSq q) * ‖V q‖)
      (fun r => ‖δ r‖) (fun _ => by positivity) (fun _ => by positivity) (fun _ => norm_nonneg _)
      (ne_part_j_le hδ1 j).1 sV1 sδ1
    set T1 := ∑' p, ‖δ p‖ * neMulJ j (fun q => kSq q * ‖V q‖) (fun r => ‖δ r‖) p
    set T2 := ∑' p, √(kSq (p j)) * ‖δ p‖
      * neMulJ j (fun q => √(kSq q) * ‖V q‖) (fun r => ‖δ r‖) p
    have hM : ∀ p, Summable fun q => ‖δ p‖ * (kSq q * ‖V q‖ * ‖δ (Function.update p j (p j - q))‖)
        + 2 * (√(kSq (p j)) * ‖δ p‖ * (√(kSq q) * ‖V q‖
          * ‖δ (Function.update p j (p j - q))‖)) :=
      fun p => ((p1 p).mul_left _).add (((p2 p).mul_left _).mul_left 2)
    have hMsum : ∀ p, ∑' q, (‖δ p‖ * (kSq q * ‖V q‖ * ‖δ (Function.update p j (p j - q))‖)
        + 2 * (√(kSq (p j)) * ‖δ p‖ * (√(kSq q) * ‖V q‖
          * ‖δ (Function.update p j (p j - q))‖)))
        = ‖δ p‖ * neMulJ j (fun q => kSq q * ‖V q‖) (fun r => ‖δ r‖) p
          + 2 * (√(kSq (p j)) * ‖δ p‖
            * neMulJ j (fun q => √(kSq q) * ‖V q‖) (fun r => ‖δ r‖) p) := fun p => by
      rw [((p1 p).mul_left _).tsum_add (((p2 p).mul_left _).mul_left 2), tsum_mul_left,
        tsum_mul_left, tsum_mul_left]
      rfl
    have hGM : ∀ p q, ‖((kSq (p j - q) - kSq (p j) : ℝ) : ℂ)
        * (conj (δ p) * (V q * δ (Function.update p j (p j - q))))‖
        ≤ ‖δ p‖ * (kSq q * ‖V q‖ * ‖δ (Function.update p j (p j - q))‖)
          + 2 * (√(kSq (p j)) * ‖δ p‖ * (√(kSq q) * ‖V q‖
            * ‖δ (Function.update p j (p j - q))‖)) := fun p q => by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      have hd := ne_kSq_sub_diff_le (p j) q
      have h0 : 0 ≤ ‖δ p‖ * (‖V q‖ * ‖δ (Function.update p j (p j - q))‖) := by positivity
      calc |kSq (p j - q) - kSq (p j)| * (‖δ p‖ * (‖V q‖ * ‖δ (Function.update p j (p j - q))‖))
          ≤ (kSq q + 2 * (√(kSq (p j)) * √(kSq q)))
            * (‖δ p‖ * (‖V q‖ * ‖δ (Function.update p j (p j - q))‖)) :=
            mul_le_mul_of_nonneg_right hd h0
        _ = _ := by ring
    have hle := ne_norm_dtsum_le hGM hM ((s1.add (s2.mul_left 2)).congr fun p => (hMsum p).symm)
    rw [tsum_congr hMsum, s1.tsum_add (s2.mul_left 2), tsum_mul_left] at hle
    have hT1 : T1 ≤ √(CB * N ^ 2) * √BV * e := by
      refine ne_le_sqrt_e (by positivity) hBV0 he (b1.trans ?_)
      have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left nδ1 hCB) nV2
        (tsum_nonneg fun _ => sq_nonneg _) (by positivity)) nδ1
        (tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 1 p) (sq_nonneg _)) (by positivity)
      exact this.trans (le_of_eq (by ring))
    have hT2 : T2 ≤ √(CA * 2 * N) * √BV * e := by
      refine ne_le_sqrt_e (by positivity) hBV0 he (b2.trans ?_)
      have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (ne_part_j_le hδ1 j).2 hCA) nV1
        (tsum_nonneg fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _) (sq_nonneg _))
        (by positivity)) nδ1
        (tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 1 p) (sq_nonneg _)) (by positivity)
      exact this.trans (le_of_eq (by ring))
    have hp1 : 0 ≤ √(CB * N ^ 2) * √BV * e := by positivity
    have hp2 : 0 ≤ √(CA * 2 * N) * √BV * e := by positivity
    linarith
  have hsum : ‖∑ j : Fin N, ∑' p, ∑' q, ((kSq (p j - q) - kSq (p j) : ℝ) : ℂ)
      * (conj (δ p) * (V q * δ (Function.update p j (p j - q))))‖
      ≤ N * (2 * ((√(CB * N ^ 2) + 2 * √(CA * 2 * N)) * √BV * e)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc ‖∑ j, ∑' p, ∑' q, ((kSq (p j - q) - kSq (p j) : ℝ) : ℂ)
          * (conj (δ p) * (V q * δ (Function.update p j (p j - q))))‖ / 2
      ≤ N * (2 * ((√(CB * N ^ 2) + 2 * √(CA * 2 * N)) * √BV * e)) / 2 := by gcongr
    _ = _ := by ring

end Comm

/-! ## The kinetic remainder after the continuity-equation cancellation -/

section Rem

variable [NeZero N]

omit [NeZero N] in
/-- Weighted norms of `Ψ ∈ H¹₂`: `‖⟨𝒫⟩^s √g Ψ‖²₂ ≤ 2 ‖Ψ‖²_{H¹₂}` when
`⟨P⟩^{2s} g ≤ ⟨P⟩⁴ (1 + |p⃗|²)`. -/
theorem ne_normA {Ψ : Wf N D} (hΨ : MemH12 Ψ) {s : ℝ} {g : (Fin N → Mom D) → ℝ}
    (hg0 : ∀ p, 0 ≤ g p) (hg : ∀ p, totWeight s p * g p ≤ totWeight 2 p * (1 + kSqN p)) :
    Summable (fun p => totWeight s p * (√(g p) * ‖Ψ p‖) ^ 2) ∧
      totNormSq s (fun p => √(g p) * ‖Ψ p‖) ≤ 2 * normH12Sq Ψ := by
  have hle : ∀ p, totWeight s p * (√(g p) * ‖Ψ p‖) ^ 2
      ≤ 2 * ((1 + kSq (totalMom p) ^ 2) * (1 + kSqN p) * ‖Ψ p‖ ^ 2) := fun p => by
    rw [mul_pow, Real.sq_sqrt (hg0 p)]
    have h1 := mul_le_mul_of_nonneg_right (hg p) (sq_nonneg ‖Ψ p‖)
    have h2 := qb_totWeight_two_le p
    have h3 : 0 ≤ (1 + kSqN p) * ‖Ψ p‖ ^ 2 :=
      mul_nonneg (by linarith [kSqN_nonneg p]) (sq_nonneg _)
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    nlinarith
  exact ne_sum_le_of_le (fun p => mul_nonneg (ne_totWeight_nonneg s p) (sq_nonneg _)) hle hΨ

omit [NeZero N] in
/-- Weighted norms of `δ ∈ H¹`: `‖⟨𝒫⟩^s √g δ‖²₂ ≤ N ‖δ‖²_{H¹}` when `⟨P⟩^{2s} g ≤ N (1 + |p⃗|²)`. -/
theorem ne_normB {δ : Wf N D} (hδ : MemHsN 1 δ) {s : ℝ} {g : (Fin N → Mom D) → ℝ}
    (hg0 : ∀ p, 0 ≤ g p) (hg : ∀ p, totWeight s p * g p ≤ N * (1 + kSqN p)) :
    Summable (fun p => totWeight s p * (√(g p) * ‖δ p‖) ^ 2) ∧
      totNormSq s (fun p => √(g p) * ‖δ p‖) ≤ N * normHsSqN 1 δ := by
  have hle : ∀ p, totWeight s p * (√(g p) * ‖δ p‖) ^ 2 ≤ N * ((1 + kSqN p ^ 1) * ‖δ p‖ ^ 2) :=
    fun p => by
      rw [mul_pow, Real.sq_sqrt (hg0 p), pow_one]
      have := mul_le_mul_of_nonneg_right (hg p) (sq_nonneg ‖δ p‖)
      linarith
  exact ne_sum_le_of_le (fun p => mul_nonneg (ne_totWeight_nonneg s p) (sq_nonneg _)) hle hδ

/-- **The term `A₁` of (3.19)**, after the cancellation: for `u ∈ L²`, `δ ∈ H¹`, `Ψ ∈ H¹₂`,
`|⟨∑ⱼ u(x_j) δ, -ΔΨ⟩| ≤ K ‖u‖₂ ‖Ψ‖_{H¹₂} ‖δ‖_{H¹}` (`D ≤ 3`). -/
theorem ne_kin_rem_bound (hD : D ≤ 3) :
    ∃ K ≥ 0, ∀ (u : Fn D) (δ Ψ : Wf N D), MemL2 u → MemHsN 1 δ → MemH12 Ψ →
      ‖innerN (potAct u δ) (kinAct Ψ)‖
        ≤ K * √(normL2Sq u) * √(normH12Sq Ψ) * √(normHsSqN 1 δ) := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨C20, hC20, h20⟩ := ne_rhoJ_bound (N := N) (D := D) (s₁ := 2) (s₂ := 0) (by norm_num)
    le_rfl (by linarith)
  obtain ⟨C11, hC11, h11⟩ := ne_rhoJ_bound (N := N) (D := D) (s₁ := 1) (s₂ := 1) zero_le_one
    zero_le_one (by linarith)
  refine ⟨N * (√(C20 * 2 * N) + √(C11 * 2 * N) + √(C20 * 2 * N)), by positivity,
    fun u δ Ψ hu hδ hΨ => ?_⟩
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  set e := normHsSqN 1 δ
  set B := normH12Sq Ψ
  set U := normL2Sq u
  have he : 0 ≤ e := ne_normHsSqN_nonneg 1 δ
  have hB : 0 ≤ B := normH12Sq_nonneg' hΨ
  have hU : 0 ≤ U := tsum_nonneg fun _ => sq_nonneg _
  have hu' : Summable fun q => ‖u q‖ ^ 2 := hu
  have tw2 : ∀ p : Fin N → Mom D, totWeight 2 p = (1 + kSq (totalMom p)) ^ 2 := fun p => by
    rw [totWeight, Real.rpow_two]
  have tw1 : ∀ p : Fin N → Mom D, totWeight 1 p = 1 + kSq (totalMom p) := fun p => by
    rw [totWeight, Real.rpow_one]
  have tw0 : ∀ p : Fin N → Mom D, totWeight 0 p = 1 := ne_totWeight_zero
  have kP : ∀ p : Fin N → Mom D, kSq (totalMom p) ≤ N * (1 + kSqN p) := fun p => by
    have := kSq_totalMom_le p; nlinarith [kSqN_nonneg p]
  -- the norms
  obtain ⟨sA1, nA1⟩ := ne_normA hΨ (s := 2) (g := kSqN) kSqN_nonneg (fun p =>
    mul_le_mul_of_nonneg_left (by linarith) (ne_totWeight_nonneg 2 p))
  obtain ⟨sB1, nB1⟩ := ne_normB hδ (s := 0) (g := kSqN) kSqN_nonneg (fun p => by
    rw [tw0, one_mul]; nlinarith [kSqN_nonneg p])
  obtain ⟨sB2, nB2⟩ := ne_totNormSq_one_le hδ
  obtain ⟨sB3, nB3⟩ := ne_normB hδ (s := 0) (g := fun p => kSq (totalMom p))
    (fun p => kSq_nonneg _) (fun p => by rw [tw0, one_mul]; exact kP p)
  have hj : ∀ j : Fin N, (∀ p, Summable fun q => ‖u q‖ * ‖δ (Function.update p j (p j - q))‖) ∧
      Summable (fun p => ‖kinAct Ψ p‖ * neMulJ j (fun q => ‖u q‖) (fun r => ‖δ r‖) p) ∧
      ∑' p, ‖kinAct Ψ p‖ * neMulJ j (fun q => ‖u q‖) (fun r => ‖δ r‖) p
        ≤ (√(C20 * 2 * N) + √(C11 * 2 * N) + √(C20 * 2 * N)) * √U * √B * √e := by
    intro j
    obtain ⟨sA2, nA2⟩ := ne_normA hΨ (s := 1) (g := fun p => kSq (p j) * kSq (totalMom p))
      (fun p => mul_nonneg (kSq_nonneg _) (kSq_nonneg _)) (fun p => by
        rw [tw1, tw2]
        have h1 := kSq_le_kSqN p j
        have h2 := kSq_nonneg (totalMom p)
        have h3 := kSq_nonneg (p j)
        have h4 : kSq (p j) * kSq (totalMom p) ≤ (1 + kSqN p) * (1 + kSq (totalMom p)) :=
          mul_le_mul (by linarith) (by linarith) h2 (by linarith [kSqN_nonneg p])
        nlinarith)
    obtain ⟨sA3, nA3⟩ := ne_normA hΨ (s := 2) (g := fun p => kSq (p j)) (fun p => kSq_nonneg _)
      (fun p => mul_le_mul_of_nonneg_left (by linarith [kSq_le_kSqN p j])
        (ne_totWeight_nonneg 2 p))
    obtain ⟨p1, s1, b1⟩ := h20 j (fun p => √(kSqN p) * ‖Ψ p‖) (fun q => ‖u q‖)
      (fun r => √(kSqN r) * ‖δ r‖) (fun _ => by positivity) (fun _ => norm_nonneg _)
      (fun _ => by positivity) sA1 hu' sB1
    obtain ⟨p2, s2, b2⟩ := h11 j (fun p => √(kSq (p j) * kSq (totalMom p)) * ‖Ψ p‖)
      (fun q => ‖u q‖) (fun r => ‖δ r‖) (fun _ => by positivity) (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _) sA2 hu' sB2
    obtain ⟨p3, s3, b3⟩ := h20 j (fun p => √(kSq (p j)) * ‖Ψ p‖) (fun q => ‖u q‖)
      (fun r => √(kSq (totalMom r)) * ‖δ r‖) (fun _ => by positivity) (fun _ => norm_nonneg _)
      (fun _ => by positivity) sA3 hu' sB3
    -- the pointwise splitting
    have hnk : ∀ p, ‖kinAct Ψ p‖ = kSqN p * ‖Ψ p‖ := fun p => by
      rw [kinAct, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kSqN_nonneg p)]
    have hpq : ∀ p q, ‖kinAct Ψ p‖ * (‖u q‖ * ‖δ (Function.update p j (p j - q))‖)
        ≤ √(kSqN p) * ‖Ψ p‖ * (‖u q‖ * (√(kSqN (Function.update p j (p j - q)))
            * ‖δ (Function.update p j (p j - q))‖))
          + √(kSq (p j) * kSq (totalMom p)) * ‖Ψ p‖
            * (‖u q‖ * ‖δ (Function.update p j (p j - q))‖)
          + √(kSq (p j)) * ‖Ψ p‖ * (‖u q‖ * (√(kSq (totalMom (Function.update p j (p j - q))))
            * ‖δ (Function.update p j (p j - q))‖)) := fun p q => by
      rw [hnk, Real.sqrt_mul (kSq_nonneg _)]
      have hs := ne_kSqN_le_split p j q
      have h0 : 0 ≤ ‖Ψ p‖ * (‖u q‖ * ‖δ (Function.update p j (p j - q))‖) := by positivity
      have := mul_le_mul_of_nonneg_right hs h0
      nlinarith
    have hrow : ∀ p, ‖kinAct Ψ p‖ * neMulJ j (fun q => ‖u q‖) (fun r => ‖δ r‖) p
        ≤ √(kSqN p) * ‖Ψ p‖ * neMulJ j (fun q => ‖u q‖) (fun r => √(kSqN r) * ‖δ r‖) p
          + √(kSq (p j) * kSq (totalMom p)) * ‖Ψ p‖
            * neMulJ j (fun q => ‖u q‖) (fun r => ‖δ r‖) p
          + √(kSq (p j)) * ‖Ψ p‖
            * neMulJ j (fun q => ‖u q‖) (fun r => √(kSq (totalMom r)) * ‖δ r‖) p := fun p => by
      simp only [neMulJ]
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← ((p1 p).mul_left _).tsum_add ((p2 p).mul_left _),
        ← (((p1 p).mul_left _).add ((p2 p).mul_left _)).tsum_add ((p3 p).mul_left _)]
      exact Summable.tsum_le_tsum (hpq p) ((p2 p).mul_left _)
        ((((p1 p).mul_left _).add ((p2 p).mul_left _)).add ((p3 p).mul_left _))
    have hR := (s1.add s2).add s3
    have h0 : ∀ p, 0 ≤ ‖kinAct Ψ p‖ * neMulJ j (fun q => ‖u q‖) (fun r => ‖δ r‖) p :=
      fun p => mul_nonneg (norm_nonneg _) (ne_neMulJ_nonneg j (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _) p)
    have hS := Summable.of_nonneg_of_le h0 hrow hR
    refine ⟨p2, hS, (Summable.tsum_le_tsum hrow hS hR).trans ?_⟩
    rw [(s1.add s2).tsum_add s3, s1.tsum_add s2]
    have hT1 := ne_le_sqrt4 (T := ∑' p, √(kSqN p) * ‖Ψ p‖
        * neMulJ j (fun q => ‖u q‖) (fun r => √(kSqN r) * ‖δ r‖) p)
      (κ := C20 * 2 * N) (by positivity) hU hB he (b1.trans (by
        have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left nA1 hC20) le_rfl
          hU (by positivity)) nB1 (tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 0 p)
          (sq_nonneg _)) (by positivity)
        exact this.trans (le_of_eq (by ring))))
    have hT2 := ne_le_sqrt4 (T := ∑' p, √(kSq (p j) * kSq (totalMom p)) * ‖Ψ p‖
        * neMulJ j (fun q => ‖u q‖) (fun r => ‖δ r‖) p)
      (κ := C11 * 2 * N) (by positivity) hU hB he (b2.trans (by
        have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left nA2 hC11) le_rfl
          hU (by positivity)) nB2 (tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 1 p)
          (sq_nonneg _)) (by positivity)
        exact this.trans (le_of_eq (by ring))))
    have hT3 := ne_le_sqrt4 (T := ∑' p, √(kSq (p j)) * ‖Ψ p‖
        * neMulJ j (fun q => ‖u q‖) (fun r => √(kSq (totalMom r)) * ‖δ r‖) p)
      (κ := C20 * 2 * N) (by positivity) hU hB he (b3.trans (by
        have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left nA3 hC20) le_rfl
          hU (by positivity)) nB3 (tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 0 p)
          (sq_nonneg _)) (by positivity)
        exact this.trans (le_of_eq (by ring))))
    have ex : (√(C20 * 2 * N) + √(C11 * 2 * N) + √(C20 * 2 * N)) * √U * √B * √e
        = √(C20 * 2 * N) * √U * √B * √e + √(C11 * 2 * N) * √U * √B * √e
          + √(C20 * 2 * N) * √U * √B * √e := by ring
    rw [ex]
    linarith
  obtain ⟨-, hle⟩ := ne_norm_inner_potAct_le (fun j => (hj j).1) (fun j => (hj j).2.1)
  refine hle.trans ((Finset.sum_le_sum fun j _ => (hj j).2.2).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Rem

end DFT.Continuum.Torus.TimeDependent.Density
