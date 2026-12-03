/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Literal.Section3

/-!
# Section 3 of arXiv:2611.22942 in the paper's literal form, part 2

The items of Sec. 3 that `Section3.lean` leaves unstated and that D33 approved as cheap
(`tddft_vrep/DECISIONS.md`, items (i)–(v)): Lemma 3.6 for the momentum-cutoff equation
(regularizer `P_S` in place of `Π_L`, D34), Lemma 3.5 (3.3), Lemma 3.8 with the paper's error
term, and the difference bounds of Lemma 3.2 for `s = 2` and `s = 0`. Conventions as in
`Section3.lean` (momentum space, `√` of squared coefficient norms, `‖f‖²_{H^s} = ∑ (1 + |k|^{2s})
|f̂(k)|²`, constants chosen after the data and allowed to depend on `ρ` through `‖ρ‖_𝒟` and `c`,
D33(c)).

All five theorems are proved (step 21d, standard axioms only), after an independent statement
review (`tddft_vrep/reviews/21d_statements/`). All
statements here are *pending approval* (repository rule `docs/AGENTS.md` §4).

The `paper_aux_*` lemmas are proof-internal helpers. Four of them restate existing proofs with a
sharper hypothesis or error term, or pair-shaped arguments: `paper_aux_comm_bound` (from
`rg_comm_bound`), `paper_aux_rgD_split` (from `nx_rgD_split`), `paper_aux_qKin_dual_pair` (from
`ne_qKin_dual`) and `paper_aux_qVee_dual_pair` (from `ne_qVee_dual`); the originals are unchanged.

## Main statements

* `paper_lemma_3_2_c`: `‖(K_{ρ(t)}^{-1} - K_{ρ(t')}^{-1})(1-Δ)‖_{op,2} ≤ C ‖ρ(t) - ρ(t')‖_{H³}`.
* `paper_lemma_3_2_c_zero`: the same for `s = 0`, tested on the dense subspace `H^{2,⊥}`.
* `paper_lemma_3_5_eq_3_3`: `‖V_{Ψ₁} - V_{Ψ₂}‖_{H^s} ≤ C ‖Ψ₁ - Ψ₂‖_{H¹_s} ‖Ψ₁ + Ψ₂‖_{H¹₂}`,
  `s ∈ {0,2}`.
* `paper_lemma_3_6`: existence and uniqueness of the regularized solution, with `P_S` for `Π_L`.
* `paper_lemma_3_8`: regularized energy propagation with the paper's error term (for `Ψ ∈ H²`).
-/

namespace DFT.Continuum.Torus.TimeDependent.Density

open DFT.Continuum.Torus.TDDFT

open Set Filter Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## Auxiliary facts for the proofs

The `paper_aux_*` lemmas are proof-internal helpers, not statements of the paper. -/

/-- `x ≤ y²` with `0 ≤ y` gives `√x ≤ y`. -/
theorem paper_aux_sqrt_le_iff {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y :=
  Real.sqrt_le_iff.mpr ⟨hy, h⟩

/-- Squaring `√x ≤ C √y`. -/
theorem paper_aux_sq_le_of_sqrt_le {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : √x ≤ C * √y) : x ≤ C ^ 2 * y := by
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg x) h 2
  rwa [Real.sq_sqrt hx, mul_pow, Real.sq_sqrt hy] at h2

/-- `‖-f‖² = ‖f‖²` in `L²`. -/
theorem paper_aux_normL2Sq_neg (f : Fn D) : normL2Sq (-f) = normL2Sq f := by
  unfold normL2Sq
  exact tsum_congr fun m => by rw [Pi.neg_apply, norm_neg]

/-- `|k_n · k_q| ≤ (1 + |k_{n-q}|)(1 + |k_q|²)`. -/
theorem paper_aux_abs_kDot_le (n q : Mom D) :
    |kDot n q| ≤ (1 + √(kSq (n - q))) * (1 + kSq q) := by
  have h1 := abs_kDot_le n q
  have h2 : √(kSq n) ≤ √(kSq (n - q)) + √(kSq q) := by
    have := sqrt_kSq_add_le (n - q) q
    rwa [sub_add_cancel] at this
  have hb := Real.sqrt_nonneg (kSq q)
  have ha := Real.sqrt_nonneg (kSq (n - q))
  have hbb : √(kSq q) ^ 2 = kSq q := Real.sq_sqrt (kSq_nonneg q)
  have hb1 : √(kSq q) ≤ 1 + kSq q := by nlinarith [sq_nonneg (√(kSq q) - 1)]
  calc |kDot n q| ≤ √(kSq n) * √(kSq q) := h1
    _ ≤ (√(kSq (n - q)) + √(kSq q)) * √(kSq q) := mul_le_mul_of_nonneg_right h2 hb
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hb1 ha]

/-- `‖K_σ V‖²₂ ≤ 2 (∑ (1 + |k|) |σ̂|)² ‖V‖²_{H²}`: one derivative on `σ` suffices. -/
theorem paper_aux_kAct_bound3 {σ V : Fn D} (hσ : Summable fun m => (1 + √(kSq m)) * ‖σ m‖)
    (hV : MemHs 2 V) :
    MemL2 (kAct σ V) ∧
      normL2Sq (kAct σ V) ≤ 2 * (∑' m, (1 + √(kSq m)) * ‖σ m‖) ^ 2 * normHsSq 2 V := by
  set a : Mom D → ℝ := fun m => (1 + √(kSq m)) * ‖σ m‖ with hadef
  set b : Mom D → ℝ := fun m => (1 + kSq m) * ‖V m‖ with hbdef
  have ha0 : ∀ m, 0 ≤ a m := fun m => mul_nonneg (by positivity) (norm_nonneg _)
  have hb0 : ∀ m, 0 ≤ b m := fun m => mul_nonneg (bracket_pos m).le (norm_nonneg _)
  set f : Fn D := fun m => (a m : ℂ) with hfdef
  set g : Fn D := fun m => (b m : ℂ) with hgdef
  have hf : Summable f := Complex.summable_ofReal.mpr hσ
  have hgle : ∀ m, ‖g m‖ ^ 2 ≤ 2 * ((1 + kSq m ^ 2) * ‖V m‖ ^ 2) := fun m => by
    have hk := kSq_nonneg m
    simp only [hgdef, hbdef, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (kSq m - 1)] :
      (1 + kSq m) ^ 2 ≤ 2 * (1 + kSq m ^ 2)) (sq_nonneg ‖V m‖)]
  have hgL : MemL2 g := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hgle (hV.mul_left 2)
  have hgb : normL2Sq g ≤ 2 * normHsSq 2 V := by
    unfold normL2Sq normHsSq
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hgle hgL (hV.mul_left 2)
  have hfn : ∑' q, ‖f q‖ = ∑' m, a m :=
    tsum_congr fun q => by
      simp only [hfdef, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha0 q)]
  obtain ⟨hyL, hyb⟩ := ke_young hf hgL
  have hpt : ∀ n, ‖kAct σ V n‖ ^ 2 ≤ ‖keConv f g n‖ ^ 2 := by
    intro n
    have hs : Summable fun q => f q * g (n - q) := summable_mul_sub hf hgL n
    have hsr : Summable fun q => a q * b (n - q) := by
      refine Complex.summable_ofReal.mp (hs.congr fun q => ?_)
      simp only [hfdef, hgdef]; push_cast; rfl
    have hsr' : Summable fun q => a (n - q) * b q := by
      have := (Equiv.subLeft n).summable_iff.mpr hsr
      simpa only [Function.comp_def, Equiv.subLeft_apply, sub_sub_cancel] using this
    have hle : ∀ q, ‖(kDot n q : ℂ) * σ (n - q) * V q‖ ≤ a (n - q) * b q := by
      intro q
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |kDot n q| * ‖σ (n - q)‖ * ‖V q‖
          ≤ ((1 + √(kSq (n - q))) * (1 + kSq q)) * ‖σ (n - q)‖ * ‖V q‖ := by
            gcongr; exact paper_aux_abs_kDot_le n q
        _ = a (n - q) * b q := by simp only [hadef, hbdef]; ring
    have hsn : Summable fun q => ‖(kDot n q : ℂ) * σ (n - q) * V q‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsr'
    have h1 : ‖kAct σ V n‖ ≤ ∑' q, a (n - q) * b q :=
      (norm_tsum_le_tsum_norm hsn).trans (Summable.tsum_le_tsum hle hsn hsr')
    have h2 : ∑' q, a (n - q) * b q = ∑' q, a q * b (n - q) := by
      rw [← (Equiv.subLeft n).tsum_eq]
      simp only [Equiv.subLeft_apply, sub_sub_cancel]
    have h3 : keConv f g n = ((∑' q, a q * b (n - q) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      simp only [keConv, hfdef, hgdef]
      push_cast
      rfl
    have h4 : ‖keConv f g n‖ = ∑' q, a q * b (n - q) := by
      rw [h3, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (tsum_nonneg fun q => mul_nonneg (ha0 _) (hb0 _))]
    have h5 : ‖kAct σ V n‖ ≤ ‖keConv f g n‖ := by rw [h4, ← h2]; exact h1
    exact pow_le_pow_left₀ (norm_nonneg _) h5 2
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt hyL
  refine ⟨hs, (Summable.tsum_le_tsum hpt hs hyL).trans (hyb.trans ?_)⟩
  rw [hfn]
  calc (∑' m, a m) ^ 2 * normL2Sq g ≤ (∑' m, a m) ^ 2 * (2 * normHsSq 2 V) :=
        mul_le_mul_of_nonneg_left hgb (sq_nonneg _)
    _ = _ := by ring

/-- `∑_k (1 + |k|)² / (1 + |k|⁶) < ∞` for `D ≤ 3`. -/
theorem paper_aux_summable_weight3 (hD : D ≤ 3) :
    Summable fun m : Mom D => ((1 + √(kSq m)) / √(1 + kSq m ^ 3)) ^ 2 := by
  have hDr : (D : ℝ) < 2 * 2 := by
    have : (D : ℝ) ≤ 3 := by exact_mod_cast hD
    linarith
  have hs := (summable_bracket_rpow_neg (D := D) hDr).mul_left 8
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => ?_) hs
  have hk := kSq_nonneg m
  have h1 : 0 < 1 + kSq m := bracket_pos m
  have h3 : 0 < 1 + kSq m ^ 3 := by positivity
  set r := √(kSq m) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = kSq m := Real.sq_sqrt hk
  rw [div_pow, Real.sq_sqrt h3.le, Real.rpow_neg h1.le, Real.rpow_two, div_le_iff₀ h3]
  have hA : (1 + r) ^ 2 ≤ 2 * (1 + kSq m) := by nlinarith [sq_nonneg (r - 1)]
  have hB : (1 + kSq m) ^ 3 ≤ 4 * (1 + kSq m ^ 3) := by
    nlinarith [sq_nonneg (kSq m - 1), mul_nonneg hk (sq_nonneg (kSq m - 1))]
  have hC : (1 + r) ^ 2 * (1 + kSq m) ^ 2 ≤ 8 * (1 + kSq m ^ 3) := by
    nlinarith [mul_le_mul_of_nonneg_right hA (sq_nonneg (1 + kSq m))]
  have hpos : 0 < (1 + kSq m) ^ 2 := by positivity
  have hinv : 8 * ((1 + kSq m) ^ 2)⁻¹ * (1 + kSq m ^ 3) * (1 + kSq m) ^ 2
      = 8 * (1 + kSq m ^ 3) := by field_simp
  nlinarith

/-- For `D ≤ 3`: `(∑_k (1 + |k|) |σ̂(k)|)² ≤ C ‖σ‖²_{H³}`. -/
theorem paper_aux_l1_le_H3 (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ σ : Fn D, MemHs 3 σ →
      Summable (fun m => (1 + √(kSq m)) * ‖σ m‖) ∧
        (∑' m, (1 + √(kSq m)) * ‖σ m‖) ^ 2 ≤ C * normHsSq 3 σ := by
  refine ⟨∑' m : Mom D, ((1 + √(kSq m)) / √(1 + kSq m ^ 3)) ^ 2,
    tsum_nonneg fun _ => sq_nonneg _, fun σ hσ => ?_⟩
  have hb : Summable fun m => (√(1 + kSq m ^ 3) * ‖σ m‖) ^ 2 := by
    refine hσ.congr fun m => ?_
    rw [mul_pow, Real.sq_sqrt (by have := kSq_nonneg m; positivity)]
  have hcs := ForMathlib.summable_mul_and_tsum_mul_sq_le
    (f := fun m => (1 + √(kSq m)) / √(1 + kSq m ^ 3))
    (g := fun m => √(1 + kSq m ^ 3) * ‖σ m‖) (fun m => by positivity)
    (fun m => by positivity) (paper_aux_summable_weight3 hD) hb
  have e : ∀ m, (1 + √(kSq m)) / √(1 + kSq m ^ 3) * (√(1 + kSq m ^ 3) * ‖σ m‖)
      = (1 + √(kSq m)) * ‖σ m‖ := fun m => by
    have : 0 < √(1 + kSq m ^ 3) :=
      Real.sqrt_pos.mpr (by have := kSq_nonneg m; positivity)
    field_simp
  simp only [e] at hcs
  refine ⟨hcs.1, hcs.2.trans_eq ?_⟩
  congr 1
  refine tsum_congr fun m => ?_
  rw [mul_pow, Real.sq_sqrt (by have := kSq_nonneg m; positivity)]

/-! ## Lemma 3.2: the difference bounds -/

/-- **Lemma 3.2 (c) (paper l.606–611, case `s = 2`; label ours), literal form.** Let `ρ ∈ 𝒟` with
`ρ ≥ c > 0`. Then, uniformly in `t, t' ∈ [0,T]`,
`‖(K_{ρ(t)}^{-1} - K_{ρ(t')}^{-1})(1-Δ)‖_{op,2} ≤ C ‖ρ(t) - ρ(t')‖_{H³}`.

Encoding (style of `paper_lemma_3_2_a`, reading B of D33(a)): for `F ∈ H^{2,⊥}`,
`K_{ρ(t)}^{-1}(1-Δ)F` is the mean-zero `V ∈ H²` with `K_{ρ(t)} V = (1-Δ)F`, and likewise `V'` at
`t'`; both exist and are unique by `paper_lemma_3_2_a`, so quantifying over all such `V, V'` is the
operator. The operator norm on `H^{2,⊥}` is the bound `‖V - V'‖_{H²} ≤ C ‖ρ(t) - ρ(t')‖_{H³}
‖F‖_{H²}` for all `F ∈ H^{2,⊥}`. `ρ(t) - ρ(t') ∈ H⁴ ⊂ H³` under `InD`, so the `H³` norm is not a
junk value. Hypotheses: those of `paper_lemma_3_2_a` (the paper's; the reality of `ρ` is part of
`ρ ≥ c` and is not used). The paper's source for the `H³` bound is the companion's
difference bound `eq:K_resolvent_continuous` (arXiv:2609.08984v2, Lemma 6.7, TeX l.1917–1925
there, proved l.2017–2037). (statement pending approval) -/
theorem paper_lemma_3_2_c (hD : D ≤ 3) {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}
    (hρ : InD ρ ρ' ρ'' T) (hreal : ∀ t ∈ Icc 0 T, IsReal (ρ t)) (hc : 0 < c)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x, c ≤ (pointValue (ρ t) x).re) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ F V V' : Fn D, MemHs 2 F → F 0 = 0 →
      MemHs 2 V → V 0 = 0 → MemHs 2 V' → V' 0 = 0 →
      kAct (ρ t) V = (fun m => ((1 + kSq m : ℝ) : ℂ) * F m) →
      kAct (ρ t') V' = (fun m => ((1 + kSq m : ℝ) : ℂ) * F m) →
      √(normHsSq 2 (V - V')) ≤ C * √(normHsSq 3 (ρ t - ρ t')) * √(normHsSq 2 F) := by
  obtain ⟨A, hA⟩ := paper_aux_uniform_l1 hD hρ
  obtain ⟨C₀, hC₀, hest⟩ := kAct_H2_estimate (D := D) hc A
  obtain ⟨C₃, hC₃, hl1⟩ := paper_aux_l1_le_H3 hD
  obtain ⟨-, -, C₂, hC₂, h32⟩ := paper_lemma_3_2_a hD hρ hreal hc hpos
  refine ⟨√(C₀ * 2 * C₃) * C₂, mul_nonneg (Real.sqrt_nonneg _) hC₂,
    fun t ht t' ht' F V V' hF hF0 hV hV0 hV' hV'0 hK hK' => ?_⟩
  have h4 : ∀ s ∈ Icc 0 T, MemHs 4 (ρ s) := hρ.1.1
  have hρ1 : ∀ s ∈ Icc 0 T, MemHs 1 (ρ s) := fun s hs => memHs_mono (by norm_num) (h4 s hs)
  have hδ : MemHs 3 (ρ t - ρ t') := memHs_mono (by norm_num) ((h4 t ht).sub (h4 t' ht'))
  have hW0 : (V - V') 0 = 0 := by simp [hV0, hV'0]
  have hKle := (hest (ρ t) (hA t ht).1 (hA t ht).2 (hpos t ht) _ (hV.sub hV') hW0).2
  have hKe : kAct (ρ t) (V - V') = -kAct (ρ t - ρ t') V' := by
    rw [ne_kAct_sub_right (hρ1 t ht) (memHs_mono (by norm_num) hV)
      (memHs_mono (by norm_num) hV'), hK, ← hK',
      ← kAct_sub_left (hρ1 t ht) (hρ1 t' ht') (memHs_mono (by norm_num) hV')]
    abel
  rw [hKe, paper_aux_normL2Sq_neg] at hKle
  obtain ⟨hl, hlb⟩ := hl1 _ hδ
  have hKδ := (paper_aux_kAct_bound3 hl hV').2
  have hV'b := paper_aux_sq_le_of_sqrt_le (nx_normHsSq_nonneg _ _) (nx_normHsSq_nonneg _ _)
    (h32 t' ht' F V' hF hF0 hV' hV'0 hK')
  set n3 := normHsSq 3 (ρ t - ρ t')
  set nF := normHsSq 2 F
  have hn3 : 0 ≤ n3 := nx_normHsSq_nonneg _ _
  have hnF : 0 ≤ nF := nx_normHsSq_nonneg _ _
  have hfin : normHsSq 2 (V - V') ≤ (C₀ * 2 * C₃) * C₂ ^ 2 * n3 * nF := by
    calc normHsSq 2 (V - V') ≤ C₀ * (2 * (C₃ * n3) * (C₂ ^ 2 * nF)) := by
          refine hKle.trans (mul_le_mul_of_nonneg_left (hKδ.trans ?_) hC₀)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hlb zero_le_two) hV'b
            (nx_normHsSq_nonneg _ _) (by positivity)
      _ = _ := by ring
  refine paper_aux_sqrt_le_iff (by positivity) (hfin.trans_eq ?_)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn3,
    Real.sq_sqrt hnF]

/-- **Lemma 3.2 (c) (paper l.606–611, case `s = 0`, with "the same argument applies for the
difference", l.625; label ours), on the dense subspace.** Let `ρ ∈ 𝒟` be real-valued with
`ρ ≥ c > 0`. Then, uniformly in `t, t' ∈ [0,T]`,
`‖(K_{ρ(t)}^{-1} - K_{ρ(t')}^{-1})(1-Δ)F‖₂ ≤ C ‖ρ(t) - ρ(t')‖_{H³} ‖F‖₂` for every `F ∈ H^{2,⊥}`.

As in `paper_lemma_3_2_b`, the paper's operator norm on `L^{2,⊥}` is tested on the dense subspace
`H^{2,⊥}` (where `V, V'` are the unique solutions of `paper_lemma_3_2_a`); the extension to all of
`L^{2,⊥}` is not stated (no `H⁻²` space yet). The reality of `ρ` is used (duality needs `K_ρ`
symmetric). The paper's `‖·‖_{H⁰}` is `√2 ‖·‖₂` in its convention (l.322–327); the factor
cancels (both sides of the operator bound carry it). (statement pending approval) -/
theorem paper_lemma_3_2_c_zero (hD : D ≤ 3) {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}
    (hρ : InD ρ ρ' ρ'' T) (hreal : ∀ t ∈ Icc 0 T, IsReal (ρ t)) (hc : 0 < c)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x, c ≤ (pointValue (ρ t) x).re) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ F V V' : Fn D, MemHs 2 F → F 0 = 0 →
      MemHs 2 V → V 0 = 0 → MemHs 2 V' → V' 0 = 0 →
      kAct (ρ t) V = (fun m => ((1 + kSq m : ℝ) : ℂ) * F m) →
      kAct (ρ t') V' = (fun m => ((1 + kSq m : ℝ) : ℂ) * F m) →
      √(normL2Sq (V - V')) ≤ C * √(normHsSq 3 (ρ t - ρ t')) * √(normL2Sq F) := by
  obtain ⟨A, hA⟩ := paper_aux_uniform_l1 hD hρ
  obtain ⟨Cx, hCx, hex⟩ := kAct_exists (D := D) hc A
  obtain ⟨C₃, hC₃, hl1⟩ := paper_aux_l1_le_H3 hD
  obtain ⟨C₄, -, hl4⟩ := ke_l1_le_H4 (D := D) hD
  refine ⟨√(4 * Cx ^ 2 * C₃), Real.sqrt_nonneg _,
    fun t ht t' ht' F V V' hF hF0 hV hV0 hV' hV'0 hK hK' => ?_⟩
  have h4 : ∀ s ∈ Icc 0 T, MemHs 4 (ρ s) := hρ.1.1
  have hρ1 : ∀ s ∈ Icc 0 T, MemHs 1 (ρ s) := fun s hs => memHs_mono (by norm_num) (h4 s hs)
  have hδ4 : MemHs 4 (ρ t - ρ t') := (h4 t ht).sub (h4 t' ht')
  have hδ : MemHs 3 (ρ t - ρ t') := memHs_mono (by norm_num) hδ4
  have hrδ : IsReal (ρ t - ρ t') := (hreal t ht).sub (hreal t' ht')
  set u := V - V' with hudef
  have hu : MemHs 2 u := hV.sub hV'
  have hu0 : u 0 = 0 := by simp [hudef, hV0, hV'0]
  have hKe : kAct (ρ t) u = -kAct (ρ t - ρ t') V' := by
    rw [hudef, ne_kAct_sub_right (hρ1 t ht) (memHs_mono (by norm_num) hV)
      (memHs_mono (by norm_num) hV'), hK, ← hK',
      ← kAct_sub_left (hρ1 t ht) (hρ1 t' ht') (memHs_mono (by norm_num) hV')]
    abel
  obtain ⟨w, hw2, hw0, hKw, hwb⟩ := hex (ρ t) (hA t ht).1 (hA t ht).2 (hpos t ht) u hu.memL2 hu0
  obtain ⟨hl, hlb⟩ := hl1 _ hδ
  obtain ⟨hKδL, hKδb⟩ := paper_aux_kAct_bound3 hl hw2
  obtain ⟨z, hz2, -, hKz, hzb⟩ := hex (ρ t') (hA t' ht').1 (hA t' ht').2 (hpos t' ht')
    (kAct (ρ t - ρ t') w) hKδL (paper_aux_kAct_zero _ _)
  -- the duality chain `‖u‖² = -⟨z, (1-Δ)F⟩`
  have s1 := ne_kAct_sym (hA t ht).1 (hreal t ht) (memHs_mono (by norm_num) hw2)
    (memHs_mono (by norm_num) hu)
  rw [hKw, hKe] at s1
  have s2 := ne_kAct_sym (hl4 _ hδ4).1 hrδ (memHs_mono (by norm_num) hw2)
    (memHs_mono (by norm_num) hV')
  rw [← hKz] at s2
  have s3 := ne_kAct_sym (hA t' ht').1 (hreal t' ht') (memHs_mono (by norm_num) hz2)
    (memHs_mono (by norm_num) hV')
  rw [hK'] at s3
  have hchain : ∑' m, conj (u m) * u m
      = -∑' m, conj (((1 + kSq m : ℝ) : ℂ) * z m) * F m := by
    rw [← s1]
    simp only [Pi.neg_apply, mul_neg, tsum_neg]
    rw [s2, ← s3]
    congr 1
    refine tsum_congr fun m => ?_
    rw [map_mul, Complex.conj_ofReal]
    ring
  have hnorm : ‖∑' m, conj (u m) * u m‖ = normL2Sq u := by
    have : ∑' m, conj (u m) * u m = ((normL2Sq u : ℝ) : ℂ) := by
      simp only [normL2Sq, Complex.ofReal_tsum]
      refine tsum_congr fun m => ?_
      rw [Complex.conj_mul']
      push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)]
  obtain ⟨hzL, hzle⟩ := paper_aux_oneSubLap hz2
  obtain ⟨-, hcs⟩ := vo_cs (w := fun _ : Mom D => (1 : ℝ)) (fun _ => one_pos)
    (u := fun m => ((1 + kSq m : ℝ) : ℂ) * z m) (v := F)
    (hzL.congr fun _ => (one_mul _).symm) (hF.memL2.congr fun _ => by simp)
  simp only [one_mul, inv_one] at hcs
  have hN : ‖∑' m, conj (((1 + kSq m : ℝ) : ℂ) * z m) * F m‖ = normL2Sq u := by
    rw [← norm_neg, ← hchain, hnorm]
  rw [hN] at hcs
  set nu := normL2Sq u
  set n3 := normHsSq 3 (ρ t - ρ t')
  set nF := normL2Sq F
  have hnu : 0 ≤ nu := nx_normL2Sq_nonneg _
  have hn3 : 0 ≤ n3 := nx_normHsSq_nonneg _ _
  have hnF : 0 ≤ nF := nx_normL2Sq_nonneg _
  have hzz : normHsSq 2 z ≤ Cx * (2 * (C₃ * n3) * (Cx * nu)) := by
    refine hzb.trans (mul_le_mul_of_nonneg_left (hKδb.trans ?_) hCx)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlb zero_le_two) hwb
      (nx_normHsSq_nonneg _ _) (by positivity)
  have hsq : nu ^ 2 ≤ (4 * Cx ^ 2 * C₃ * n3) * nu * nF := by
    calc nu ^ 2 ≤ normL2Sq (fun m => ((1 + kSq m : ℝ) : ℂ) * z m) * nF := hcs
      _ ≤ (2 * (Cx * (2 * (C₃ * n3) * (Cx * nu)))) * nF :=
          mul_le_mul_of_nonneg_right (hzle.trans (mul_le_mul_of_nonneg_left hzz zero_le_two))
            hnF
      _ = _ := by ring
  have hfin := vo_le_of_sq_le hnu (by positivity) hnF hsq
  refine paper_aux_sqrt_le_iff (by positivity) (hfin.trans_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn3, Real.sq_sqrt hnF]

/-! ## A continuity fact for Lemma 3.6 -/

/-- The truncated generator along a continuous curve is continuous, for `G` as in
`nx_ode_exists`. -/
theorem paper_aux_lin_contOn {Vee : Fn D} (hVee : VeeAssumption Vee) {S : Finset (Fin N → Mom D)}
    {G : ℝ → NxE S → Fn D} (hGm : ∀ t x, MemHs 2 (G t x))
    (hG1 : ∀ R : ℝ, ∃ L ≥ 0, ∀ t x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      normL2Sq (G t x - G t y) ≤ L * ‖x - y‖ ^ 2)
    (hG2 : ∀ R : ℝ, ∃ M ≥ 0, ∀ t x, ‖x‖ ≤ R → normL2Sq (G t x) ≤ M)
    (hG3 : ∀ x t₀, Tendsto (fun t => normL2Sq (G t x - G t₀ x)) (𝓝 t₀) (𝓝 0))
    {T : ℝ} {ψ : ℝ → NxE S} (hc : ContinuousOn ψ (Icc 0 T)) :
    ContinuousOn (fun t => nxLin Vee S (G t (ψ t)) (ψ t)) (Icc 0 T) := by
  intro t₀ ht₀
  have hψ := hc t₀ ht₀
  set R := ‖ψ t₀‖ + 1 with hR
  obtain ⟨L, hL, hLip⟩ := hG1 R
  obtain ⟨M, hM, hMb⟩ := hG2 R
  have hev : ∀ᶠ t in 𝓝[Icc 0 T] t₀, ‖ψ t‖ ≤ R :=
    hψ.norm.eventually (Iic_mem_nhds (by linarith))
  have hd : Tendsto (fun t => ‖ψ t - ψ t₀‖) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
    have := hψ
    rwa [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero] at this
  have hG : Tendsto (fun t => normL2Sq (G t (ψ t₀) - G t₀ (ψ t₀))) (𝓝[Icc 0 T] t₀) (𝓝 0) :=
    (hG3 (ψ t₀) t₀).mono_left nhdsWithin_le_nhds
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (g := fun t =>
    √(S.card) * ((nxKS S + N * √M + N * N * √(normL2Sq Vee)) * ‖ψ t - ψ t₀‖
      + N * √(2 * L * ‖ψ t - ψ t₀‖ ^ 2 + 2 * normL2Sq (G t (ψ t₀) - G t₀ (ψ t₀)))
        * ‖ψ t₀‖)) ?_
  · filter_upwards [hev] with t ht
    refine (nx_lin_sub_le hVee (hGm t (ψ t)).memL2 (hGm t₀ (ψ t₀)).memL2 (ψ t) (ψ t₀)).trans ?_
    have hR0 : ‖ψ t₀‖ ≤ R := by linarith
    have e1 : √(normL2Sq (G t (ψ t))) ≤ √M := Real.sqrt_le_sqrt (hMb t _ ht)
    have e2 : normL2Sq (G t (ψ t) - G t₀ (ψ t₀))
        ≤ 2 * L * ‖ψ t - ψ t₀‖ ^ 2 + 2 * normL2Sq (G t (ψ t₀) - G t₀ (ψ t₀)) := by
      have hsplit : G t (ψ t) - G t₀ (ψ t₀)
          = (G t (ψ t) - G t (ψ t₀)) - (G t₀ (ψ t₀) - G t (ψ t₀)) := by abel
      have hm := fun t x t' x' => ((hGm t x).sub (hGm t' x')).memL2
      rw [hsplit]
      refine (nx_normL2Sq_sub_le2 (hm _ _ _ _) (hm _ _ _ _)).trans ?_
      have hsym : normL2Sq (G t₀ (ψ t₀) - G t (ψ t₀)) = normL2Sq (G t (ψ t₀) - G t₀ (ψ t₀)) := by
        rw [← paper_aux_normL2Sq_neg, neg_sub]
      rw [hsym]
      linarith [hLip t _ _ ht hR0]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    gcongr
  · have hlim : Tendsto (fun t =>
        √(S.card) * ((nxKS S + N * √M + N * N * √(normL2Sq Vee)) * ‖ψ t - ψ t₀‖
          + N * √(2 * L * ‖ψ t - ψ t₀‖ ^ 2 + 2 * normL2Sq (G t (ψ t₀) - G t₀ (ψ t₀)))
            * ‖ψ t₀‖)) (𝓝[Icc 0 T] t₀)
        (𝓝 (√(S.card) * ((nxKS S + N * √M + N * N * √(normL2Sq Vee)) * 0
          + N * √(2 * L * 0 ^ 2 + 2 * 0) * ‖ψ t₀‖))) :=
      ((hd.const_mul _).add ((((((hd.pow 2).const_mul _).add (hG.const_mul 2)).sqrt).const_mul
        _).mul_const _)).const_mul _
    simpa using hlim

section Data

variable [NeZero N] {Vee : Fn D} {fermionic : Bool} {Ψ₀ : Wf N D} {ρ ρ' ρ'' : ℝ → Fn D}
  {T c : ℝ}

/-! ## Lemma 3.5, (3.3) -/

omit [NeZero N] in
/-- `H¹₂` is closed under addition. -/
theorem paper_aux_memH12_add {a b : Wf N D} (ha : MemH12 a) (hb : MemH12 b) : MemH12 (a + b) :=
  summable_weighted_add (w := fun pv => (1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv))
    (fun pv => mul_nonneg (by have := kSq_nonneg (totalMom pv); positivity)
      (by linarith [kSqN_nonneg pv])) ha hb

omit [NeZero N] in
/-- The squared mixed Sobolev norm of a sum is bounded by the two squared norms. -/
theorem normH12_add_le {a b : Wf N D} (ha : MemH12 a) (hb : MemH12 b) :
    normH12Sq (a + b) ≤ 2 * normH12Sq a + 2 * normH12Sq b := by
  have he : a + b - a = b := by abel
  simpa only [he, normH12Sq] using
    (tsum_weighted_le (a := a+b) (b := a) (fun p => by positivity [kSqN_nonneg p])
      (paper_aux_memH12_add ha hb) ha ((paper_aux_memH12_add ha hb).sub ha))

omit [NeZero N] in
/-- `H¹₂` is closed under negation. -/
theorem paper_aux_memH12_neg {a : Wf N D} (ha : MemH12 a) : MemH12 (-a) :=
  ha.congr fun pv => by rw [Pi.neg_apply, norm_neg]

omit [NeZero N] in
/-- `‖-a‖² = ‖a‖²` in `H¹₂`. -/
theorem paper_aux_normH12Sq_neg (a : Wf N D) : normH12Sq (-a) = normH12Sq a :=
  tsum_congr fun pv => by rw [Pi.neg_apply, norm_neg]

/-- `Q_{-Ψ} = Q_Ψ` (`Q` is quadratic). -/
theorem paper_aux_qPsi_neg (Ψ : Wf N D) : qPsi Vee (-Ψ) = qPsi Vee Ψ := by
  funext m
  simp only [qPsi, Pi.neg_apply, map_neg, neg_mul_neg]

omit [NeZero N] in
/-- Consequence of the parallelogram law: `‖a‖² + ‖b‖² ≤ ‖a + b‖² + ‖a - b‖²` in `H¹₂`. -/
theorem paper_aux_normH12Sq_par {a b : Wf N D} (ha : MemH12 a) (hb : MemH12 b) :
    normH12Sq a + normH12Sq b ≤ normH12Sq (a + b) + normH12Sq (a - b) := by
  unfold normH12Sq
  rw [← Summable.tsum_add ha hb, ← Summable.tsum_add (paper_aux_memH12_add ha hb) (ha.sub hb)]
  refine Summable.tsum_le_tsum (fun pv => ?_) (ha.add hb)
    ((paper_aux_memH12_add ha hb).add (ha.sub hb))
  have hw : 0 ≤ (1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv) :=
    mul_nonneg (by have := kSq_nonneg (totalMom pv); positivity) (by linarith [kSqN_nonneg pv])
  have hpar := parallelogram_law_with_norm ℝ (a pv) (b pv)
  simp only [Pi.add_apply, Pi.sub_apply]
  nlinarith [mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖a pv‖, sq_nonneg ‖b pv‖] :
    ‖a pv‖ ^ 2 + ‖b pv‖ ^ 2 ≤ ‖a pv + b pv‖ ^ 2 + ‖a pv - b pv‖ ^ 2) hw]

/-- Polarization of `Q`:
`2 (Q_x - Q_y) = c₁ (Q_kin(δ,σ) + Q_kin(σ,δ)) + c₂ (Q_ee(δ,σ) + Q_ee(σ,δ))`,
with `δ = x - y`, `σ = x + y` and the coefficients of `qPsi`. -/
theorem paper_aux_qPsi_polar (hD : D ≤ 3) (hVee : VeeAssumption Vee) {x y : Wf N D}
    (hx : MemH12 x) (hy : MemH12 y) (m : Mom D) :
    2 * (qPsi Vee x m - qPsi Vee y m)
      = -4 * (N : ℂ) * (qKin (x - y) (x + y) m + qKin (x + y) (x - y) m)
        + -2 * (N : ℂ) * ((N : ℂ) - 1)
          * (qVee Vee (x - y) (x + y) m + qVee Vee (x + y) (x - y) m) := by
  have hσ := paper_aux_memH12_add hx hy
  obtain ⟨Ck, -, hK⟩ := qKin_bound (N := N) hD
  have k := fun a b (ha : MemH12 a) (hb : MemH12 b) => (hK a b ha hb).1 m
  have e1 := qKin_sub_left m (k x _ hx hσ) (k y _ hy hσ)
  have e2 := qKin_sub_right m (k _ x hσ hx) (k _ y hσ hy)
  have e3 := qKin_sub_right m (k x _ hx hσ) (k x y hx hy)
  have e4 := qKin_sub_right m (k y _ hy hσ) (k y x hy hx)
  have e5 := qKin_sub_left m (k _ x hσ hx) (k y x hy hx)
  have e6 := qKin_sub_left m (k _ y hσ hy) (k x y hx hy)
  rw [add_sub_cancel_right] at e3 e5
  rw [add_sub_cancel_left] at e4 e6
  have hkin : 2 * (qKin x x m - qKin y y m)
      = qKin (x - y) (x + y) m + qKin (x + y) (x - y) m := by
    linear_combination e3 + e5 - e4 - e6 - e1 - e2
  simp only [qPsi_eq_qKin_qVee]
  by_cases h01 : (1 : Fin N) = 0
  · have hN : (N : ℂ) - 1 = 0 := by rw [qb_eq_one_of_one_eq_zero h01]; simp
    rw [hN]
    linear_combination (-4 * (N : ℂ)) * hkin
  · obtain ⟨Cf, hCf0, hCf⟩ := hVee.voFormBound
    have hVL : MemL2 Vee := hVee.summable_sq
    obtain ⟨Cv, -, hVb⟩ := qVee_bound h01 hVee.real hVee.even hVL hCf0 hCf hD
    have v := fun a b (ha : MemH12 a) (hb : MemH12 b) => (hVb a b ha hb).1 m
    have f1 := qVee_sub_left Vee m (v x _ hx hσ) (v y _ hy hσ)
    have f2 := qVee_sub_right h01 hVL m hx hy (v _ x hσ hx) (v _ y hσ hy)
    have f3 := qVee_sub_right h01 hVL m hσ hy (v x _ hx hσ) (v x y hx hy)
    have f4 := qVee_sub_right h01 hVL m hσ hx (v y _ hy hσ) (v y x hy hx)
    have f5 := qVee_sub_left Vee m (v _ x hσ hx) (v y x hy hx)
    have f6 := qVee_sub_left Vee m (v _ y hσ hy) (v x y hx hy)
    rw [add_sub_cancel_right] at f3 f5
    rw [add_sub_cancel_left] at f4 f6
    have hvee : 2 * (qVee Vee x x m - qVee Vee y y m)
        = qVee Vee (x - y) (x + y) m + qVee Vee (x + y) (x - y) m := by
      linear_combination f3 + f5 - f4 - f6 - f1 - f2
    linear_combination (-4 * (N : ℂ)) * hkin + (-2 * (N : ℂ) * ((N : ℂ) - 1)) * hvee

/-- The pair form of `ne_qKin_dual`: `‖Q_kin(d,s) + Q_kin(s,d)‖²_{H⁻²} ≤ C ‖d‖²_{H¹} ‖s‖²_{H¹₂}`
(stated with `normH12Sq s + normH12Sq s`, the factor 2 absorbed in `C`; the same proof, with the
pairs `(d,s)`, `(s,d)` in place of `(a-b,a)`, `(b,a-b)`). -/
theorem paper_aux_qKin_dual_pair (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ d s : Wf N D, MemH12 d → MemH12 s →
      Summable (fun m => ((1 + kSq m) ^ 2)⁻¹ * ‖qKin d s m + qKin s d m‖ ^ 2) ∧
      ∑' m, ((1 + kSq m) ^ 2)⁻¹ * ‖qKin d s m + qKin s d m‖ ^ 2
        ≤ C * normHsSqN 1 d * (normH12Sq s + normH12Sq s) := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨C02, hC02, h02⟩ := ne_rho_sq (N := N) (D := D) (s₁ := 0) (s₂ := 2) le_rfl
    (by norm_num) (by linarith)
  obtain ⟨C20, hC20, h20⟩ := ne_rho_sq (N := N) (D := D) (s₁ := 2) (s₂ := 0) (by norm_num)
    le_rfl (by linarith)
  refine ⟨4 * (C02 + C20), by positivity, fun d s hd hs => ?_⟩
  have hA := normH12Sq_nonneg' hs
  have hB := normH12Sq_nonneg' hs
  obtain ⟨hd1, -⟩ := ne_memHsN_one_of_H12 hd
  have he := ne_normHsSqN_nonneg 1 d
  obtain ⟨-, -, sδ, nδ⟩ := ne_parts_H1 hd1
  obtain ⟨-, -, sa, na, -, -⟩ := qb_summable_parts hs
  obtain ⟨-, -, sb, nb, -, -⟩ := qb_summable_parts hs
  obtain ⟨R1, hR1⟩ : ∃ R : Mom D → ℝ, R = rhoAbs (fun p => √(kSq (p 0)) * ‖d p‖)
      (fun p => √(kSq (p 0)) * ‖s p‖) := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R : Mom D → ℝ, R = rhoAbs (fun p => √(kSq (p 0)) * ‖s p‖)
      (fun p => √(kSq (p 0)) * ‖d p‖) := ⟨_, rfl⟩
  obtain ⟨-, r1s, r1b⟩ := h02 (fun p => √(kSq (p 0)) * ‖d p‖)
    (fun p => √(kSq (p 0)) * ‖s p‖) (fun _ => by positivity) (fun _ => by positivity) sδ sa
  obtain ⟨-, r2s, r2b⟩ := h20 (fun p => √(kSq (p 0)) * ‖s p‖)
    (fun p => √(kSq (p 0)) * ‖d p‖) (fun _ => by positivity) (fun _ => by positivity) sb sδ
  rw [← hR1] at r1s r1b
  rw [← hR2] at r2s r2b
  have hpt : ∀ m, ((1 + kSq m) ^ 2)⁻¹ * ‖qKin d s m + qKin s d m‖ ^ 2
      ≤ 2 * R1 m ^ 2 + 2 * R2 m ^ 2 := by
    intro m
    have k1 := ne_qKin_pt hD hd hs m
    have k2 := ne_qKin_pt hD hs hd m
    rw [← hR1] at k1
    rw [← hR2] at k2
    have h := ne_dual_le_sq (X := fun m => qKin d s m + qKin s d m) (S := fun m => R1 m + R2 m) m
      (by
        show ‖qKin d s m + qKin s d m‖ ≤ (1 + kSq m) * (R1 m + R2 m)
        rw [mul_add]
        exact (norm_add_le _ _).trans (add_le_add k1 k2))
    refine h.trans ?_
    nlinarith [sq_nonneg (R1 m - R2 m)]
  have hG : Summable fun m => 2 * R1 m ^ 2 + 2 * R2 m ^ 2 := (r1s.mul_left 2).add (r2s.mul_left 2)
  have hs := Summable.of_nonneg_of_le (fun m => mul_nonneg (by positivity) (sq_nonneg _)) hpt hG
  refine ⟨hs, (Summable.tsum_le_tsum hpt hs hG).trans ?_⟩
  rw [(r1s.mul_left 2).tsum_add (r2s.mul_left 2), tsum_mul_left, tsum_mul_left]
  have t1 : 0 ≤ totNormSq 2 (fun p => √(kSq (p 0)) * ‖s p‖) :=
    tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 2 p) (sq_nonneg _)
  have t2 : 0 ≤ totNormSq 0 (fun p => √(kSq (p 0)) * ‖d p‖) :=
    tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 0 p) (sq_nonneg _)
  have b1 : C02 * totNormSq 0 (fun p => √(kSq (p 0)) * ‖d p‖)
      * totNormSq 2 (fun p => √(kSq (p 0)) * ‖s p‖)
      ≤ C02 * normHsSqN 1 d * (2 * normH12Sq s) :=
    mul_le_mul (mul_le_mul_of_nonneg_left nδ hC02) na t1 (by positivity)
  have b2 : C20 * totNormSq 2 (fun p => √(kSq (p 0)) * ‖s p‖)
      * totNormSq 0 (fun p => √(kSq (p 0)) * ‖d p‖)
      ≤ C20 * (2 * normH12Sq s) * normHsSqN 1 d :=
    mul_le_mul (mul_le_mul_of_nonneg_left nb hC20) nδ t2 (by positivity)
  nlinarith [mul_nonneg hC02 (mul_nonneg he hB), mul_nonneg hC20 (mul_nonneg he hA)]

/-- The pair form of `ne_qVee_dual` (`N ≥ 2`; same proof with the pairs `(d,s)`, `(s,d)`; stated
with `normH12Sq s + normH12Sq s`, the factor 2 absorbed in `C`). -/
theorem paper_aux_qVee_dual_pair (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee)
    (h01 : (1 : Fin N) ≠ 0) :
    ∃ C ≥ 0, ∀ d s : Wf N D, MemH12 d → MemH12 s →
      Summable (fun m => ((1 + kSq m) ^ 2)⁻¹ * ‖qVee Vee d s m + qVee Vee s d m‖ ^ 2) ∧
      ∑' m, ((1 + kSq m) ^ 2)⁻¹ * ‖qVee Vee d s m + qVee Vee s d m‖ ^ 2
        ≤ C * normHsSqN 1 d * (normH12Sq s + normH12Sq s) := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨C02, hC02, h02⟩ := ne_rho_sq (N := N) (D := D) (s₁ := 0) (s₂ := 2) le_rfl
    (by norm_num) (by linarith)
  obtain ⟨C20, hC20, h20⟩ := ne_rho_sq (N := N) (D := D) (s₁ := 2) (s₂ := 0) (by norm_num)
    le_rfl (by linarith)
  obtain ⟨Cf, hCf0, hCf⟩ := hVee.voFormBound
  have hVL : MemL2 Vee := hVee.summable_sq
  have hre : ∀ q, conj (Vee q) = Vee q := hVee.real
  refine ⟨72 * Cf * (C02 + C20), by positivity, fun d s hd hs => ?_⟩
  have hA := normH12Sq_nonneg' hs
  have hB := normH12Sq_nonneg' hs
  obtain ⟨hd1, -⟩ := ne_memHsN_one_of_H12 hd
  set e := normHsSqN 1 d with he_def
  have he : 0 ≤ e := ne_normHsSqN_nonneg 1 d
  obtain ⟨s1δ, n1δ, s2δ, n2δ⟩ := ne_parts_H1 hd1
  -- the interaction applied to `δ`, weightless
  have hcδ : Summable fun r => (1 : ℝ) * ((1 + kSq (r 0)) * ‖d r‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun r => by
      rw [one_mul]; exact mul_nonneg (bracket_pos _).le (sq_nonneg _)) (fun r => ?_) hd1
    rw [one_mul, pow_one]
    exact mul_le_mul_of_nonneg_right (by linarith [kSq_le_kSqN r 0]) (sq_nonneg _)
  obtain ⟨sVδ', nVδ'⟩ := von_bound h01 hre hVee.even hVL hCf0 hCf (W := fun _ => (1 : ℝ))
    (fun _ => one_pos) (fun _ _ => rfl) hcδ
  have sVδ : Summable fun p => totWeight 0 p * ‖vonOp Vee d p‖ ^ 2 :=
    sVδ'.congr fun p => by rw [ne_totWeight_zero]
  have nVδ : totNormSq 0 (fun p => ‖vonOp Vee d p‖) ≤ Cf * e := by
    have e1 : totNormSq 0 (fun p => ‖vonOp Vee d p‖)
        = ∑' r, (1 : ℝ) * ‖vonOp Vee d r‖ ^ 2 :=
      tsum_congr fun p => by rw [ne_totWeight_zero]
    rw [e1]
    refine nVδ'.trans (mul_le_mul_of_nonneg_left ?_ hCf0)
    refine Summable.tsum_le_tsum (fun r => ?_) hcδ hd1
    rw [one_mul, pow_one]
    exact mul_le_mul_of_nonneg_right (by linarith [kSq_le_kSqN r 0]) (sq_nonneg _)
  obtain ⟨s1a, n1a, s2a, n2a, -, -⟩ := qb_summable_parts hs
  obtain ⟨s1b, n1b, s2b, n2b, -, -⟩ := qb_summable_parts hs
  obtain ⟨sVa, nVa⟩ := qb_vonOp_weight h01 hre hVee.even hVL hCf0 hCf hs
  obtain ⟨sVb, nVb⟩ := qb_vonOp_weight h01 hre hVee.even hVL hCf0 hCf hs
  have pz : ∀ p, (0 : ℝ) ≤ ‖d p‖ := fun _ => norm_nonneg _
  obtain ⟨-, r1s, r1b⟩ := h02 _ _ pz (fun _ => norm_nonneg _) s1δ sVa
  obtain ⟨-, r2s, r2b⟩ := h02 _ _ (fun _ => by positivity) (fun _ => norm_nonneg _) s2δ sVa
  obtain ⟨-, r3s, r3b⟩ := h02 _ _ (fun _ => norm_nonneg _) (fun _ => by positivity) sVδ s2a
  obtain ⟨-, r4s, r4b⟩ := h20 _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) s1b sVδ
  obtain ⟨-, r5s, r5b⟩ := h20 _ _ (fun _ => by positivity) (fun _ => norm_nonneg _) s2b sVδ
  obtain ⟨-, r6s, r6b⟩ := h20 _ _ (fun _ => norm_nonneg _) (fun _ => by positivity) sVb s2δ
  obtain ⟨R1, hR1⟩ : ∃ R : Mom D → ℝ, R = rhoAbs (fun p => ‖d p‖)
      (fun p => ‖vonOp Vee s p‖) := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R : Mom D → ℝ, R = rhoAbs (fun p => √(kSq (p 0)) * ‖d p‖)
      (fun p => ‖vonOp Vee s p‖) := ⟨_, rfl⟩
  obtain ⟨R3, hR3⟩ : ∃ R : Mom D → ℝ, R = rhoAbs (fun p => ‖vonOp Vee d p‖)
      (fun p => √(kSq (p 0)) * ‖s p‖) := ⟨_, rfl⟩
  obtain ⟨R4, hR4⟩ : ∃ R : Mom D → ℝ, R = rhoAbs (fun p => ‖s p‖)
      (fun p => ‖vonOp Vee d p‖) := ⟨_, rfl⟩
  obtain ⟨R5, hR5⟩ : ∃ R : Mom D → ℝ, R = rhoAbs (fun p => √(kSq (p 0)) * ‖s p‖)
      (fun p => ‖vonOp Vee d p‖) := ⟨_, rfl⟩
  obtain ⟨R6, hR6⟩ : ∃ R : Mom D → ℝ, R = rhoAbs (fun p => ‖vonOp Vee s p‖)
      (fun p => √(kSq (p 0)) * ‖d p‖) := ⟨_, rfl⟩
  rw [← hR1] at r1s r1b
  rw [← hR2] at r2s r2b
  rw [← hR3] at r3s r3b
  rw [← hR4] at r4s r4b
  rw [← hR5] at r5s r5b
  rw [← hR6] at r6s r6b
  have hRn : ∀ m, 0 ≤ R1 m ∧ 0 ≤ R2 m ∧ 0 ≤ R3 m ∧ 0 ≤ R4 m ∧ 0 ≤ R5 m ∧ 0 ≤ R6 m := by
    intro m
    rw [hR1, hR2, hR3, hR4, hR5, hR6]
    exact ⟨ne_rhoAbs_nonneg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) m,
      ne_rhoAbs_nonneg (fun _ => by positivity) (fun _ => norm_nonneg _) m,
      ne_rhoAbs_nonneg (fun _ => norm_nonneg _) (fun _ => by positivity) m,
      ne_rhoAbs_nonneg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) m,
      ne_rhoAbs_nonneg (fun _ => by positivity) (fun _ => norm_nonneg _) m,
      ne_rhoAbs_nonneg (fun _ => norm_nonneg _) (fun _ => by positivity) m⟩
  have hpt : ∀ m, ((1 + kSq m) ^ 2)⁻¹ * ‖qVee Vee d s m + qVee Vee s d m‖ ^ 2
      ≤ 6 * (R1 m ^ 2 + R2 m ^ 2 + R3 m ^ 2 + R4 m ^ 2 + R5 m ^ 2 + R6 m ^ 2) := by
    intro m
    obtain ⟨y1, k1⟩ := ne_qVee_pt h01 hre hVee.even hVL hCf0 hCf hD hd hs m
    obtain ⟨y2, k2⟩ := ne_qVee_pt h01 hre hVee.even hVL hCf0 hCf hD hs hd m
    rw [← hR1, ← hR2, ← hR3] at k1
    rw [← hR4, ← hR5, ← hR6] at k2
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hRn m
    have hk := kSq_nonneg m
    have hsq := ne_sqrt_le_one_add hk
    have hs0 := Real.sqrt_nonneg (kSq m)
    have h := ne_dual_le_sq (X := fun m => qVee Vee d s m + qVee Vee s d m)
      (S := fun m => R1 m + R2 m + R3 m + R4 m + R5 m + R6 m) m (by
        show ‖qVee Vee d s m + qVee Vee s d m‖
          ≤ (1 + kSq m) * (R1 m + R2 m + R3 m + R4 m + R5 m + R6 m)
        refine (norm_add_le _ _).trans ?_
        have a1 : kSq m * R1 m ≤ (1 + kSq m) * R1 m :=
          mul_le_mul_of_nonneg_right (by linarith) n1
        have a2 : √(kSq m) * R2 m ≤ (1 + kSq m) * R2 m := mul_le_mul_of_nonneg_right hsq n2
        have a3 : √(kSq m) * R3 m ≤ (1 + kSq m) * R3 m := mul_le_mul_of_nonneg_right hsq n3
        have a4 : kSq m * R4 m ≤ (1 + kSq m) * R4 m :=
          mul_le_mul_of_nonneg_right (by linarith) n4
        have a5 : √(kSq m) * R5 m ≤ (1 + kSq m) * R5 m := mul_le_mul_of_nonneg_right hsq n5
        have a6 : √(kSq m) * R6 m ≤ (1 + kSq m) * R6 m := mul_le_mul_of_nonneg_right hsq n6
        have ex : (1 + kSq m) * (R1 m + R2 m + R3 m + R4 m + R5 m + R6 m)
            = (1 + kSq m) * R1 m + (1 + kSq m) * R2 m + (1 + kSq m) * R3 m
              + (1 + kSq m) * R4 m + (1 + kSq m) * R5 m + (1 + kSq m) * R6 m := by ring
        rw [ex]
        linarith)
    exact h.trans (ne_sq_sum6 _ _ _ _ _ _)
  have hG : Summable fun m =>
      6 * (R1 m ^ 2 + R2 m ^ 2 + R3 m ^ 2 + R4 m ^ 2 + R5 m ^ 2 + R6 m ^ 2) :=
    (((((r1s.add r2s).add r3s).add r4s).add r5s).add r6s).mul_left 6
  have hs := Summable.of_nonneg_of_le (fun m => mul_nonneg (by positivity) (sq_nonneg _)) hpt hG
  refine ⟨hs, (Summable.tsum_le_tsum hpt hs hG).trans ?_⟩
  rw [tsum_mul_left, (((((r1s.add r2s).add r3s).add r4s).add r5s)).tsum_add r6s,
    ((((r1s.add r2s).add r3s).add r4s)).tsum_add r5s, (((r1s.add r2s).add r3s)).tsum_add r4s,
    ((r1s.add r2s)).tsum_add r3s, r1s.tsum_add r2s]
  have t0 : ∀ g : (Fin N → Mom D) → ℝ, 0 ≤ totNormSq 0 g := fun g =>
    tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 0 p) (sq_nonneg _)
  have t2 : ∀ g : (Fin N → Mom D) → ℝ, 0 ≤ totNormSq 2 g := fun g =>
    tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 2 p) (sq_nonneg _)
  set X := normH12Sq s + normH12Sq s with hX
  have key : ∀ C Y : ℝ, 0 ≤ C → C ≤ C02 + C20 → 0 ≤ Y → Y ≤ X →
      2 * Cf * C * e * Y ≤ 2 * Cf * (C02 + C20) * e * X := by
    intro C Y hC hC' hY hY'
    have h1 : 2 * Cf * C * e ≤ 2 * Cf * (C02 + C20) * e := by gcongr
    exact mul_le_mul h1 hY' hY (by positivity)
  have b1 : ∑' m, R1 m ^ 2 ≤ 2 * Cf * (C02 + C20) * e * X := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left n1δ hC02) nVa (t2 _) (by positivity)
    refine r1b.trans (this.trans ?_)
    calc C02 * e * (2 * Cf * normH12Sq s) = 2 * Cf * C02 * e * normH12Sq s := by ring
      _ ≤ _ := key _ _ hC02 (by linarith) hA (by linarith)
  have b2 : ∑' m, R2 m ^ 2 ≤ 2 * Cf * (C02 + C20) * e * X := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left n2δ hC02) nVa (t2 _) (by positivity)
    refine r2b.trans (this.trans ?_)
    calc C02 * e * (2 * Cf * normH12Sq s) = 2 * Cf * C02 * e * normH12Sq s := by ring
      _ ≤ _ := key _ _ hC02 (by linarith) hA (by linarith)
  have b3 : ∑' m, R3 m ^ 2 ≤ 2 * Cf * (C02 + C20) * e * X := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left nVδ hC02) n2a (t2 _) (by positivity)
    refine r3b.trans (this.trans ?_)
    calc C02 * (Cf * e) * (2 * normH12Sq s) = 2 * Cf * C02 * e * normH12Sq s := by ring
      _ ≤ _ := key _ _ hC02 (by linarith) hA (by linarith)
  have b4 : ∑' m, R4 m ^ 2 ≤ 2 * Cf * (C02 + C20) * e * X := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left n1b hC20) nVδ (t0 _) (by positivity)
    refine r4b.trans (this.trans ?_)
    calc C20 * (2 * normH12Sq s) * (Cf * e) = 2 * Cf * C20 * e * normH12Sq s := by ring
      _ ≤ _ := key _ _ hC20 (by linarith) hB (by linarith)
  have b5 : ∑' m, R5 m ^ 2 ≤ 2 * Cf * (C02 + C20) * e * X := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left n2b hC20) nVδ (t0 _) (by positivity)
    refine r5b.trans (this.trans ?_)
    calc C20 * (2 * normH12Sq s) * (Cf * e) = 2 * Cf * C20 * e * normH12Sq s := by ring
      _ ≤ _ := key _ _ hC20 (by linarith) hB (by linarith)
  have b6 : ∑' m, R6 m ^ 2 ≤ 2 * Cf * (C02 + C20) * e * X := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left nVb hC20) n2δ (t0 _) (by positivity)
    refine r6b.trans (this.trans ?_)
    calc C20 * (2 * Cf * normH12Sq s) * e = 2 * Cf * C20 * e * normH12Sq s := by ring
      _ ≤ _ := key _ _ hC20 (by linarith) hB (by linarith)
  have hfin : 72 * Cf * (C02 + C20) * e * X = 6 * (6 * (2 * Cf * (C02 + C20) * e * X)) := by
    ring
  rw [hfin]
  linarith


/-- **Lemma 3.5, (3.3) (paper l.699–703), literal form.** For `V_Ψ` as defined in (2.4),
uniformly in `t ∈ [0,T]`,
`‖V_{Ψ₁} - V_{Ψ₂}‖_{H^s} ≤ C ‖Ψ₁ - Ψ₂‖_{H¹_s} ‖Ψ₁ + Ψ₂‖_{H¹₂}` for `s ∈ {0,2}`.

Encoding: `V_{Ψᵢ}(t)` is any `Vᵢ` with `IsVPsi … t Ψᵢ Vᵢ` (unique by `paper_VPsi_wellDefined`), as
in `paper_lemma_3_5_eq_3_2`. Conjunct 1 is `s = 0`, conjunct 2 is `s = 2`. Norms (Definition 2.5,
l.357–369): `‖Ψ‖_{H¹_0} = E₀(Ψ)^{1/2} = ⟨Ψ, H₀Ψ⟩^{1/2}`, equivalent to the `H¹` norm by
Assumption 2.1 (`H₀ ≥ 1` and `V_ee² ≤ C(1-Δ)`), so it is written `√(normHsSqN 1 ·)`; `‖Ψ‖_{H¹₂}`
is the equivalent norm `√(normH12Sq ·)` (D10); `‖·‖_{H⁰}` is `√2 ‖·‖₂` in the paper's convention
and is written `√(normL2Sq ·)`. The equivalence constants are absorbed in `C`. Hypotheses as in
`paper_lemma_3_5_eq_3_2` (the data of Theorem 2.6, the paper's standing context; the hypotheses on
`Ψ₀` inside `DensityData` are not used), plus
`Ψ₁, Ψ₂ ∈ H¹₂` (unavoidable: `normH12Sq` of a non-`H¹₂` state is the junk value `0`). No symmetry
of `Ψᵢ` is assumed (the paper's proof uses the fermionic symmetry to rewrite `Q`, l.724; the Lean
`Q_Ψ` is the formula (2.5) for any `Ψ`, and the existing bounds `qKin_bound`, `qVee_bound` do not
need it), so the statement is at least as strong as the paper's. (statement pending approval) -/
theorem paper_lemma_3_5_eq_3_3 (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ Ψ₁ Ψ₂ : Wf N D, MemH12 Ψ₁ → MemH12 Ψ₂ → ∀ V₁ V₂ : Fn D,
      IsVPsi Vee ρ ρ'' t Ψ₁ V₁ → IsVPsi Vee ρ ρ'' t Ψ₂ V₂ →
      √(normL2Sq (V₁ - V₂)) ≤ C * √(normHsSqN 1 (Ψ₁ - Ψ₂)) * √(normH12Sq (Ψ₁ + Ψ₂)) ∧
      √(normHsSq 2 (V₁ - V₂)) ≤ C * √(normH12Sq (Ψ₁ - Ψ₂)) * √(normH12Sq (Ψ₁ + Ψ₂)) := by
  obtain ⟨Ci, hCi, hinv⟩ := hdata.invert_K_exists hD
  obtain ⟨A, hA⟩ := paper_aux_uniform_l1 hD hdata.mem_D
  obtain ⟨C₀, hC₀, hest⟩ := kAct_H2_estimate (D := D) hdata.c_pos A
  obtain ⟨CL, hCL, hlip⟩ := qPsi_lipschitz (N := N) hD hVee
  obtain ⟨CK, hCK, hKd⟩ := paper_aux_qKin_dual_pair (N := N) hD
  set c1 : ℂ := -4 * (N : ℂ) with hc1
  set c2 : ℂ := -2 * (N : ℂ) * ((N : ℂ) - 1) with hc2
  obtain ⟨CV, hCV, hVd⟩ : ∃ CV ≥ 0, ∀ d s : Wf N D, MemH12 d → MemH12 s →
      Summable (fun m => ((1 + kSq m) ^ 2)⁻¹ * ‖c2 * (qVee Vee d s m + qVee Vee s d m)‖ ^ 2) ∧
      ∑' m, ((1 + kSq m) ^ 2)⁻¹ * ‖c2 * (qVee Vee d s m + qVee Vee s d m)‖ ^ 2
        ≤ CV * normHsSqN 1 d * (normH12Sq s + normH12Sq s) := by
    by_cases h01 : (1 : Fin N) = 0
    · have hz : c2 = 0 := by
        simp only [hc2, qb_eq_one_of_one_eq_zero h01, Nat.cast_one, sub_self, mul_zero]
      refine ⟨0, le_rfl, fun d s _ _ => ?_⟩
      simp only [hz, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, tsum_zero]
      exact ⟨summable_zero, le_rfl⟩
    · obtain ⟨CV, hCV, hb⟩ := paper_aux_qVee_dual_pair hD hVee h01
      refine ⟨‖c2‖ ^ 2 * CV, by positivity, fun d s hd hs => ?_⟩
      obtain ⟨hs1, hle⟩ := hb d s hd hs
      have e : ∀ m, ((1 + kSq m) ^ 2)⁻¹ * ‖c2 * (qVee Vee d s m + qVee Vee s d m)‖ ^ 2
          = ‖c2‖ ^ 2 * (((1 + kSq m) ^ 2)⁻¹ * ‖qVee Vee d s m + qVee Vee s d m‖ ^ 2) :=
        fun m => by rw [norm_mul, mul_pow]; ring
      simp only [e]
      refine ⟨hs1.mul_left _, ?_⟩
      rw [tsum_mul_left]
      calc _ ≤ ‖c2‖ ^ 2 * (CV * normHsSqN 1 d * (normH12Sq s + normH12Sq s)) :=
            mul_le_mul_of_nonneg_left hle (sq_nonneg _)
        _ = _ := by ring
  set K0 := Ci / 2 * (‖c1‖ ^ 2 * CK + CV) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  set K2 := C₀ * CL / 2 with hK2
  have hK20 : 0 ≤ K2 := by positivity
  refine ⟨√K0 + √K2, by positivity, fun t ht Ψ₁ Ψ₂ h₁ h₂ V₁ V₂ hV₁ hV₂ => ?_⟩
  have hρ4 : MemHs 4 (ρ t) := hdata.mem_D.1.1 t ht
  have hρ1 : MemHs 1 (ρ t) := memHs_mono (by norm_num) hρ4
  set u := V₁ - V₂ with hudef
  have hu : MemHs 2 u := hV₁.1.sub hV₂.1
  have hu0 : u 0 = 0 := by simp [hudef, hV₁.2.1, hV₂.2.1]
  have hKu : ∀ m, kAct (ρ t) u m = (qPsi Vee Ψ₁ m - qPsi Vee Ψ₂ m) / 2 := by
    intro m
    rw [hudef, ne_kAct_sub_right hρ1 (memHs_mono (Nat.zero_le _) hV₁.1)
      (memHs_mono (Nat.zero_le _) hV₂.1)]
    have e1 := hV₁.2.2 m
    have e2 := hV₂.2.2 m
    simp only [Pi.sub_apply]
    linear_combination (e1 - e2) / 2
  have hδ := h₁.sub h₂
  have hσ := paper_aux_memH12_add h₁ h₂
  have hpol := fun m => paper_aux_qPsi_polar hD hVee h₁ h₂ m
  set nd := normHsSqN 1 (Ψ₁ - Ψ₂)
  set nδ := normH12Sq (Ψ₁ - Ψ₂)
  set nσ := normH12Sq (Ψ₁ + Ψ₂)
  have hnd : 0 ≤ nd := ne_normHsSqN_nonneg 1 _
  have hnδ : 0 ≤ nδ := normH12Sq_nonneg' hδ
  have hnσ : 0 ≤ nσ := normH12Sq_nonneg' hσ
  have hsq0 : √K0 * √nd * √nσ ≤ (√K0 + √K2) * √nd * √nσ := by
    gcongr; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hsq2 : √K2 * √nδ * √nσ ≤ (√K0 + √K2) * √nδ * √nσ := by
    gcongr; exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  constructor
  · -- `s = 0`: duality, polarization and the pair bounds in `H⁻²`
    obtain ⟨w, hw2, -, hKw, hwb, -⟩ := hinv t ht u hu.memL2 hu0
    obtain ⟨-, hdual⟩ := ne_dual_bound (hA t ht).1 (hdata.real t ht) hu hw2 hKw hCi hwb
    obtain ⟨sK, bK⟩ := hKd _ _ hδ hσ
    obtain ⟨sV, bV⟩ := hVd _ _ hδ hσ
    set XK := fun m => qKin (Ψ₁ - Ψ₂) (Ψ₁ + Ψ₂) m + qKin (Ψ₁ + Ψ₂) (Ψ₁ - Ψ₂) m
    set XV := fun m => qVee Vee (Ψ₁ - Ψ₂) (Ψ₁ + Ψ₂) m + qVee Vee (Ψ₁ + Ψ₂) (Ψ₁ - Ψ₂) m
    have hpt : ∀ m, ((1 + kSq m) ^ 2)⁻¹ * ‖kAct (ρ t) u m‖ ^ 2
        ≤ 1 / 8 * (‖c1‖ ^ 2 * (((1 + kSq m) ^ 2)⁻¹ * ‖XK m‖ ^ 2)
          + ((1 + kSq m) ^ 2)⁻¹ * ‖c2 * XV m‖ ^ 2) := by
      intro m
      have hw : 0 ≤ ((1 + kSq m) ^ 2)⁻¹ := by have := bracket_pos m; positivity
      have e : kAct (ρ t) u m = (c1 * XK m + c2 * XV m) / 4 := by
        rw [hKu m]
        linear_combination hpol m / 4
      have hn : ‖kAct (ρ t) u m‖ ^ 2 ≤ (‖c1 * XK m‖ ^ 2 + ‖c2 * XV m‖ ^ 2) / 8 := by
        rw [e, norm_div, div_pow]
        have h4 : ‖(4 : ℂ)‖ = 4 := by simp
        rw [h4]
        have := norm_add_sq_le (c1 * XK m) (c2 * XV m)
        nlinarith
      rw [norm_mul, mul_pow] at hn
      nlinarith [mul_le_mul_of_nonneg_left hn hw]
    have hR : Summable fun m => 1 / 8 * (‖c1‖ ^ 2 * (((1 + kSq m) ^ 2)⁻¹ * ‖XK m‖ ^ 2)
          + ((1 + kSq m) ^ 2)⁻¹ * ‖c2 * XV m‖ ^ 2) := ((sK.mul_left _).add sV).mul_left _
    have hsL := Summable.of_nonneg_of_le (fun m => mul_nonneg
      (by have := bracket_pos m; positivity) (sq_nonneg _)) hpt hR
    have hsum := Summable.tsum_le_tsum hpt hsL hR
    rw [tsum_mul_left, (sK.mul_left _).tsum_add sV, tsum_mul_left] at hsum
    have hfin : normL2Sq u ≤ K0 * nd * nσ := by
      refine hdual.trans ?_
      calc 2 * Ci * ∑' m, ((1 + kSq m) ^ 2)⁻¹ * ‖kAct (ρ t) u m‖ ^ 2
          ≤ 2 * Ci * (1 / 8 * (‖c1‖ ^ 2 * (CK * nd * (nσ + nσ)) + CV * nd * (nσ + nσ))) := by
            refine mul_le_mul_of_nonneg_left (hsum.trans ?_) (by positivity)
            gcongr
        _ = K0 * nd * nσ := by rw [hK0]; ring
    refine (Real.sqrt_le_sqrt hfin).trans (le_of_eq_of_le ?_ hsq0)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hK00]
  · -- `s = 2`: the Lipschitz bound of `Q` used twice (`Q_{-Ψ} = Q_Ψ`) and the parallelogram law
    have hKle := (hest (ρ t) (hA t ht).1 (hA t ht).2 (hdata.positivity t ht) u hu hu0).2
    obtain ⟨-, -, hL1⟩ := hlip Ψ₁ Ψ₂ h₁ h₂
    obtain ⟨-, -, hL2⟩ := hlip Ψ₁ (-Ψ₂) h₁ (paper_aux_memH12_neg h₂)
    rw [paper_aux_qPsi_neg, sub_neg_eq_add, paper_aux_normH12Sq_neg] at hL2
    have hpar := paper_aux_normH12Sq_par h₁ h₂
    set L := normL2Sq (qPsi Vee Ψ₁ - qPsi Vee Ψ₂) with hLdef
    have hn1 := normH12Sq_nonneg' h₁
    have hn2 := normH12Sq_nonneg' h₂
    have hLb : L ≤ 2 * CL * nδ * nσ := by
      rcases le_total nδ nσ with h | h
      · nlinarith [mul_le_mul_of_nonneg_left (hpar.trans (by linarith : nσ + nδ ≤ 2 * nσ))
          (mul_nonneg hCL hnδ)]
      · nlinarith [mul_le_mul_of_nonneg_left (hpar.trans (by linarith : nσ + nδ ≤ 2 * nδ))
          (mul_nonneg hCL hnσ)]
    have hKL : normL2Sq (kAct (ρ t) u) = L / 4 := by
      rw [hLdef]
      unfold normL2Sq
      rw [← tsum_div_const]
      refine tsum_congr fun m => ?_
      rw [hKu m, norm_div, div_pow, Pi.sub_apply]
      norm_num
    have hfin : normHsSq 2 u ≤ K2 * nδ * nσ := by
      calc normHsSq 2 u ≤ C₀ * (L / 4) := hKL ▸ hKle
        _ ≤ C₀ * (2 * CL * nδ * nσ / 4) := by gcongr
        _ = K2 * nδ * nσ := by rw [hK2]; ring
    refine (Real.sqrt_le_sqrt hfin).trans (le_of_eq_of_le ?_ hsq2)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hK20]

/-! ## Lemma 3.6 with the momentum cutoff -/

/-- **Lemma 3.6 (paper l.770–783), with the regularizer `P_S` in place of `Π_L` (D34(a)).** Let
`V_ee, Ψ₀, ρ, T` be as in Theorem 2.6 and let `S` be a finite set of momenta. Then the equation
`i∂ₜΨ_S(t) = P_S H_{U_{Ψ_S(t)}(t)} P_S Ψ_S(t)`, `Ψ_S(0) = P_S Ψ₀`, admits a unique solution
`Ψ_S ∈ C¹([0,T]; Ran P_S)`.

Encoding: `Ran P_S` is `ℂ^S` (`NxE S`), with `nxExt S` the embedding into `N`-body coefficient
functions and `nxRes S` the restriction (`nxRes S Ψ₀` is `P_S Ψ₀`); `nxLin Vee S W x` is
`-i P_S H_W P_S x`. `U_{Ψ_S(t)}(t) = V_{Ψ_S(t)}(t) - ∇·j_{Ψ_S(t)} - ∂ₜρ(t)` (2.7) is
`nlsPot V ρ' (nxExt S ∘ ψ) t`, with `V(t)` any curve satisfying (2.4) for `Ψ_S(t)` at every
`t ∈ [0,T]` (`IsVPsi`, unique by `paper_VPsi_wellDefined`, so naming `V` adds no freedom).
Conjunct 1: the initial value. Conjunct 2: some such `V` exists, `Ψ_S` has the derivative given by
the equation at every `t ∈ [0,T]` (one-sided at the endpoints), and the derivative is continuous on
`[0,T]` (`C¹`). Conjunct 3: every curve with the same initial value that is differentiable on
`[0,T]` with the equation (for some `W` satisfying (2.4)) agrees with `Ψ_S` on `[0,T]`; this
uniqueness needs no `C¹` hypothesis, so it is at least the paper's.

Differences from the paper (D34(a)): `P_S` (a momentum cutoff) for the spectral projection
`Π_L = 1(H₀ ≤ L)`; the initial value is `P_S Ψ₀`, not normalized, so the paper's condition
`‖Π_L Ψ₀‖₂ > 1/2` is dropped and `S` is any finite set (the formalization later takes the
permutation-invariant `S_n = {|p⃗|² ≤ n}`, `nxS`). (statement pending approval) -/
theorem paper_lemma_3_6 (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) (S : Finset (Fin N → Mom D)) :
    ∃ ψ : ℝ → NxE S, ψ 0 = nxRes S Ψ₀ ∧
      (∃ V : ℝ → Fn D,
        (∀ t ∈ Icc 0 T, IsVPsi Vee ρ ρ'' t (nxExt S (ψ t)) (V t) ∧
          HasDerivWithinAt ψ (nxLin Vee S (nlsPot V ρ' (fun s => nxExt S (ψ s)) t) (ψ t))
            (Icc 0 T) t) ∧
        ContinuousOn (fun t => nxLin Vee S (nlsPot V ρ' (fun s => nxExt S (ψ s)) t) (ψ t))
          (Icc 0 T)) ∧
      ∀ φ : ℝ → NxE S, φ 0 = nxRes S Ψ₀ → ∀ W : ℝ → Fn D,
        (∀ t ∈ Icc 0 T, IsVPsi Vee ρ ρ'' t (nxExt S (φ t)) (W t) ∧
          HasDerivWithinAt φ (nxLin Vee S (nlsPot W ρ' (fun s => nxExt S (φ s)) t) (φ t))
            (Icc 0 T) t) →
        ∀ t ∈ Icc 0 T, φ t = ψ t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hdata.nx_G_props hD hVee S
  obtain ⟨ψ, h0, hψ, huniq⟩ :=
    nx_ode_exists hD hVee h1 h2 h3 h4 h5 hdata.T_pos.le (nxRes S Ψ₀)
  obtain ⟨CV, -, hVs⟩ := hdata.nx_V_spec (Vee := Vee) hD
  have hVspec : ∀ t ∈ Icc 0 T, ∀ x : NxE S,
      IsVPsi Vee ρ ρ'' t (nxExt S x) (nxV Vee ρ ρ'' t (nxExt S x)) := fun t ht x => by
    obtain ⟨a, b, c⟩ := nx_ext_data hD hVee x
    exact (hVs t ht _ a b c).2.1
  have hU : ∀ (V : ℝ → Fn D) (φ : ℝ → NxE S),
      (∀ t ∈ Icc 0 T, IsVPsi Vee ρ ρ'' t (nxExt S (φ t)) (V t)) → ∀ t ∈ Icc 0 T,
        nlsPot V ρ' (fun s => nxExt S (φ s)) t = nxU Vee ρ ρ' ρ'' T t (nxExt S (φ t)) := by
    intro V φ hV t ht
    have := paper_aux_isVPsi_unique hD hdata ht (hV t ht) (hVspec t ht (φ t))
    simp only [nlsPot, nxU, nx_clamp_of_mem ht, this]
  have hUψ := hU (fun t => nxV Vee ρ ρ'' t (nxExt S (ψ t))) ψ (fun s hs => hVspec s hs (ψ s))
  refine ⟨ψ, h0, ⟨fun t => nxV Vee ρ ρ'' t (nxExt S (ψ t)),
    fun t ht => ⟨hVspec t ht (ψ t), ?_⟩, ?_⟩, ?_⟩
  · rw [hUψ t ht]
    exact hψ t ht
  · have hc : ContinuousOn ψ (Icc 0 T) := fun t ht => (hψ t ht).continuousWithinAt
    refine (paper_aux_lin_contOn hVee h1 h3 h4 h5 hc).congr fun t ht => ?_
    simp only [hUψ t ht]
  · intro φ hφ0 W hW t ht
    refine huniq φ hφ0 (fun s hs => ?_) t ht
    rw [← hU W φ (fun r hr => (hW r hr).1) s hs]
    exact (hW s hs).2

end Data

/-! ## Lemma 3.8 with the paper's error term -/

section Energy

variable [NeZero N]

/-- The commutator bound with the paper's weight (Lemma 3.8, l.957–967):
`‖[b_M(𝒫), W(x₁)] Ψ‖²₂ ≤ C ‖W‖²_{H²} ‖⟨𝒫⟩²Ψ‖²₂`, uniformly in `M`; the proof of `rg_comm_bound`
with the `H²` norm of `Ψ` replaced by the total-momentum weight it passes through. -/
theorem paper_aux_comm_bound (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ (M : ℝ) (W : Fn D) (Ψ : Wf N D), MemHs 2 W → MemL2N Ψ →
      Summable (fun p => totWeight 2 p * ‖Ψ p‖ ^ 2) →
      MemL2N (rgComm M W Ψ) ∧
        normL2SqN (rgComm M W Ψ) ≤ C * normHsSq 2 W * ∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2 := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨C₁, hC₁, h1⟩ := mulAbs_bound (N := N) (D := D) (s := 0) (s₁ := 0) (s₂ := 2)
    (by norm_num) (by norm_num) (by linarith)
  obtain ⟨C₂, hC₂, h2⟩ := mulAbs_bound (N := N) (D := D) (s := 0) (s₁ := 2) (s₂ := 0)
    (by norm_num) (by norm_num) (by linarith)
  set c : ℝ := 1 with hc
  refine ⟨C₁ * 4 * (2 * c) + C₂ * 2 * (2 * c), by positivity,
    fun M W Ψ hW hΨ2 hT => ?_⟩
  have hW2 := hW.summable_sq
  have hTle : ∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2 ≤ c * ∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2 := by
    rw [hc, one_mul]
  have hbΨ : MemL2N (rgMul (rgB M) Ψ) := by
    have h := rg_rgMul_weighted (g := rgB M) (G := M ^ 2)
      (fun P => by rw [abs_of_nonneg (rgB_nonneg M P)]; exact rgB_le_sq M P)
      (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one) (Φ := Ψ)
      (Summable.congr hΨ2 fun p => (one_mul _).symm)
    exact Summable.congr h.1 fun p => one_mul _
  -- the two majorants
  set a₁ : Mom D → ℝ := fun q => 2 * kSq q * ‖W q‖ with ha₁
  set b₂ : (Fin N → Mom D) → ℝ := fun p => kSq (totalMom p) * ‖Ψ p‖ with hb₂
  have ha₁0 : ∀ q, 0 ≤ a₁ q := fun q => by have := kSq_nonneg q; positivity
  have hb₂0 : ∀ p, 0 ≤ b₂ p := fun p => by have := kSq_nonneg (totalMom p); positivity
  have hA₁ : Summable fun q => (1 + kSq q) ^ (0 : ℝ) * a₁ q ^ 2 := by
    refine Summable.of_nonneg_of_le (fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _)
      (sq_nonneg _)) (fun q => ?_) (hW.mul_left 4)
    simp only [Real.rpow_zero, one_mul, ha₁, mul_pow]
    have := kSq_nonneg q
    nlinarith [sq_nonneg ‖W q‖, sq_nonneg (kSq q)]
  have hA₁le : ∑' q, (1 + kSq q) ^ (0 : ℝ) * a₁ q ^ 2 ≤ 4 * normHsSq 2 W := by
    rw [normHsSq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun q => ?_) hA₁ (hW.mul_left 4)
    simp only [Real.rpow_zero, one_mul, ha₁, mul_pow]
    nlinarith [sq_nonneg ‖W q‖, sq_nonneg (kSq q)]
  have hB₁ : Summable fun p => (1 + kSqN p ^ 0) * totWeight 2 p * ‖Ψ p‖ ^ 2 :=
    (hT.mul_left 2).congr fun p => by simp only [pow_zero]; ring
  have hB₁le : ∑' p, (1 + kSqN p ^ 0) * totWeight 2 p * ‖Ψ p‖ ^ 2
      ≤ 2 * c * (∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2) := by
    rw [show (fun p => (1 + kSqN p ^ 0) * totWeight 2 p * ‖Ψ p‖ ^ 2)
      = fun p => 2 * (totWeight 2 p * ‖Ψ p‖ ^ 2) from funext fun p => by simp only [pow_zero]; ring,
      tsum_mul_left]
    linarith
  have hA₂ : Summable fun q => (1 + kSq q) ^ (2 : ℝ) * ‖W q‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _)
      (sq_nonneg _)) (fun q => ?_) (hW.mul_left 2)
    rw [Real.rpow_two]
    have := rg_sq_bracket_le q
    nlinarith [sq_nonneg ‖W q‖]
  have hA₂le : ∑' q, (1 + kSq q) ^ (2 : ℝ) * ‖W q‖ ^ 2 ≤ 2 * normHsSq 2 W := by
    rw [normHsSq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun q => ?_) hA₂ (hW.mul_left 2)
    rw [Real.rpow_two]
    have := rg_sq_bracket_le q
    nlinarith [sq_nonneg ‖W q‖]
  have hb₂le : ∀ p, (1 + kSqN p ^ 0) * totWeight 0 p * b₂ p ^ 2
      ≤ 2 * (totWeight 2 p * ‖Ψ p‖ ^ 2) := fun p => by
    simp only [pow_zero, ne_totWeight_zero, rg_totWeight_two_eq, hb₂, mul_pow]
    have := kSq_nonneg (totalMom p)
    nlinarith [sq_nonneg ‖Ψ p‖]
  have hB₂ : Summable fun p => (1 + kSqN p ^ 0) * totWeight 0 p * b₂ p ^ 2 :=
    Summable.of_nonneg_of_le (fun p => by rw [ne_totWeight_zero]; positivity) hb₂le
      (hT.mul_left 2)
  have hB₂le : ∑' p, (1 + kSqN p ^ 0) * totWeight 0 p * b₂ p ^ 2
      ≤ 2 * c * (∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2) := by
    refine (Summable.tsum_le_tsum hb₂le hB₂ (hT.mul_left 2)).trans ?_
    rw [tsum_mul_left]; linarith
  obtain ⟨-, s1, le1⟩ := h1 a₁ (fun p => ‖Ψ p‖) ha₁0 (fun _ => norm_nonneg _) hA₁ hB₁
  obtain ⟨-, s2, le2⟩ := h2 (fun q => ‖W q‖) b₂ (fun _ => norm_nonneg _) hb₂0 hA₂ hB₂
  -- pointwise bound
  have hpt : ∀ p, ‖rgComm M W Ψ p‖
      ≤ mulAbs a₁ (fun p => ‖Ψ p‖) p + mulAbs (fun q => ‖W q‖) b₂ p := by
    intro p
    rw [rgComm_eq hW2 hΨ2 hbΨ p]
    have sm1 : Summable fun q => a₁ q * ‖Ψ (Function.update p 0 (p 0 - q))‖ :=
      ne_slice_summable ha₁0 (fun _ => norm_nonneg _)
        (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun q => by
          simp [Real.rpow_zero]) hA₁) hΨ2 0 p
    have sm2 : Summable fun q => ‖W q‖ * b₂ (Function.update p 0 (p 0 - q)) :=
      ne_slice_summable (fun _ => norm_nonneg _) hb₂0 hW2
        (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => by
          have := hb₂le p; simp only [pow_zero, ne_totWeight_zero] at this
          linarith [sq_nonneg (b₂ p)])
          (hT.mul_left 2)) 0 p
    have hle : ∀ q, ‖W q * (((rgB M (totalMom p) - rgB M (totalMom p - q) : ℝ) : ℂ)
        * Ψ (Function.update p 0 (p 0 - q)))‖
        ≤ a₁ q * ‖Ψ (Function.update p 0 (p 0 - q))‖
          + ‖W q‖ * b₂ (Function.update p 0 (p 0 - q)) := by
      intro q
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, ha₁, hb₂, rg_totalMom_update]
      have hc := rg_b_comm M (totalMom p) q
      have h0 := norm_nonneg (W q)
      have h0' := norm_nonneg (Ψ (Function.update p 0 (p 0 - q)))
      have := mul_le_mul_of_nonneg_left hc (mul_nonneg h0 h0')
      nlinarith [this]
    calc _ ≤ ∑' q, ‖W q * (((rgB M (totalMom p) - rgB M (totalMom p - q) : ℝ) : ℂ)
          * Ψ (Function.update p 0 (p 0 - q)))‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
            (sm1.add sm2))
      _ ≤ ∑' q, (a₁ q * ‖Ψ (Function.update p 0 (p 0 - q))‖
          + ‖W q‖ * b₂ (Function.update p 0 (p 0 - q))) :=
          Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
            (sm1.add sm2)) (sm1.add sm2)
      _ = _ := by rw [sm1.tsum_add sm2]; rfl
  have hsq : ∀ p, ‖rgComm M W Ψ p‖ ^ 2 ≤ (1 + kSqN p ^ 0) * mulAbs a₁ (fun p => ‖Ψ p‖) p ^ 2
      + (1 + kSqN p ^ 0) * mulAbs (fun q => ‖W q‖) b₂ p ^ 2 := by
    intro p
    have h := pow_le_pow_left₀ (norm_nonneg _) (hpt p) 2
    have h' := sq_nonneg (mulAbs a₁ (fun p => ‖Ψ p‖) p - mulAbs (fun q => ‖W q‖) b₂ p)
    simp only [pow_zero]
    nlinarith [h, h']
  have hs := s1.add s2
  have hmem := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hsq hs
  refine ⟨hmem, (Summable.tsum_le_tsum hsq hmem hs).trans ?_⟩
  rw [s1.tsum_add s2]
  have hnW : 0 ≤ normHsSq 2 W := tsum_nonneg fun m => mul_nonneg
    (by have := kSq_nonneg m; positivity) (sq_nonneg ‖W m‖)
  have hnΨ : 0 ≤ ∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2 :=
    tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 2 p) (sq_nonneg _)
  have k1 := le1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hA₁le hC₁) hB₁le
    (tsum_nonneg fun p => mul_nonneg (mul_nonneg (by norm_num) (ne_totWeight_nonneg 2 p))
      (sq_nonneg _)) (by positivity))
  have k2 := le2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hA₂le hC₂) hB₂le
    (tsum_nonneg fun p => by rw [ne_totWeight_zero]; positivity) (by positivity))
  refine (add_le_add k1 k2).trans (le_of_eq ?_)
  ring

/-- The tagged-orbital remainder and absolute convergence of its current pairing, before exchange reduction. -/
theorem paper_aux_tagged_rgD_split (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) {K : ℝ}
    (hK : 0 ≤ K) :
    ∃ C ≥ 0, ∀ (M : ℝ) (W : Fn D) (Ψ : Wf N D), 0 ≤ M → IsReal W →
      MemHs 2 W → MemHsN 2 Ψ →
      Summable (fun q => (((1 + rgB M q ^ 2) : ℝ) : ℂ) * W q * (Complex.I * divCurrent Ψ (-q) / N)) ∧
      |rgTaggedD Vee K M W Ψ - N * (nxA11 N M W (divCurrent Ψ)).im|
        ≤ C * √(normHsSq 2 W) * (√(∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2) * √(rgEbar M Ψ)
          + rgEbar M Ψ) := by
  obtain ⟨C₁, hC₁, hA⟩ := rg_A12_bound (N := N) hD hK
  obtain ⟨Cv, hCv, hv⟩ := ne_veeAct_bound (N := N) hVee
  obtain ⟨Cc, hCc, hc⟩ := paper_aux_comm_bound (N := N) hD
  refine ⟨N * (C₁ + 2 * (√Cv * √Cc)), by positivity,
    fun M W Ψ hM hWr hW hΨ => ?_⟩
  rw [rg_tagged_D_eq hD hVee K M hWr hW hΨ]
  set X := ∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2 with hXdef
  obtain ⟨hT, hT'⟩ := rg_T_summable hD hK M hW hΨ
  obtain ⟨s12, b12⟩ := hA M W Ψ hM hW (ne_memHsN_one hΨ).1
  simp_rw [rg_two_im_eq hWr hT hT']
  set G₁₂ := fun x : (Fin N → Mom D) × Mom D => (rgXi K M x.1 x.2 : ℂ)
      * (conj (Ψ x.1) * (W x.2 * Ψ (Function.update x.1 0 (x.1 0 - x.2))))
  set G₁₁ := fun x : (Fin N → Mom D) × Mom D =>
    (((1 + rgB M x.2 ^ 2) : ℝ) : ℂ) * W x.2 * (((kSq (x.1 0) - kSq (x.1 0 - x.2) : ℝ) : ℂ)
      * (conj (Ψ x.1) * Ψ (Function.update x.1 0 (x.1 0 - x.2))))
  have hsplit : ∀ x : (Fin N → Mom D) × Mom D,
      ((rgF K M x.1 - rgF K M (Function.update x.1 0 (x.1 0 - x.2)) : ℝ) : ℂ)
        * (conj (Ψ x.1) * (W x.2 * Ψ (Function.update x.1 0 (x.1 0 - x.2))))
        = G₁₁ x + G₁₂ x := by
    intro x
    simp only [G₁₁, G₁₂]
    rw [rgF_sub]
    push_cast
    ring
  have sG : Summable fun x : (Fin N → Mom D) × Mom D =>
      ((rgF K M x.1 - rgF K M (Function.update x.1 0 (x.1 0 - x.2)) : ℝ) : ℂ)
        * (conj (Ψ x.1) * (W x.2 * Ψ (Function.update x.1 0 (x.1 0 - x.2)))) :=
    (hT.sub hT').congr fun x => by push_cast; ring
  have s11 : Summable G₁₁ := (sG.sub s12).congr fun x => by rw [hsplit]; ring
  have hrow : ∀ q, ∑' p, G₁₁ (p, q)
      = (((1 + rgB M q ^ 2) : ℝ) : ℂ) * W q * (Complex.I * divCurrent Ψ (-q) / N) := by
    intro q
    simp only [G₁₁]
    rw [tsum_mul_left, (rg_divCurrent_eq hΨ q).2]
  let e := Equiv.prodComm (Mom D) (Fin N → Mom D)
  have s11' : Summable (G₁₁ ∘ e) := e.summable_iff.mpr s11
  refine ⟨s11'.prod.congr hrow, ?_⟩
  have hsum11 : ∑' x, G₁₁ x = nxA11 N M W (divCurrent Ψ) := by
    rw [← e.tsum_eq]
    exact s11'.tsum_prod.trans (tsum_congr fun q => hrow q)
  rw [tsum_congr hsplit, s11.tsum_add s12, hsum11]
  set bΨ := rgMul (rgB M) Ψ
  have hbΨ : MemHsN 2 bΨ := rg_memHsN_rgMul_b 2 M hΨ
  obtain ⟨hvm, hvle⟩ := hv bΨ (ne_memHsN_one hbΨ).1
  obtain ⟨hcm, hcle⟩ := hc M W Ψ hW hΨ.memL2N (ne_totWeight_two_summable hΨ).1
  set E := rgEbar M Ψ
  set nW := normHsSq 2 W
  have hnW0 : 0 ≤ nW := tsum_nonneg fun m => mul_nonneg (by have := kSq_nonneg m; positivity)
    (sq_nonneg _)
  have hb1 : normHsSqN 1 bΨ ≤ E := le_add_of_nonneg_left (ne_normHsSqN_nonneg 1 Ψ)
  have hA2 : |(innerN (veeAct Vee bΨ) (rgComm M W Ψ)).im|
      ≤ (√Cv * √Cc) * (√nW * (√(X) * √E)) := by
    refine (Complex.abs_im_le_norm _).trans ((ne_norm_inner_le hvm hcm).trans ?_)
    have e1 : √(normL2SqN (veeAct Vee bΨ)) ≤ √Cv * √E := by
      rw [← Real.sqrt_mul hCv]
      exact Real.sqrt_le_sqrt (hvle.trans (mul_le_mul_of_nonneg_left hb1 hCv))
    have e2 : √(normL2SqN (rgComm M W Ψ)) ≤ √Cc * (√nW * √(X)) := by
      rw [← Real.sqrt_mul hnW0, ← Real.sqrt_mul hCc, ← mul_assoc]
      exact Real.sqrt_le_sqrt hcle
    calc _ ≤ (√Cv * √E) * (√Cc * (√nW * √(X))) :=
          mul_le_mul e1 e2 (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have h12 : |(∑' x, G₁₂ x).im| ≤ C₁ * √nW * E :=
    (Complex.abs_im_le_norm _).trans b12
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have key : (N : ℝ) * ((nxA11 N M W (divCurrent Ψ) + ∑' x, G₁₂ x).im
      + 2 * (innerN (veeAct Vee bΨ) (rgComm M W Ψ)).im) - N * (nxA11 N M W (divCurrent Ψ)).im
      = N * ((∑' x, G₁₂ x).im + 2 * (innerN (veeAct Vee bΨ) (rgComm M W Ψ)).im) := by
    rw [Complex.add_im]; ring
  rw [key, abs_mul, abs_of_nonneg hN0]
  have hE0 : 0 ≤ E := rg_rgEbar_nonneg M Ψ
  have hsum := (abs_add_le _ _).trans (add_le_add h12 (by rw [abs_mul, abs_two]; linarith [hA2] :
    |2 * (innerN (veeAct Vee bΨ) (rgComm M W Ψ)).im|
      ≤ 2 * ((√Cv * √Cc) * (√nW * (√(X) * √E)))))
  calc (N : ℝ) * |(∑' x, G₁₂ x).im + 2 * (innerN (veeAct Vee bΨ) (rgComm M W Ψ)).im|
      ≤ N * (C₁ * √nW * E + 2 * ((√Cv * √Cc) * (√nW * (√(X) * √E)))) :=
        mul_le_mul_of_nonneg_left hsum hN0
    _ ≤ N * (C₁ + 2 * (√Cv * √Cc)) * √nW * (√(X) * √E + E) := by
        have : 0 ≤ (N : ℝ) * C₁ * √nW * (√(X) * √E) := by positivity
        have : 0 ≤ (N : ℝ) * (2 * (√Cv * √Cc)) * √nW * E := by positivity
        nlinarith

/-- `nx_rgD_split` with the commutator bound `paper_aux_comm_bound`:
`|D - N Im A₁₁| ≤ C ‖W‖_{H²} (‖⟨𝒫⟩²Ψ‖₂ Ē^{1/2} + Ē)`, uniformly in `M ≥ 0` (same proof). -/
theorem paper_aux_rgD_split (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) {K : ℝ}
    (hK : 0 ≤ K) :
    ∃ C ≥ 0, ∀ (M : ℝ) (W : Fn D) (Ψ : Wf N D) (fermionic : Bool), 0 ≤ M → IsReal W →
      MemHs 2 W → MemHsN 2 Ψ → IsSymm fermionic Ψ →
      |rgD Vee K M W Ψ - N * (nxA11 N M W (divCurrent Ψ)).im|
        ≤ C * √(normHsSq 2 W) * (√(∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2) * √(rgEbar M Ψ)
          + rgEbar M Ψ) := by
  obtain ⟨C,hC,h⟩ := paper_aux_tagged_rgD_split (N := N) hD hVee hK
  refine ⟨C,hC,fun M W Ψ fermi hM hr hw hx hs => ?_⟩
  rw [rg_D_eq hD hVee K M hr hw hx hs, ← rg_tagged_D_eq hD hVee K M hr hw hx]
  exact (h M W Ψ hM hr hw hx).2

/-- The current term of `nx_rgD_split` is the pairing `∫ V (1 + |∇|⁴_M) ∇·j` of Lemma 3.8, for
real `V` (machine-checked first in `tddft_vrep/reviews/21d_statements/check_current_term.lean`). -/
theorem paper_aux_current_eq (M : ℝ) {V : Fn D} (dv : Fn D) (hV : IsReal V) :
    (N : ℝ) * (nxA11 N M V dv).im
      = (∑' q, conj (V q) * ((1 + rgB M q ^ 2 : ℝ) : ℂ) * dv q).re := by
  have hb : ∀ q : Mom D, rgB M (-q) = rgB M q := fun q => by simp [rgB, kSq_neg]
  unfold nxA11
  have h1 : (∑' q, (((1 + rgB M q ^ 2) : ℝ) : ℂ) * V q * (Complex.I * dv (-q) / N))
      = (Complex.I / N) * ∑' q, (((1 + rgB M q ^ 2) : ℝ) : ℂ) * V q * dv (-q) := by
    rw [← tsum_mul_left]
    congr 1; funext q; ring
  have h2 : (∑' q, (((1 + rgB M q ^ 2) : ℝ) : ℂ) * V q * dv (-q))
      = ∑' q, conj (V q) * ((1 + rgB M q ^ 2 : ℝ) : ℂ) * dv q := by
    rw [← (Equiv.neg (Mom D)).tsum_eq]
    congr 1; funext q
    simp only [Equiv.neg_apply, neg_neg, hb, hV q]
    ring
  rw [h1, h2]
  set z := ∑' q, conj (V q) * ((1 + rgB M q ^ 2 : ℝ) : ℂ) * dv q
  have h3 : Complex.I / (N : ℂ) * z = ((1 / (N : ℝ) : ℝ) : ℂ) * (Complex.I * z) := by
    push_cast; field_simp
  rw [h3, Complex.im_ofReal_mul, Complex.mul_im, Complex.I_re, Complex.I_im]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  field_simp
  ring

/-- `⟨(H₀ + K)Φ, Y⟩ = ⟨H₀Φ, Y⟩ + K ⟨Φ, Y⟩` for `Φ ∈ H²`, `Y ∈ L²`. -/
theorem paper_aux_inner_hamK {Vee : Fn D} (hVee : VeeAssumption Vee) (K : ℝ) {Φ Y : Wf N D}
    (hΦ : MemHsN 2 Φ) (hY : MemL2N Y) :
    innerN (hamK Vee K Φ) Y = innerN (hamK Vee 0 Φ) Y + K * innerN Φ Y := by
  obtain ⟨_, -, hH⟩ := rg_hamK_bound (N := N) hVee 0
  have h0 : hamK Vee K Φ = hamK Vee 0 Φ + (K : ℂ) • Φ := by simp [hamK]
  have hs2 : Summable fun p => conj (((K : ℂ) • Φ) p) * Y p :=
    ((ne_summable_inner hΦ.memL2N hY).mul_left (K : ℂ)).congr fun p => by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]; ring
  rw [h0, ne_inner_add_left (ne_summable_inner (hH Φ hΦ).1 hY) hs2, ne_inner_smul_left,
    Complex.conj_ofReal]

/-- `rgD` is affine in the shift `K`. -/
theorem paper_aux_rgD_affine (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) (K M : ℝ)
    {W : Fn D} (hW : MemHs 2 W) {Ψ : Wf N D} (hΨ : MemHsN 2 Ψ) :
    rgD Vee K M W Ψ = rgD Vee 0 M W Ψ + K * (rgD Vee 1 M W Ψ - rgD Vee 0 M W Ψ) := by
  have hY := rg_potAct_memL2N hD hW hΨ
  have hbY := rg_memL2N_rgMul_b M hY
  have hb := rg_memHsN_rgMul_b 2 M hΨ
  simp only [rgD, paper_aux_inner_hamK hVee K hΨ hY, paper_aux_inner_hamK hVee K hb hbY,
    paper_aux_inner_hamK hVee 1 hΨ hY, paper_aux_inner_hamK hVee 1 hb hbY, Complex.add_im,
    Complex.im_ofReal_mul, Complex.ofReal_one, one_mul]
  ring

omit [NeZero N] in
/-- `Ē ≤ ‖⟨|𝒫|_M⟩² Ψ‖²_{H¹}`. -/
theorem paper_aux_rgEbar_le (M : ℝ) {Ψ : Wf N D} (hΨ : MemHsN 1 Ψ) :
    rgEbar M Ψ ≤ normHsSqN 1 (rgMul (fun P => 1 + rgB M P) Ψ) := by
  have hb := rg_memHsN_rgMul_b 1 M hΨ
  have hbig := (rg_rgMul_weighted (g := fun P => 1 + rgB M P) (G := 1 + M ^ 2)
    (fun P => by
      rw [abs_of_nonneg (by have := rgB_nonneg M P; linarith)]
      linarith [rgB_le_sq M P])
    (fun p => by have := kSqN_nonneg p; positivity) hΨ).1
  unfold rgEbar normHsSqN
  rw [← Summable.tsum_add hΨ hb]
  refine Summable.tsum_le_tsum (fun p => ?_) (hΨ.add hb) hbig
  have hb0 := rgB_nonneg M (totalMom p)
  have hw : 0 ≤ 1 + kSqN p ^ 1 := by have := kSqN_nonneg p; positivity
  simp only [rgMul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hb0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + rgB M (totalMom p)), mul_pow]
  nlinarith [mul_nonneg hw (mul_nonneg hb0 (sq_nonneg ‖Ψ p‖)), sq_nonneg ‖Ψ p‖]

omit [NeZero N] in
/-- `‖⟨𝒫⟩² Ψ‖²₂ = ∑ ⟨P⟩⁴ |Ψ̂|²`. -/
theorem paper_aux_bracketP_eq (Ψ : Wf N D) :
    normL2SqN (rgMul (fun P => 1 + kSq P) Ψ) = ∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2 := by
  unfold normL2SqN
  refine tsum_congr fun p => ?_
  rw [rg_totWeight_two_eq, rgMul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (bracket_pos _).le, mul_pow]

/-- **Lemma 3.8 (paper l.851–866), literal form for `Ψ ∈ H²`.** Let `V_ee` satisfy Assumption 2.1
and write `|p|_M = min(|p|, M)` for `M > 0`. Then, for any real-valued `V ∈ H²` and any symmetric
or antisymmetric `Ψ ∈ H²`, uniformly in `M`,
`|2 Im⟨Ψ, H₀ 𝒱Ψ⟩ + 2 Im⟨|𝒫|²_M Ψ, H₀ |𝒫|²_M 𝒱Ψ⟩ - ∫ V (1 + |∇|⁴_M) ∇·j_Ψ|
  ≤ C ‖V‖_{H²} (‖⟨|𝒫|_M⟩² Ψ‖²_{H¹} + ‖⟨𝒫⟩² Ψ‖²₂)`.

Encoding: the first two terms are `rgD Vee K M V Ψ`
`= 2 Im⟨(H₀ + K)Ψ, 𝒱Ψ⟩ + 2 Im⟨(H₀ + K) bΨ, b 𝒱Ψ⟩`, `b = |𝒫|²_M` (`rgB M`, a function of the total
momentum), with `H₀` moved to the left by symmetry (equal for `Ψ ∈ H²`, where both sides are
defined). `H₀ + K` (`hamK`) is the paper's `H₀` for the constant shift `K` that Assumption 2.1
allows ("shift `V_ee` by a constant" so that `H₀ ≥ 1`); the Lean `VeeAssumption` does not shift, so
the statement holds for every `K : ℝ` (with `C` depending on `K`), which covers the paper's shift.
The current term `∫_Λ V (1 + |∇|⁴_M) ∇·j_Ψ` is, by Parseval on `Λ = [0,1)^D`,
`∑_q conj(V̂(q)) (1 + |q|⁴_M) (∇·j_Ψ)^(q)` with `|q|⁴_M = (rgB M q)²` and `(∇·j_Ψ)^ = divCurrent Ψ`
(D29(iii)); the integral is real (`V` and `∇·j_Ψ` are real), and the sum is typed as a real number
by its real part. Error term: `⟨|𝒫|_M⟩² = 1 + |𝒫|²_M` and `⟨𝒫⟩² = 1 + |𝒫|²` are multipliers in
the total momentum (`rgMul`); the norms are the squared coefficient norms.

Differences from the paper: `Ψ ∈ H²` is assumed (the paper allows any `Ψ ∈ L²_a`, with a possibly
infinite right side): `rgD` is built from `(H₀ + K)Ψ`, a junk value for `Ψ ∉ H²`, and removing
the hypothesis is estimates item 3b (+400–550 lines, out of scope). Both statistics are allowed
(`IsSymm fermionic Ψ`; the paper's `L²_a` is a simplification, D33/Q4). (statement pending
approval) -/
theorem paper_lemma_3_8 (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) (K : ℝ) :
    ∃ C ≥ 0, ∀ (M : ℝ) (V : Fn D) (Ψ : Wf N D) (fermionic : Bool), 0 < M → IsReal V →
      MemHs 2 V → MemHsN 2 Ψ → IsSymm fermionic Ψ →
      |rgD Vee K M V Ψ
          - (∑' q, conj (V q) * ((1 + rgB M q ^ 2 : ℝ) : ℂ) * divCurrent Ψ q).re|
        ≤ C * √(normHsSq 2 V) * (normHsSqN 1 (rgMul (fun P => 1 + rgB M P) Ψ)
          + normL2SqN (rgMul (fun P => 1 + kSq P) Ψ)) := by
  obtain ⟨C₀, hC₀, h0⟩ := paper_aux_rgD_split (N := N) hD hVee le_rfl
  obtain ⟨C₁, hC₁, h1⟩ := paper_aux_rgD_split (N := N) hD hVee zero_le_one
  refine ⟨2 * (|1 - K| * C₀ + |K| * C₁), by positivity,
    fun M V Ψ fermionic hM hVr hV hΨ hsym => ?_⟩
  have e0 := h0 M V Ψ fermionic hM.le hVr hV hΨ hsym
  have e1 := h1 M V Ψ fermionic hM.le hVr hV hΨ hsym
  rw [paper_aux_current_eq M (divCurrent Ψ) hVr] at e0 e1
  rw [paper_aux_rgD_affine hD hVee K M hV hΨ, paper_aux_bracketP_eq]
  set J := (∑' q, conj (V q) * ((1 + rgB M q ^ 2 : ℝ) : ℂ) * divCurrent Ψ q).re
  set X := ∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2
  set E := rgEbar M Ψ
  set E₁ := normHsSqN 1 (rgMul (fun P => 1 + rgB M P) Ψ)
  set w := √(normHsSq 2 V)
  have hX : 0 ≤ X := tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 2 p) (sq_nonneg _)
  have hE : 0 ≤ E := rg_rgEbar_nonneg M Ψ
  have hEE : E ≤ E₁ := paper_aux_rgEbar_le M (ne_memHsN_one hΨ).1
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hamgm : √X * √E + E ≤ 2 * (X + E₁) := by
    have h := sq_nonneg (√X - √E)
    have := Real.sq_sqrt hX
    have := Real.sq_sqrt hE
    nlinarith
  have hsplit : rgD Vee 0 M V Ψ + K * (rgD Vee 1 M V Ψ - rgD Vee 0 M V Ψ) - J
      = (1 - K) * (rgD Vee 0 M V Ψ - J) + K * (rgD Vee 1 M V Ψ - J) := by ring
  rw [hsplit]
  have hq : 0 ≤ w * (√X * √E + E) := by positivity
  calc |(1 - K) * (rgD Vee 0 M V Ψ - J) + K * (rgD Vee 1 M V Ψ - J)|
      ≤ |1 - K| * (C₀ * w * (√X * √E + E)) + |K| * (C₁ * w * (√X * √E + E)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left e0 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left e1 (abs_nonneg _))
    _ = (|1 - K| * C₀ + |K| * C₁) * (w * (√X * √E + E)) := by ring
    _ ≤ (|1 - K| * C₀ + |K| * C₁) * (w * (2 * (X + E₁))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hamgm hw) (by positivity)
    _ = 2 * (|1 - K| * C₀ + |K| * C₁) * w * (E₁ + X) := by ring

end Energy

end DFT.Continuum.Torus.TimeDependent.Density
