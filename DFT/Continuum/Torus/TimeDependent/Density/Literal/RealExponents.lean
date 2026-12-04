/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Literal.Differences
import ForMathlib.Analysis.Fourier.TorusSobolevRealExp

/-!
# Section 3 of arXiv:2611.22942 in the paper's literal form, part 3

Lemma 3.2, case `s = 0`, on all of `L^{2,⊥}` in reading B (D33(a)):
`K_{ρ(t)} : L^{2,⊥} → H^{-2,⊥}` is a bounded bijection and `‖K_{ρ(t)}^{-1}(1-Δ)‖_{op,0} ≤ C`;
  and the `s = 0` difference bound on all of `L^{2,⊥}`. The paper defines `H^s` only for `s ≥ 0`
  (l.328); `H^{-2}` is read as the standard negative Sobolev space, the dual of `H²`, encoded by
  the Bessel weight `⟨k⟩^{-4} = (1 + |k|²)^{-2}` (`MemHsB (-2)`, `normHsBSq (-2)`). The extension
  of `K_ρ` from `H^{2,⊥}` to `L^{2,⊥}` is the same coefficient formula `kAct` (its series converges
  absolutely for `V ∈ L²`, which the statement records), so no separate extension object is
  introduced.

All statements here are *pending approval* (repository rule `docs/AGENTS.md` §4); the statements
were reviewed in step 22 (0 blocker, 0 major; readings adopted, D37).

On `L²`, `|K_ρ V(k)| ≤ ⟨k⟩² ∑_q g(k - q) |V̂(q)|` with `g = 2 (1 + |k|²) |ρ̂| ∈ ℓ¹`, so Young's
inequality gives `K_ρ : L² → H^{-2}` (`paper_aux_kAct_L2`); `paper_lemma_3_2_b` on finite
truncations and a density argument give `‖V‖₂² ≤ C ‖K_ρ V‖²_{H^{-2}}` on `L^{2,⊥}`
(`paper_aux_kAct_L2_estimate`), hence injectivity and the operator bound; surjectivity by solving
with truncated data (`paper_lemma_3_2_a`) and passing to the limit (the solutions are Cauchy in
`L²`). The difference bound follows from `paper_lemma_3_2_c_zero` on truncations.

## Main statements

* `paper_lemma_3_2_b_full`: `K_{ρ(t)} : L^{2,⊥} → H^{-2,⊥}` bounded and bijective, and the `s = 0`
  bound `‖K_{ρ(t)}^{-1}(1-Δ)F‖₂ ≤ C ‖F‖₂` for every `F ∈ L^{2,⊥}`.
* `paper_lemma_3_2_c_zero_full`: the `s = 0` difference bound for every `F ∈ L^{2,⊥}`.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## Lemma 3.2, case `s = 0`, on all of `L^{2,⊥}` (B5) -/

/-- `‖a + b‖² ≤ 2‖a‖² + 2‖b‖²`, summed with weights. -/
theorem paper_aux_tsum_add_sq_le {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {a b : ι → ℂ}
    (ha : Summable fun i => w i * ‖a i‖ ^ 2) (hb : Summable fun i => w i * ‖b i‖ ^ 2) :
    ∑' i, w i * ‖(a + b) i‖ ^ 2 ≤ 2 * ∑' i, w i * ‖a i‖ ^ 2 + 2 * ∑' i, w i * ‖b i‖ ^ 2 := by
  have hS := summable_weighted_add hw ha hb
  rw [← tsum_mul_left, ← tsum_mul_left, ← (ha.mul_left 2).tsum_add (hb.mul_left 2)]
  refine Summable.tsum_le_tsum (fun i => ?_) hS ((ha.mul_left 2).add (hb.mul_left 2))
  have h1 := norm_add_le (a i) (b i)
  have h : ‖a i + b i‖ ^ 2 ≤ 2 * ‖a i‖ ^ 2 + 2 * ‖b i‖ ^ 2 := by
    nlinarith [norm_nonneg (a i + b i), norm_nonneg (a i), norm_nonneg (b i),
      sq_nonneg (‖a i‖ - ‖b i‖)]
  have := mul_le_mul_of_nonneg_left h (hw i)
  simp only [Pi.add_apply]
  linarith

/-- `‖a - b‖² ≤ 2‖a‖² + 2‖b‖²`, summed with weights. -/
theorem paper_aux_tsum_sub_sq_le {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {a b : ι → ℂ}
    (ha : Summable fun i => w i * ‖a i‖ ^ 2) (hb : Summable fun i => w i * ‖b i‖ ^ 2) :
    ∑' i, w i * ‖(a - b) i‖ ^ 2 ≤ 2 * ∑' i, w i * ‖a i‖ ^ 2 + 2 * ∑' i, w i * ‖b i‖ ^ 2 := by
  have hb' : Summable fun i => w i * ‖(-b) i‖ ^ 2 := hb.congr fun i => by simp
  have h := paper_aux_tsum_add_sq_le hw ha hb'
  rw [sub_eq_add_neg]
  refine h.trans_eq ?_
  congr 2
  exact tsum_congr fun i => by simp

/-- `MemL2` is closed under subtraction. -/
theorem paper_aux_memL2_sub {f g : Fn D} (hf : MemL2 f) (hg : MemL2 g) : MemL2 (f - g) :=
  qb_memL2_sub hf hg

/-- `MemL2` is closed under addition. -/
theorem paper_aux_memL2_add {f g : Fn D} (hf : MemL2 f) (hg : MemL2 g) : MemL2 (f + g) :=
  qb_memL2_add hf hg

/-- `‖f(m)‖ ≤ ‖f‖₂`. -/
theorem paper_aux_norm_le_sqrt {f : Fn D} (hf : MemL2 f) (m : Mom D) :
    ‖f m‖ ≤ √(normL2Sq f) := by
  have h := Real.abs_le_sqrt (hf.le_tsum m fun _ _ => sq_nonneg _)
  rwa [abs_norm] at h

/-- `‖f + g‖₂² ≤ 2‖f‖₂² + 2‖g‖₂²`. -/
theorem paper_aux_normL2Sq_add_le {f g : Fn D} (hf : MemL2 f) (hg : MemL2 g) :
    normL2Sq (f + g) ≤ 2 * normL2Sq f + 2 * normL2Sq g := by
  have h := paper_aux_tsum_add_sq_le (w := fun _ : Mom D => (1 : ℝ)) (fun _ => zero_le_one)
    (a := f) (b := g) (Summable.congr hf fun i => (one_mul _).symm)
    (Summable.congr hg fun i => (one_mul _).symm)
  simpa [normL2Sq] using h

/-- `‖f - g‖₂² ≤ 2‖f‖₂² + 2‖g‖₂²`. -/
theorem paper_aux_normL2Sq_sub_le {f g : Fn D} (hf : MemL2 f) (hg : MemL2 g) :
    normL2Sq (f - g) ≤ 2 * normL2Sq f + 2 * normL2Sq g :=
  nx_normL2Sq_sub_le2 hf hg

/-- `0 ≤ ‖f‖₂²`. -/
theorem paper_aux_normL2Sq_nonneg (f : Fn D) : 0 ≤ normL2Sq f :=
  nx_normL2Sq_nonneg f

/-- `‖f‖₂ = 0` forces `f = 0`. -/
theorem paper_aux_eq_zero_of_normL2Sq {f : Fn D} (hf : MemL2 f) (h : normL2Sq f ≤ 0) : f = 0 := by
  funext m
  have h1 := paper_aux_norm_le_sqrt hf m
  have h2 : √(normL2Sq f) = 0 := by
    rw [Real.sqrt_eq_zero']; exact h
  rw [h2] at h1
  exact norm_le_zero_iff.mp h1

/-- `|k · q| ≤ (1 + |k|²) · 2 (1 + |k - q|²)`. -/
theorem paper_aux_kDot_le (m q : Mom D) :
    ‖(kDot m q : ℂ)‖ ≤ (1 + kSq m) * (2 * (1 + kSq (m - q))) := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 := paper_aux_abs_kDot_le q m
  have hsym : kDot q m = kDot m q := by
    unfold kDot; congr 1; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hneg : kSq (q - m) = kSq (m - q) := by rw [← kSq_neg, neg_sub]
  rw [hsym, hneg] at h1
  have hs := Real.sqrt_nonneg (kSq (m - q))
  have hsq := Real.sq_sqrt (kSq_nonneg (m - q))
  have h2 : 1 + √(kSq (m - q)) ≤ 2 * (1 + kSq (m - q)) := by nlinarith
  have hb := bracket_pos m
  calc |kDot m q| ≤ (1 + √(kSq (m - q))) * (1 + kSq m) := h1
    _ ≤ 2 * (1 + kSq (m - q)) * (1 + kSq m) := by gcongr
    _ = _ := by ring

/-- `K_ρ` on `L²`: the series converges absolutely, `|K_ρ V(k)| ≤ ⟨k⟩² ‖g‖₁ ‖V‖₂`, and
`K_ρ V ∈ H^{-2}` with `‖K_ρ V‖_{H^{-2}} ≤ ‖g‖₁ ‖V‖₂`, `g = 2 (1 + |k|²) |ρ̂|`. -/
theorem paper_aux_kAct_L2 {ρ V : Fn D} (hρ : Summable fun x => (1 + kSq x) * ‖ρ x‖)
    (hV : MemL2 V) :
    (∀ m, Summable fun q => ‖(kDot m q : ℂ) * ρ (m - q) * V q‖) ∧
    (∀ m, ‖kAct ρ V m‖ ≤ (1 + kSq m) * (2 * ∑' x, (1 + kSq x) * ‖ρ x‖) * √(normL2Sq V)) ∧
    MemHsB (-2) (kAct ρ V) ∧
    normHsBSq (-2) (kAct ρ V) ≤ (2 * ∑' x, (1 + kSq x) * ‖ρ x‖) ^ 2 * normL2Sq V := by
  set a : Mom D → ℝ := fun x => 2 * ((1 + kSq x) * ‖ρ x‖) with ha
  have ha0 : ∀ x, 0 ≤ a x := fun x => mul_nonneg zero_le_two
    (mul_nonneg (bracket_pos x).le (norm_nonneg _))
  have has : Summable a := hρ.mul_left 2
  have hsuma : ∑' x, a x = 2 * ∑' x, (1 + kSq x) * ‖ρ x‖ := tsum_mul_left
  have hVq : ∀ q, ‖V q‖ ≤ √(normL2Sq V) := paper_aux_norm_le_sqrt hV
  have hsh : ∀ m, Summable fun q => a (m - q) := fun m =>
    (Equiv.subLeft m).summable_iff.mpr has
  have htsh : ∀ m, ∑' q, a (m - q) = ∑' x, a x := fun m => (Equiv.subLeft m).tsum_eq a
  have hterm : ∀ m q, ‖(kDot m q : ℂ) * ρ (m - q) * V q‖
      ≤ (1 + kSq m) * (a (m - q) * ‖V q‖) := by
    intro m q
    rw [norm_mul, norm_mul]
    have := paper_aux_kDot_le m q
    calc ‖(kDot m q : ℂ)‖ * ‖ρ (m - q)‖ * ‖V q‖
        ≤ (1 + kSq m) * (2 * (1 + kSq (m - q))) * ‖ρ (m - q)‖ * ‖V q‖ := by gcongr
      _ = _ := by rw [ha]; ring
  have hcv : ∀ m, Summable fun q => a (m - q) * ‖V q‖ := fun m =>
    Summable.of_nonneg_of_le (fun q => mul_nonneg (ha0 _) (norm_nonneg _))
      (fun q => mul_le_mul_of_nonneg_left (hVq q) (ha0 _)) ((hsh m).mul_right _)
  have habs : ∀ m, Summable fun q => ‖(kDot m q : ℂ) * ρ (m - q) * V q‖ := fun m =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hterm m) ((hcv m).mul_left _)
  have hpt : ∀ m, ‖kAct ρ V m‖ ≤ (1 + kSq m) * ∑' q, a (m - q) * ‖V q‖ := fun m => by
    change ‖∑' q, (kDot m q : ℂ) * ρ (m - q) * V q‖ ≤ _
    rw [← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm (habs m)).trans
      (Summable.tsum_le_tsum (hterm m) (habs m) ((hcv m).mul_left _))
  have hconv_le : ∀ m, ∑' q, a (m - q) * ‖V q‖ ≤ (∑' x, a x) * √(normL2Sq V) := fun m => by
    rw [← htsh m, ← tsum_mul_right]
    exact Summable.tsum_le_tsum (fun q => mul_le_mul_of_nonneg_left (hVq q) (ha0 _)) (hcv m)
      ((hsh m).mul_right _)
  refine ⟨habs, fun m => ?_, ?_⟩
  · rw [← hsuma, mul_assoc]
    exact (hpt m).trans (mul_le_mul_of_nonneg_left (hconv_le m) (bracket_pos m).le)
  -- Young's inequality through `ke_young`
  have haC : Summable (fun x => ((a x : ℝ) : ℂ)) := Complex.summable_ofReal.mpr has
  have hVC : MemL2 (fun q => ((‖V q‖ : ℝ) : ℂ)) := by
    unfold MemL2
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_norm] using
      (show Summable fun m => ‖V m‖ ^ 2 from hV)
  obtain ⟨hY, hYle⟩ := ke_young haC hVC
  have hkc : ∀ m, ‖keConv (fun x => ((a x : ℝ) : ℂ)) (fun q => ((‖V q‖ : ℝ) : ℂ)) m‖
      = ∑' q, a (m - q) * ‖V q‖ := by
    intro m
    have e1 : keConv (fun x => ((a x : ℝ) : ℂ)) (fun q => ((‖V q‖ : ℝ) : ℂ)) m
        = ((∑' q, a q * ‖V (m - q)‖ : ℝ) : ℂ) := by
      simp only [keConv]; rw [Complex.ofReal_tsum]; push_cast; rfl
    have e2 : ∑' q, a q * ‖V (m - q)‖ = ∑' q, a (m - q) * ‖V q‖ := by
      rw [← (Equiv.subLeft m).tsum_eq (fun q => a q * ‖V (m - q)‖)]
      simp only [Equiv.subLeft_apply, sub_sub_cancel]
    rw [e1, e2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (tsum_nonneg fun q => mul_nonneg (ha0 _) (norm_nonneg _))]
  have hw2 : ∀ m : Mom D, (1 + kSq m) ^ (-2 : ℝ) * ‖kAct ρ V m‖ ^ 2
      ≤ ‖keConv (fun x => ((a x : ℝ) : ℂ)) (fun q => ((‖V q‖ : ℝ) : ℂ)) m‖ ^ 2 := by
    intro m
    rw [hkc]
    have hb := bracket_pos m
    have e : (1 + kSq m) ^ (-2 : ℝ) = ((1 + kSq m) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hb.le, Real.rpow_two]
    rw [e, inv_mul_le_iff₀ (by positivity)]
    calc ‖kAct ρ V m‖ ^ 2 ≤ ((1 + kSq m) * ∑' q, a (m - q) * ‖V q‖) ^ 2 := by
          gcongr; exact hpt m
      _ = _ := by ring
  have hw0 : ∀ m : Mom D, 0 ≤ (1 + kSq m) ^ (-2 : ℝ) * ‖kAct ρ V m‖ ^ 2 := fun m =>
    mul_nonneg (Real.rpow_nonneg (bracket_pos m).le _) (sq_nonneg _)
  have hmem : MemHsB (-2) (kAct ρ V) := Summable.of_nonneg_of_le hw0 hw2 hY
  refine ⟨hmem, ?_⟩
  have hnC : ∑' x, ‖((a x : ℝ) : ℂ)‖ = ∑' x, a x :=
    tsum_congr fun x => by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha0 x)]
  have hnV : normL2Sq (fun q => ((‖V q‖ : ℝ) : ℂ)) = normL2Sq V := by
    unfold normL2Sq
    exact tsum_congr fun q => by rw [Complex.norm_real, Real.norm_eq_abs, abs_norm]
  rw [hnC, hnV, hsuma] at hYle
  exact (Summable.tsum_le_tsum hw2 hmem hY).trans hYle

/-- `K_ρ` is additive on `L²`. -/
theorem paper_aux_kAct_sub_L2 {ρ V W : Fn D} (hρ : Summable fun x => (1 + kSq x) * ‖ρ x‖)
    (hV : MemL2 V) (hW : MemL2 W) : kAct ρ (V - W) = kAct ρ V - kAct ρ W := by
  funext m
  have h1 := ((paper_aux_kAct_L2 hρ hV).1 m).of_norm
  have h2 := ((paper_aux_kAct_L2 hρ hW).1 m).of_norm
  simp only [kAct, Pi.sub_apply, mul_sub]
  rw [h1.tsum_sub h2]

/-- Division by `1 + |k|²`: `G = (1-Δ)F` with `‖F‖₂ = ‖G‖_{H^{-2}}`. -/
theorem paper_aux_divLap (G : Fn D) :
    (fun m => ((1 + kSq m : ℝ) : ℂ) * (G m / ((1 + kSq m : ℝ) : ℂ))) = G ∧
    (∀ m, ‖G m / ((1 + kSq m : ℝ) : ℂ)‖ ^ 2 = (1 + kSq m) ^ (-2 : ℝ) * ‖G m‖ ^ 2) := by
  refine ⟨funext fun m => mul_div_cancel₀ _ ?_, fun m => ?_⟩
  · exact_mod_cast (bracket_pos m).ne'
  · have hb := bracket_pos m
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb, div_pow,
      Real.rpow_neg hb.le, Real.rpow_two, div_eq_inv_mul]

/-- `‖(1-Δ)F‖_{H^{-2}} = ‖F‖₂`. -/
theorem paper_aux_oneSubLap_B (F : Fn D) :
    (∀ m, (1 + kSq m) ^ (-2 : ℝ) * ‖((1 + kSq m : ℝ) : ℂ) * F m‖ ^ 2 = ‖F m‖ ^ 2) := by
  intro m
  have hb := bracket_pos m
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb, mul_pow,
    Real.rpow_neg hb.le, Real.rpow_two, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Truncation to a finite set has a small `L²` tail for a suitable set. -/
theorem paper_aux_trunc_small {V : Fn D} (hV : MemL2 V) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (Mom D), normL2Sq (V - fun m => if m ∈ S then V m else 0) ≤ ε := by
  have hlim := hV.hasSum
  obtain ⟨S, hS⟩ := (hlim.eventually (lt_mem_nhds (sub_lt_self (∑' m, ‖V m‖ ^ 2) hε))).exists
  refine ⟨S, ?_⟩
  have hsplit : ∀ m, ‖V m‖ ^ 2 = ‖(V - fun m => if m ∈ S then V m else 0) m‖ ^ 2
      + (if m ∈ S then ‖V m‖ ^ 2 else 0) := fun m => by
    by_cases hm : m ∈ S <;> simp [hm]
  have hR : Summable fun m => ‖(V - fun m => if m ∈ S then V m else 0) m‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => by
      rw [hsplit m]; split_ifs <;> simp) hV
  have hF : Summable fun m : Mom D => if m ∈ S then ‖V m‖ ^ 2 else 0 :=
    summable_of_ne_finset_zero (s := S) (fun m hm => by simp [hm])
  have hFsum : ∑' m : Mom D, (if m ∈ S then ‖V m‖ ^ 2 else 0) = ∑ m ∈ S, ‖V m‖ ^ 2 := by
    rw [tsum_eq_sum (s := S) (fun m hm => by simp [hm])]
    exact Finset.sum_congr rfl (fun m hm => by simp [hm])
  have htot : ∑' m, ‖V m‖ ^ 2 = normL2Sq (V - fun m => if m ∈ S then V m else 0)
      + ∑ m ∈ S, ‖V m‖ ^ 2 := by
    rw [tsum_congr hsplit, hR.tsum_add hF, hFsum]
    rfl
  have hS' : ∑' m, ‖V m‖ ^ 2 - ε < ∑ m ∈ S, ‖V m‖ ^ 2 := hS
  linarith

/-- Finitely supported functions are in every `H^s`. -/
theorem paper_aux_trunc_memHs (V : Fn D) (S : Finset (Mom D)) (s : ℕ) :
    MemHs s (fun m => if m ∈ S then V m else 0) :=
  summable_of_ne_finset_zero (s := S) (fun m hm => by simp [hm])

/-- The `s = 0` estimate of Lemma 3.2 on all of `L^{2,⊥}`, in `H^{-2}` form:
`‖V‖₂² ≤ C ‖K_{ρ(t)} V‖²_{H^{-2}}` (from `paper_lemma_3_2_b` on truncations). -/
theorem paper_aux_kAct_L2_estimate (hD : D ≤ 3) {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}
    (hρ : InD ρ ρ' ρ'' T) (hreal : ∀ t ∈ Icc 0 T, IsReal (ρ t)) (hc : 0 < c)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x, c ≤ (pointValue (ρ t) x).re) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ V : Fn D, MemL2 V → V 0 = 0 →
      normL2Sq V ≤ C * normHsBSq (-2) (kAct (ρ t) V) := by
  obtain ⟨A, hA⟩ := paper_aux_uniform_l1 hD hρ
  obtain ⟨Cb, hCb, hb⟩ := paper_lemma_3_2_b hD hρ hreal hc hpos
  set A' := max A 0 with hA'def
  have hA'0 : 0 ≤ A' := le_max_right A 0
  refine ⟨4 * Cb ^ 2, by positivity, fun t ht V hV hV0 => ?_⟩
  have hρ1 := (hA t ht).1
  have hsumA : 2 * ∑' x, (1 + kSq x) * ‖ρ t x‖ ≤ 2 * A' := by
    have := (hA t ht).2; have := le_max_left A 0; linarith
  have hsum0 : 0 ≤ 2 * ∑' x, (1 + kSq x) * ‖ρ t x‖ := by
    have : 0 ≤ ∑' x, (1 + kSq x) * ‖ρ t x‖ :=
      tsum_nonneg fun x => mul_nonneg (bracket_pos x).le (norm_nonneg (ρ t x))
    linarith
  -- (i) mean-zero `H²` functions, by `paper_lemma_3_2_b` with `F = K W / (1 + |k|²)`
  have hfin : ∀ W : Fn D, MemHs 2 W → W 0 = 0 →
      normL2Sq W ≤ Cb ^ 2 * normHsBSq (-2) (kAct (ρ t) W) := by
    intro W hW hW0
    obtain ⟨hKL2, -⟩ := ke_kAct_bound hρ1 hW
    obtain ⟨hFG, hFn⟩ := paper_aux_divLap (kAct (ρ t) W)
    have hF2 : MemHs 2 (fun m => kAct (ρ t) W m / ((1 + kSq m : ℝ) : ℂ)) := by
      refine Summable.of_nonneg_of_le
        (fun m => mul_nonneg (zero_le_one.trans (one_le_weight 2 m)) (sq_nonneg _))
        (fun m => ?_) hKL2
      have hb := bracket_pos m
      rw [hFn m, Real.rpow_neg hb.le, Real.rpow_two, ← mul_assoc]
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      rw [mul_inv_le_iff₀ (by positivity), one_mul]
      nlinarith [kSq_nonneg m]
    have hF0 : (fun m => kAct (ρ t) W m / ((1 + kSq m : ℝ) : ℂ)) 0 = 0 := by
      simp [paper_aux_kAct_zero]
    have h := hb t ht _ W hF2 hF0 hW hW0 hFG.symm
    have h2 := paper_aux_sq_le_of_sqrt_le (paper_aux_normL2Sq_nonneg _)
      (paper_aux_normL2Sq_nonneg _) h
    refine h2.trans_eq ?_
    congr 1
    exact tsum_congr hFn
  -- (ii) density
  obtain ⟨-, -, hKV, -⟩ := paper_aux_kAct_L2 hρ1 hV
  set B := normHsBSq (-2) (kAct (ρ t) V)
  set K := 16 * Cb ^ 2 * A' ^ 2 + 2 with hK
  have hK0 : 0 < K := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨S, hS⟩ := paper_aux_trunc_small hV (div_pos hε hK0)
  set VS : Fn D := fun m => if m ∈ S then V m else 0 with hVSdef
  have hVS2 : MemHs 2 VS := paper_aux_trunc_memHs V S 2
  have hVS0 : VS 0 = 0 := by simp [hVSdef, hV0]
  have hR : MemL2 (V - VS) := paper_aux_memL2_sub hV hVS2.memL2
  have hVSeq : VS = V - (V - VS) := (sub_sub_cancel V VS).symm
  have hKVS : kAct (ρ t) VS = kAct (ρ t) V - kAct (ρ t) (V - VS) := by
    conv_lhs => rw [hVSeq]
    exact paper_aux_kAct_sub_L2 hρ1 hV hR
  obtain ⟨-, -, hKR, hKRb⟩ := paper_aux_kAct_L2 hρ1 hR
  have h1 := hfin VS hVS2 hVS0
  have h2 : normHsBSq (-2) (kAct (ρ t) VS) ≤ 2 * B + 2 * normHsBSq (-2) (kAct (ρ t) (V - VS)) := by
    rw [hKVS]
    exact paper_aux_tsum_sub_sq_le (fun m => Real.rpow_nonneg (bracket_pos m).le _) hKV hKR
  have h3 : normHsBSq (-2) (kAct (ρ t) (V - VS)) ≤ (2 * A') ^ 2 * normL2Sq (V - VS) :=
    hKRb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsum0 hsumA 2)
      (paper_aux_normL2Sq_nonneg _))
  have h4 : normL2Sq V ≤ 2 * normL2Sq VS + 2 * normL2Sq (V - VS) := by
    have := paper_aux_normL2Sq_add_le hVS2.memL2 hR
    rwa [add_sub_cancel] at this
  calc normL2Sq V ≤ 2 * normL2Sq VS + 2 * normL2Sq (V - VS) := h4
    _ ≤ 2 * (Cb ^ 2 * (2 * B + 2 * ((2 * A') ^ 2 * normL2Sq (V - VS))))
          + 2 * normL2Sq (V - VS) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (by linarith [h3])) (sq_nonneg _))
    _ = 4 * Cb ^ 2 * B + K * normL2Sq (V - VS) := by rw [hK]; ring
    _ ≤ 4 * Cb ^ 2 * B + K * (ε / K) := by gcongr
    _ = 4 * Cb ^ 2 * B + ε := by rw [mul_div_cancel₀ _ hK0.ne']

/-- `‖(1-Δ)F‖²_{H^{-2}} = ‖F‖₂²`. -/
theorem paper_aux_normHsBSq_oneSubLap (F : Fn D) :
    normHsBSq (-2) (fun m => ((1 + kSq m : ℝ) : ℂ) * F m) = normL2Sq F :=
  tsum_congr (paper_aux_oneSubLap_B F)

/-- **Lemma 3.2 (b) (paper l.598–607, case `s = 0`; proof l.617–625; labels ours), on all of
`L^{2,⊥}`.** Let `ρ ∈ 𝒟` be real-valued with `ρ ≥ c > 0`. Then, for every `t ∈ [0,T]`,
`K_{ρ(t)}` is invertible from `L^{2,⊥}` onto `H^{-2,⊥}` (reading B of D33(a)), and uniformly in
`t`, `‖K_{ρ(t)}^{-1}(1-Δ)‖_{op,0} ≤ C` (operator norm on `L^{2,⊥}`).

Encoding: `K_ρ` is `kAct` (also on `L²`, see the module docstring), mean zero is `f̂(0) = 0`,
`(1-Δ)` is the multiplier `1 + |k|²`, `H^{-2}` is `MemHsB (-2)` with
`‖G‖²_{H^{-2}} = ∑ (1 + |k|²)^{-2} |Ĝ|²` (the paper has no `H^s` for `s < 0`; reading: the dual
of `H²`). Conjuncts: (1) for `V ∈ L^{2,⊥}` the series of `K_{ρ(t)}V` converges absolutely at
every `k`, and `K_{ρ(t)}V ∈ H^{-2,⊥}`; (2) `K_{ρ(t)}` is bounded `L^{2,⊥} → H^{-2,⊥}`, uniformly
in `t`; (3) it is a bijection `L^{2,⊥} → H^{-2,⊥}`; (4) the paper's bound: whenever `F, V ∈ L^{2,⊥}`
and `K_{ρ(t)} V = (1-Δ) F` (by (3) such `V` exists and is unique, since `(1-Δ)F ∈ H^{-2,⊥}`),
`‖V‖₂ ≤ C ‖F‖₂`. Conjunct (4) implies `paper_lemma_3_2_b` (its hypotheses `F, V ∈ H²` are
stronger). The paper's `‖·‖_{H⁰} = √2 ‖·‖₂` (l.322–327) cancels in the operator norm. `ρ ≥ c` is
`IsReal (ρ t)` and `c ≤ Re ρ(t, x)` as in `paper_lemma_3_2_a`; the reality is used (through
`paper_lemma_3_2_b`, whose duality argument needs `K_ρ` symmetric). `D ≤ 3` is the paper's global
assumption. `C` depends on `ρ` (through `‖ρ‖_𝒟` and `c`, D33(c)) and `D`.
(statement pending approval) -/
theorem paper_lemma_3_2_b_full (hD : D ≤ 3) {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}
    (hρ : InD ρ ρ' ρ'' T) (hreal : ∀ t ∈ Icc 0 T, IsReal (ρ t)) (hc : 0 < c)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x, c ≤ (pointValue (ρ t) x).re) :
    (∀ t ∈ Icc 0 T, ∀ V : Fn D, MemL2 V → V 0 = 0 →
      (∀ m, Summable fun q => ‖(kDot m q : ℂ) * ρ t (m - q) * V q‖) ∧
      MemHsB (-2) (kAct (ρ t) V) ∧ kAct (ρ t) V 0 = 0) ∧
    (∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ V : Fn D, MemL2 V → V 0 = 0 →
      √(normHsBSq (-2) (kAct (ρ t) V)) ≤ C * √(normL2Sq V)) ∧
    (∀ t ∈ Icc 0 T, ∀ G : Fn D, MemHsB (-2) G → G 0 = 0 →
      ∃! V : Fn D, MemL2 V ∧ V 0 = 0 ∧ kAct (ρ t) V = G) ∧
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ F V : Fn D, MemL2 F → F 0 = 0 → MemL2 V → V 0 = 0 →
      kAct (ρ t) V = (fun m => ((1 + kSq m : ℝ) : ℂ) * F m) →
      √(normL2Sq V) ≤ C * √(normL2Sq F) := by
  obtain ⟨A, hA⟩ := paper_aux_uniform_l1 hD hρ
  obtain ⟨CE, hCE, hE⟩ := paper_aux_kAct_L2_estimate hD hρ hreal hc hpos
  have ha := paper_lemma_3_2_a hD hρ hreal hc hpos
  set A' := max A 0 with hA'def
  have hA'0 : 0 ≤ A' := le_max_right A 0
  have hsumA : ∀ t ∈ Icc 0 T, 2 * ∑' x, (1 + kSq x) * ‖ρ t x‖ ≤ 2 * A' := fun t ht => by
    have := (hA t ht).2; have := le_max_left A 0; linarith
  have hsum0 : ∀ t, 0 ≤ 2 * ∑' x, (1 + kSq x) * ‖ρ t x‖ := fun t => by
    have : 0 ≤ ∑' x, (1 + kSq x) * ‖ρ t x‖ :=
      tsum_nonneg fun x => mul_nonneg (bracket_pos x).le (norm_nonneg (ρ t x))
    linarith
  have hKb : ∀ t ∈ Icc 0 T, ∀ V, MemL2 V →
      normHsBSq (-2) (kAct (ρ t) V) ≤ (2 * A') ^ 2 * normL2Sq V := fun t ht V hV =>
    (paper_aux_kAct_L2 (hA t ht).1 hV).2.2.2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hsum0 t) (hsumA t ht) 2) (paper_aux_normL2Sq_nonneg V))
  -- uniqueness
  have hinj : ∀ t ∈ Icc 0 T, ∀ V W : Fn D, MemL2 V → V 0 = 0 → MemL2 W → W 0 = 0 →
      kAct (ρ t) V = kAct (ρ t) W → V = W := by
    intro t ht V W hV hV0 hW hW0 hK
    have hVW := paper_aux_memL2_sub hV hW
    have hK0 : kAct (ρ t) (V - W) = 0 := by
      rw [paper_aux_kAct_sub_L2 (hA t ht).1 hV hW, hK, sub_self]
    have h := hE t ht (V - W) hVW (by simp [hV0, hW0])
    have hz : normHsBSq (-2) (0 : Fn D) = 0 := by simp [normHsBSq]
    rw [hK0, hz, mul_zero] at h
    exact sub_eq_zero.mp (paper_aux_eq_zero_of_normL2Sq hVW h)
  refine ⟨fun t ht V hV _ => ?_, ⟨2 * A', by positivity, fun t ht V hV _ => ?_⟩,
    fun t ht G hG hG0 => ?_, ⟨√CE, Real.sqrt_nonneg _, fun t ht F V hF _ hV hV0 hK => ?_⟩⟩
  · obtain ⟨h1, -, h3, -⟩ := paper_aux_kAct_L2 (hA t ht).1 hV
    exact ⟨h1, h3, paper_aux_kAct_zero _ _⟩
  · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (paper_aux_normL2Sq_nonneg V)]
    exact hKb t ht V hV
  rotate_left
  · have h := hE t ht V hV hV0
    rw [hK, paper_aux_normHsBSq_oneSubLap] at h
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hCE, Real.sq_sqrt (paper_aux_normL2Sq_nonneg F)]
    exact h
  -- existence
  refine existsUnique_of_exists_of_unique ?_
    (fun V W hV hW => hinj t ht V W hV.1 hV.2.1 hW.1 hW.2.1 (hV.2.2.trans hW.2.2.symm))
  obtain ⟨hFG, hFn⟩ := paper_aux_divLap G
  set F : Fn D := fun m => G m / ((1 + kSq m : ℝ) : ℂ) with hFdef
  have hF : MemL2 F := Summable.congr hG fun m => (hFn m).symm
  have hF0 : F 0 = 0 := by simp [hFdef, hG0]
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hεdef
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hεmono : ∀ {N n : ℕ}, N ≤ n → ε n ≤ ε N := fun {N n} h => by
    simp only [hεdef]; gcongr
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose S hS using fun n : ℕ => paper_aux_trunc_small hF (hεpos n)
  set Ft : ℕ → Fn D := fun n m => if m ∈ S n then F m else 0 with hFtdef
  have hFt2 : ∀ n, MemHs 2 (Ft n) := fun n => paper_aux_trunc_memHs F (S n) 2
  have hFt0 : ∀ n, Ft n 0 = 0 := fun n => by simp [hFtdef, hF0]
  have hFtε : ∀ n, normL2Sq (F - Ft n) ≤ ε n := hS
  have hex : ∀ n, ∃ V : Fn D, MemHs 2 V ∧ V 0 = 0 ∧
      kAct (ρ t) V = fun m => ((1 + kSq m : ℝ) : ℂ) * Ft n m := fun n =>
    (ha.2.1 t ht _ (paper_aux_oneSubLap (hFt2 n)).1 (by simp [hFt0])).exists
  choose Vt hVt2 hVt0 hVtK using hex
  have hFtd : ∀ n k, normL2Sq (Ft n - Ft k) ≤ 2 * ε n + 2 * ε k := fun n k => by
    have e : Ft n - Ft k = (F - Ft k) - (F - Ft n) := by abel
    have h := paper_aux_normL2Sq_sub_le (paper_aux_memL2_sub hF (hFt2 k).memL2)
      (paper_aux_memL2_sub hF (hFt2 n).memL2)
    rw [← e] at h
    linarith [hFtε n, hFtε k]
  have hVt : ∀ n, MemL2 (Vt n) := fun n => (hVt2 n).memL2
  have hVd : ∀ n k, normL2Sq (Vt n - Vt k) ≤ CE * (2 * ε n + 2 * ε k) := fun n k => by
    have hK : kAct (ρ t) (Vt n - Vt k) = fun m => ((1 + kSq m : ℝ) : ℂ) * (Ft n - Ft k) m := by
      rw [paper_aux_kAct_sub_L2 (hA t ht).1 (hVt n) (hVt k), hVtK n, hVtK k]
      funext m; simp [mul_sub]
    have h := hE t ht _ (paper_aux_memL2_sub (hVt n) (hVt k)) (by simp [hVt0])
    rw [hK, paper_aux_normHsBSq_oneSubLap] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hFtd n k) hCE)
  have hcs : ∀ m, CauchySeq fun n => Vt n m := fun m => by
    refine cauchySeq_of_le_tendsto_0 (fun N => √(CE * (4 * ε N))) (fun n k N hn hk => ?_) ?_
    · rw [dist_eq_norm]
      calc ‖Vt n m - Vt k m‖ = ‖(Vt n - Vt k) m‖ := rfl
        _ ≤ √(normL2Sq (Vt n - Vt k)) :=
          paper_aux_norm_le_sqrt (paper_aux_memL2_sub (hVt n) (hVt k)) m
        _ ≤ √(CE * (4 * ε N)) := Real.sqrt_le_sqrt ((hVd n k).trans
          (mul_le_mul_of_nonneg_left (by linarith [hεmono hn, hεmono hk]) hCE))
    · have h := ((hεlim.const_mul 4).const_mul CE).sqrt
      rwa [mul_zero, mul_zero, Real.sqrt_zero] at h
  choose v hv using fun m => cauchySeq_tendsto_of_complete (hcs m)
  have hVv : ∀ n, MemL2 (Vt n - v) ∧ normL2Sq (Vt n - v) ≤ CE * (4 * ε n) := fun n => by
    have hfin : ∀ T' : Finset (Mom D), ∑ m ∈ T', ‖(Vt n - v) m‖ ^ 2 ≤ CE * (4 * ε n) := by
      intro T'
      have hlim : Tendsto (fun k => ∑ m ∈ T', ‖(Vt n - Vt k) m‖ ^ 2) atTop
          (𝓝 (∑ m ∈ T', ‖(Vt n - v) m‖ ^ 2)) :=
        tendsto_finsetSum _ fun m _ => (((hv m).const_sub (Vt n m)).norm).pow 2
      refine le_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop n] with k hk
      calc ∑ m ∈ T', ‖(Vt n - Vt k) m‖ ^ 2 ≤ normL2Sq (Vt n - Vt k) :=
            Summable.sum_le_tsum T' (fun _ _ => sq_nonneg _)
              (paper_aux_memL2_sub (hVt n) (hVt k))
        _ ≤ CE * (2 * ε n + 2 * ε k) := hVd n k
        _ ≤ CE * (4 * ε n) := mul_le_mul_of_nonneg_left (by linarith [hεmono hk]) hCE
    have hs : MemL2 (Vt n - v) := summable_of_sum_le (fun _ => sq_nonneg _) hfin
    exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩
  have hv2 : MemL2 v := by
    have := paper_aux_memL2_sub (hVt 0) (hVv 0).1
    rwa [sub_sub_cancel] at this
  have hv0 : v 0 = 0 := by
    refine tendsto_nhds_unique (hv 0) ?_
    simp only [hVt0]
    exact tendsto_const_nhds
  refine ⟨v, hv2, hv0, funext fun m => ?_⟩
  have hbd : ∀ n, ‖kAct (ρ t) v m - G m‖
      ≤ (1 + kSq m) * (2 * A' * √(CE * (4 * ε n)) + √(ε n)) := by
    intro n
    have hG' : G m = ((1 + kSq m : ℝ) : ℂ) * F m := (congrFun hFG m).symm
    have e : kAct (ρ t) v m - G m
        = -kAct (ρ t) (Vt n - v) m + ((1 + kSq m : ℝ) : ℂ) * (Ft n m - F m) := by
      rw [paper_aux_kAct_sub_L2 (hA t ht).1 (hVt n) hv2, Pi.sub_apply, congrFun (hVtK n) m, hG']
      ring
    rw [e]
    have h1 := (paper_aux_kAct_L2 (hA t ht).1 (hVv n).1).2.1 m
    have h1' : ‖kAct (ρ t) (Vt n - v) m‖ ≤ (1 + kSq m) * (2 * A') * √(CE * (4 * ε n)) :=
      h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hsumA t ht) (bracket_pos m).le)
        (Real.sqrt_le_sqrt (hVv n).2) (Real.sqrt_nonneg _)
        (mul_nonneg (bracket_pos m).le (by linarith)))
    have h2 : ‖Ft n m - F m‖ ≤ √(ε n) := by
      have := paper_aux_norm_le_sqrt (paper_aux_memL2_sub hF (hFt2 n).memL2) m
      rw [Pi.sub_apply, norm_sub_rev] at this
      exact this.trans (Real.sqrt_le_sqrt (hFtε n))
    calc ‖-kAct (ρ t) (Vt n - v) m + ((1 + kSq m : ℝ) : ℂ) * (Ft n m - F m)‖
        ≤ ‖kAct (ρ t) (Vt n - v) m‖ + (1 + kSq m) * ‖Ft n m - F m‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (bracket_pos m)]
      _ ≤ (1 + kSq m) * (2 * A') * √(CE * (4 * ε n)) + (1 + kSq m) * √(ε n) :=
          add_le_add h1' (mul_le_mul_of_nonneg_left h2 (bracket_pos m).le)
      _ = _ := by ring
  have hlim : Tendsto (fun n => (1 + kSq m) * (2 * A' * √(CE * (4 * ε n)) + √(ε n))) atTop
      (𝓝 0) := by
    have h := ((((hεlim.const_mul 4).const_mul CE).sqrt.const_mul (2 * A')).add
      hεlim.sqrt).const_mul (1 + kSq m)
    rwa [mul_zero, mul_zero, Real.sqrt_zero, mul_zero, zero_add, mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto' hlim hbd))

/-- **Lemma 3.2 (c) (paper l.606–611, case `s = 0`, with "the same argument applies for the
difference", l.625; label ours), on all of `L^{2,⊥}`.** Let `ρ ∈ 𝒟` be real-valued with
`ρ ≥ c > 0`. Then, uniformly in `t, t' ∈ [0,T]`,
`‖(K_{ρ(t)}^{-1} - K_{ρ(t')}^{-1})(1-Δ)F‖₂ ≤ C ‖ρ(t) - ρ(t')‖_{H³} ‖F‖₂` for every `F ∈ L^{2,⊥}`.

Encoding as in `paper_lemma_3_2_b_full`: `K_{ρ(t)}^{-1}(1-Δ)F` is the unique `V ∈ L^{2,⊥}` with
`K_{ρ(t)} V = (1-Δ)F` (conjunct (3) there). Implies `paper_lemma_3_2_c_zero` (dense-subspace
form). The paper's `‖·‖_{H⁰} = √2 ‖·‖₂` cancels. (statement pending approval) -/
theorem paper_lemma_3_2_c_zero_full (hD : D ≤ 3) {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}
    (hρ : InD ρ ρ' ρ'' T) (hreal : ∀ t ∈ Icc 0 T, IsReal (ρ t)) (hc : 0 < c)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x, c ≤ (pointValue (ρ t) x).re) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ F V V' : Fn D, MemL2 F → F 0 = 0 →
      MemL2 V → V 0 = 0 → MemL2 V' → V' 0 = 0 →
      kAct (ρ t) V = (fun m => ((1 + kSq m : ℝ) : ℂ) * F m) →
      kAct (ρ t') V' = (fun m => ((1 + kSq m : ℝ) : ℂ) * F m) →
      √(normL2Sq (V - V')) ≤ C * √(normHsSq 3 (ρ t - ρ t')) * √(normL2Sq F) := by
  obtain ⟨A, hA⟩ := paper_aux_uniform_l1 hD hρ
  obtain ⟨CE, hCE, hE⟩ := paper_aux_kAct_L2_estimate hD hρ hreal hc hpos
  obtain ⟨Cd, hCd, hd⟩ := paper_lemma_3_2_c_zero hD hρ hreal hc hpos
  have ha := paper_lemma_3_2_a hD hρ hreal hc hpos
  refine ⟨2 * Cd, by positivity, fun t ht t' ht' F V V' hF hF0 hV hV0 hV' hV'0 hK hK' => ?_⟩
  set n3 := normHsSq 3 (ρ t - ρ t') with hn3def
  have hn3 : 0 ≤ n3 := nx_normHsSq_nonneg _ _
  have hNF := paper_aux_normL2Sq_nonneg F
  suffices h : normL2Sq (V - V') ≤ (2 * Cd) ^ 2 * n3 * normL2Sq F by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hn3, Real.sq_sqrt hNF]
    exact h
  have hK1 : 0 < 6 * CE + 1 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨S, hS⟩ := paper_aux_trunc_small hF (div_pos hε hK1)
  set FS : Fn D := fun m => if m ∈ S then F m else 0 with hFSdef
  have hFS2 : MemHs 2 FS := paper_aux_trunc_memHs F S 2
  have hFS0 : FS 0 = 0 := by simp [hFSdef, hF0]
  obtain ⟨W, hW2, hW0, hKW⟩ :=
    (ha.2.1 t ht _ (paper_aux_oneSubLap hFS2).1 (by simp [hFS0])).exists
  obtain ⟨W', hW'2, hW'0, hKW'⟩ :=
    (ha.2.1 t' ht' _ (paper_aux_oneSubLap hFS2).1 (by simp [hFS0])).exists
  set e := normL2Sq (F - FS) with hedef
  have he0 : 0 ≤ e := paper_aux_normL2Sq_nonneg _
  -- `‖V - W‖₂² ≤ CE ‖F - F_S‖₂²` and the same at `t'`
  have hdiff : ∀ s ∈ Icc 0 T, ∀ U Y : Fn D, MemL2 U → U 0 = 0 → MemHs 2 Y → Y 0 = 0 →
      kAct (ρ s) U = (fun m => ((1 + kSq m : ℝ) : ℂ) * F m) →
      kAct (ρ s) Y = (fun m => ((1 + kSq m : ℝ) : ℂ) * FS m) → normL2Sq (U - Y) ≤ CE * e := by
    intro s hs U Y hU hU0 hY hY0 hKU hKY
    have hKd : kAct (ρ s) (U - Y) = fun m => ((1 + kSq m : ℝ) : ℂ) * (F - FS) m := by
      rw [paper_aux_kAct_sub_L2 (hA s hs).1 hU hY.memL2, hKU, hKY]
      funext m; simp [mul_sub]
    have h := hE s hs _ (paper_aux_memL2_sub hU hY.memL2) (by simp [hU0, hY0])
    rwa [hKd, paper_aux_normHsBSq_oneSubLap] at h
  have h1 := hdiff t ht V W hV hV0 hW2 hW0 hK hKW
  have h3 := hdiff t' ht' V' W' hV' hV'0 hW'2 hW'0 hK' hKW'
  -- the dense-subspace bound for `W - W'`
  have hFSF : normL2Sq FS ≤ normL2Sq F :=
    Summable.tsum_le_tsum (fun m => by by_cases hm : m ∈ S <;> simp [hFSdef, hm])
      hFS2.memL2 hF
  have h2 : normL2Sq (W - W') ≤ Cd ^ 2 * n3 * normL2Sq F := by
    have h := hd t ht t' ht' FS W W' hFS2 hFS0 hW2 hW0 hW'2 hW'0 hKW hKW'
    have h' := paper_aux_sq_le_of_sqrt_le (paper_aux_normL2Sq_nonneg _)
      (paper_aux_normL2Sq_nonneg _) h
    rw [mul_pow, Real.sq_sqrt hn3] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left hFSF (by positivity))
  -- combine
  have hVW := paper_aux_memL2_sub hV hW2.memL2
  have hWW := paper_aux_memL2_sub hW2.memL2 hW'2.memL2
  have hWV := paper_aux_memL2_sub hW'2.memL2 hV'
  have hsplit : V - V' = (V - W) + ((W - W') + (W' - V')) := by abel
  have hneg : normL2Sq (W' - V') = normL2Sq (V' - W') := by
    rw [← paper_aux_normL2Sq_neg (V' - W'), neg_sub]
  have hc1 := paper_aux_normL2Sq_add_le hVW (paper_aux_memL2_add hWW hWV)
  have hc2 := paper_aux_normL2Sq_add_le hWW hWV
  rw [← hsplit] at hc1
  have he : (6 * CE + 1) * e ≤ ε := by
    have := mul_le_mul_of_nonneg_left hS hK1.le
    rwa [mul_div_cancel₀ _ hK1.ne'] at this
  nlinarith [mul_nonneg hCE he0]

end DFT.Continuum.Torus.TimeDependent.Density
