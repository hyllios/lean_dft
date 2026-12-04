/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.VeeOp
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Krho.Estimate
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Basic.Compactness

/-!
# Lemma 3.2 of Lauritsen–Lewin–Oldenburg, existence: `K_ρ` maps mean-zero `H²` onto mean-zero `L²`

For `Re ρ ≥ c > 0` and `∑_k (1 + |k|²) |ρ̂(k)| < ∞`, every mean-zero `F ∈ L²` is `K_ρ V` for a
mean-zero `V ∈ H²` with `‖V‖²_{H²} ≤ C ‖F‖²₂` (with `DensityData.invert_K_unique`, this is the
invertibility statement of Lemma 3.2 of arXiv:2611.22942 in its `s = 2` case,
`‖K_ρ^{-1}(1 - Δ)‖_{op,2} ≤ C`).

Proof by Galerkin approximation: on the finite set `S_M = {0 < |k|² ≤ M}` the truncated system
`(K_ρ V_M)(k) = F̂(k)`, `k ∈ S_M`, `V_M` supported in `S_M`, is a square linear system, injective by
coercivity (`kAct_coercive`) and hence solvable. The `H²` estimate of `Estimate.lean` only uses
the pairings of `K_ρ V` with `V` and `ΔV`, which for `V_M` are those of `F` (`kx_H2_estimate`), so
`V_M` is bounded in `H²` uniformly in `M`. A subsequence converges in `H¹` (Rellich,
`rellich_Hs`), and `K_ρ` passes to the limit coefficientwise.

## Main results

* `kx_H2_estimate`: the `H²` estimate from the pairings with `V` and `ΔV`.
* `kAct_exists`: existence with the `H²` bound.
* `DensityData.invert_K_exists`: for the data of Theorem 2.6, `K_{ρ(t)}` is onto, with a real
  solution when the right-hand side is real.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Filter Set Topology Complex
open scoped ComplexConjugate

variable {D : ℕ}

/-- `∑ conj u · v` converges absolutely for `u, v ∈ L²`. -/
theorem kx_summable_conj_mul {u v : Fn D} (hu : MemL2 u) (hv : MemL2 v) :
    Summable fun m => conj (u m) * v m := by
  have h := vo_cs (w := fun _ : Mom D => (1 : ℝ)) (fun _ => one_pos) (u := u) (v := v)
    (by simpa [MemL2] using hu) (by simpa [MemL2] using hv)
  exact Summable.of_norm h.1

/-- **The `H²` estimate from pairings**: the bound of `kAct_H2_estimate` with `‖K_ρ V‖₂` replaced by
`‖G‖₂` for any `G ∈ L²` with the same pairings against `V` and `ΔV`. -/
theorem kx_H2_estimate {c : ℝ} (hc : 0 < c) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : Fn D, Summable (fun m => (1 + kSq m) * ‖ρ m‖) →
      ∑' m, (1 + kSq m) * ‖ρ m‖ ≤ A → (∀ x, c ≤ (pointValue ρ x).re) →
      ∀ V G : Fn D, MemHs 2 V → V 0 = 0 → MemL2 G →
        ∑' m, conj (V m) * kAct ρ V m = ∑' m, conj (V m) * G m →
        ∑' m, conj (keLap V m) * kAct ρ V m = ∑' m, conj (keLap V m) * G m →
        normHsSq 2 V ≤ C * normL2Sq G := by
  set p := 4 * Real.pi ^ 2 with hp
  have hp0 : 0 < p := by positivity
  refine ⟨1 / (p ^ 2 * c ^ 2) + (2 + 2 * (D : ℝ) ^ 2 * A ^ 2 / (p * c ^ 2)) / c ^ 2,
    by positivity, ?_⟩
  intro ρ hρ hA hpos V G hV h0 hG hp1 hp2
  have hρs := ke_summable_of_l1 hρ
  set Aρ := ∑' m, (1 + kSq m) * ‖ρ m‖ with hAρ
  have hAρ0 : 0 ≤ Aρ := tsum_nonneg fun m => mul_nonneg (bracket_pos m).le (norm_nonneg _)
  have hAA : Aρ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hAρ0 hA 2
  obtain ⟨hKL2, -⟩ := ke_kAct_bound hρ hV
  set Y := normL2Sq G with hY
  have hY0 : 0 ≤ Y := tsum_nonneg fun _ => sq_nonneg _
  obtain ⟨hXs, -⟩ := ke_summable_kSq hV
  set X := ∑' m, kSq m * ‖V m‖ ^ 2 with hXdef
  have hX0 : 0 ≤ X := tsum_nonneg fun m => mul_nonneg (kSq_nonneg m) (sq_nonneg _)
  set L := normL2Sq V with hL
  have hP : L ≤ X / p := ke_poincare hV.memL2 h0 hXs
  -- step 1
  have hcoer := kAct_coercive hρs hpos (memHs_mono (by norm_num) hV)
  rw [hp1] at hcoer
  have hcs := ke_re_tsum_conj_mul_le hV.memL2 hG (ε := p * c) (by positivity)
  have hX : X ≤ Y / (p * c ^ 2) := by
    have h1 : p * c / 2 * L ≤ c * X / 2 := by
      have := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ p * c / 2)
      calc p * c / 2 * L ≤ p * c / 2 * (X / p) := this
        _ = c * X / 2 := by field_simp
    have h2 : c * X ≤ c * X / 2 + 1 / (2 * (p * c)) * Y := by
      have : c * X ≤ p * c / 2 * L + 1 / (2 * (p * c)) * Y := hcoer.trans hcs
      linarith
    rw [le_div_iff₀ (by positivity)]
    have h3 : c * X / 2 ≤ 1 / (2 * (p * c)) * Y := by linarith
    have h4 : 1 / (2 * (p * c)) * Y * (p * c) = Y / 2 := by field_simp
    have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ p * c)
    rw [h4] at h5
    have h6 : c * X / 2 * (p * c) = X * (p * c ^ 2) / 2 := by ring
    linarith
  -- step 2
  obtain ⟨hg, -⟩ := ke_memL2_keLap hV
  set Z := normL2Sq (keLap V) with hZ
  have hsum := hasSum_conj_mul_conv hρs hg
  have hlow := le_re_integral_mul_norm_sq hρs hpos hg
  rw [← hsum.tsum_eq] at hlow
  set w : Fin D → Fn D := fun a => -keConv (fun m => (kComp m a : ℂ) * ρ m) (keGrad a V)
    with hw
  have hya := fun a => ke_young (ke_summable_kComp hρ a).1 (ke_memL2_keGrad hV a).1
  have hwL2 : ∀ a, MemL2 (w a) := fun a => by
    simpa [hw, MemL2, norm_neg] using (hya a).1
  have hwb : ∀ a, normL2Sq (w a) ≤ Aρ ^ 2 * X := fun a => by
    have hl := pow_le_pow_left₀ (tsum_nonneg fun _ => norm_nonneg _)
      (ke_summable_kComp hρ a).2 2
    have e : normL2Sq (w a) =
        normL2Sq (keConv (fun m => (kComp m a : ℂ) * ρ m) (keGrad a V)) := by
      simp [hw, normL2Sq, norm_neg]
    rw [e]
    exact (hya a).2.trans (mul_le_mul hl (ke_memL2_keGrad hV a).2
      (tsum_nonneg fun _ => sq_nonneg _) (sq_nonneg _))
  have hconv : ∀ m, keConv ρ (keLap V) m = kAct ρ V m + ∑ a, w a m := fun m => by
    rw [ke_kAct_eq hρ hV m]
    simp [hw]
  set Gw : Fn D := fun m => G m + ∑ a, w a m with hGw
  obtain ⟨hGwL, hGwle⟩ := ke_normL2Sq_add_sum_le hG hwL2
  have hsumw : MemL2 (fun m => ∑ a, w a m) := by
    have := ke_normL2Sq_add_sum_le (u := 0) (by simp [MemL2]) hwL2
    simpa using this.1
  have hpair : ∑' m, conj (keLap V m) * keConv ρ (keLap V) m
      = ∑' m, conj (keLap V m) * Gw m := by
    have e1 : ∀ m, conj (keLap V m) * keConv ρ (keLap V) m
        = conj (keLap V m) * kAct ρ V m + conj (keLap V m) * ∑ a, w a m := fun m => by
      rw [hconv]; ring
    have e2 : ∀ m, conj (keLap V m) * Gw m
        = conj (keLap V m) * G m + conj (keLap V m) * ∑ a, w a m := fun m => by
      simp only [hGw]; ring
    rw [tsum_congr e1, tsum_congr e2, (kx_summable_conj_mul hg hKL2).tsum_add
      (kx_summable_conj_mul hg hsumw), (kx_summable_conj_mul hg hG).tsum_add
      (kx_summable_conj_mul hg hsumw), hp2]
  have hlow' : c * Z ≤ (∑' m, conj (keLap V m) * keConv ρ (keLap V) m).re := hlow
  rw [hpair] at hlow'
  have hcs2 := ke_re_tsum_conj_mul_le hg hGwL (ε := c) hc
  set W := normL2Sq Gw with hW
  have hZW : Z ≤ W / c ^ 2 := by
    have h1 : c * Z ≤ c / 2 * Z + 1 / (2 * c) * W := hlow'.trans hcs2
    rw [le_div_iff₀ (by positivity)]
    have h4 : 1 / (2 * c) * W * c = W / 2 := by field_simp
    nlinarith
  have hsumw' : ∑ a, normL2Sq (w a) ≤ D * (Aρ ^ 2 * X) := by
    calc _ ≤ ∑ _a : Fin D, Aρ ^ 2 * X := Finset.sum_le_sum fun a _ => hwb a
      _ = _ := by simp
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hW2 : W ≤ 2 * Y + 2 * D ^ 2 * A ^ 2 * X := by
    have : (D : ℝ) * (Aρ ^ 2 * X) ≤ D * (A ^ 2 * X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAA hX0) hD0
    have hW' : W ≤ 2 * Y + 2 * D * ∑ a, normL2Sq (w a) := hGwle
    nlinarith
  have hH : normHsSq 2 V = L + Z := by
    rw [normHsSq, hL, hZ, normL2Sq, normL2Sq, ← hV.memL2.tsum_add hg]
    refine tsum_congr fun m => ?_
    rw [ke_norm_keLap_sq]
    ring
  rw [hH]
  have hL' : L ≤ Y / (p ^ 2 * c ^ 2) := by
    calc L ≤ X / p := hP
      _ ≤ Y / (p * c ^ 2) / p := by gcongr
      _ = Y / (p ^ 2 * c ^ 2) := by field_simp
  have hZ' : Z ≤ (2 * Y + 2 * D ^ 2 * A ^ 2 * (Y / (p * c ^ 2))) / c ^ 2 := by
    calc Z ≤ W / c ^ 2 := hZW
      _ ≤ (2 * Y + 2 * D ^ 2 * A ^ 2 * X) / c ^ 2 := by gcongr
      _ ≤ _ := by gcongr
  have e : (1 / (p ^ 2 * c ^ 2) + (2 + 2 * (D : ℝ) ^ 2 * A ^ 2 / (p * c ^ 2)) / c ^ 2) * Y
      = Y / (p ^ 2 * c ^ 2) + (2 * Y + 2 * D ^ 2 * A ^ 2 * (Y / (p * c ^ 2))) / c ^ 2 := by
    field_simp
  rw [e]
  linarith

/-! ## Galerkin approximation -/

/-- The Galerkin set `S_M = {k ≠ 0 : |k|² ≤ M}`. -/
noncomputable def kxBox (M : ℕ) : Finset (Mom D) :=
  ((finite_kSq_le (D := D) (M : ℝ)).toFinset).filter (· ≠ 0)

theorem kx_mem_kxBox {M : ℕ} {m : Mom D} : m ∈ kxBox M ↔ kSq m ≤ M ∧ m ≠ 0 := by
  simp [kxBox]

/-- The function on `Mom D` with values `v` on `S` and zero elsewhere. -/
noncomputable def kxExt (S : Finset (Mom D)) (v : S → ℂ) : Fn D := fun m =>
  if h : m ∈ S then v ⟨m, h⟩ else 0

theorem kx_kAct_ext (ρ : Fn D) (S : Finset (Mom D)) (v : S → ℂ) (n : Mom D) :
    kAct ρ (kxExt S v) n = ∑ q : S, (kDot n q : ℂ) * ρ (n - q) * v q := by
  rw [kAct, tsum_eq_sum (s := S) (fun q hq => by simp [kxExt, hq])]
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [kxExt, q.2]

/-- **The Galerkin system is solvable**: for `Re ρ ≥ c > 0` and a finite `S ∌ 0`, there is `V`
supported in `S` with `(K_ρ V)(k) = F̂(k)` for `k ∈ S`. -/
theorem kx_galerkin {c : ℝ} (hc : 0 < c) {ρ : Fn D} (hρ : Summable ρ)
    (hpos : ∀ x, c ≤ (pointValue ρ x).re) (S : Finset (Mom D)) (h0S : (0 : Mom D) ∉ S)
    (F : Fn D) : ∃ V : Fn D, (∀ m, m ∉ S → V m = 0) ∧ ∀ n ∈ S, kAct ρ V n = F n := by
  set A : Matrix S S ℂ := fun n q => (kDot (n : Mom D) q : ℂ) * ρ ((n : Mom D) - q) with hA
  have hext : ∀ v : S → ℂ, ∀ n : S, kAct ρ (kxExt S v) n = (Matrix.toLin' A v) n := by
    intro v n
    rw [kx_kAct_ext, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hfin : ∀ v : S → ℂ, (Function.support (kxExt S v)).Finite := fun v =>
    S.finite_toSet.subset fun m hm => by
      by_contra h
      exact hm (by simp [kxExt, show m ∉ S by simpa using h])
  have hinj : Function.Injective (Matrix.toLin' A) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    set V := kxExt S v
    have hV1 : MemHs 1 V :=
      summable_of_ne_finset_zero (s := S) (fun m hm => by simp [V, kxExt, hm])
    have hK0 : ∀ n ∈ S, kAct ρ V n = 0 := fun n hn => by
      have := hext v ⟨n, hn⟩
      rw [hv] at this
      simpa using this
    have hpair : ∑' m, conj (V m) * kAct ρ V m = 0 := by
      rw [tsum_eq_sum (s := S) (fun m hm => by simp [V, kxExt, hm])]
      exact Finset.sum_eq_zero fun m hm => by rw [hK0 m hm, mul_zero]
    have hcoer := kAct_coercive hρ hpos hV1
    rw [hpair, Complex.zero_re] at hcoer
    have hnn : ∀ m, 0 ≤ kSq m * ‖V m‖ ^ 2 := fun m => mul_nonneg (kSq_nonneg m) (sq_nonneg _)
    have hs : Summable fun m => kSq m * ‖V m‖ ^ 2 :=
      summable_of_ne_finset_zero (s := S) (fun m hm => by simp [V, kxExt, hm])
    have hS0 : ∑' m, kSq m * ‖V m‖ ^ 2 = 0 := by
      have : 0 ≤ ∑' m, kSq m * ‖V m‖ ^ 2 := tsum_nonneg hnn
      nlinarith
    have hz := (hasSum_zero_iff_of_nonneg hnn).mp (hS0 ▸ hs.hasSum)
    funext q
    have hq0 : (q : Mom D) ≠ 0 := fun h => h0S (h ▸ q.2)
    have hk := kSq_pos_of_ne_zero hq0
    have hm0 := congrFun hz q
    simp only [Pi.zero_apply, mul_eq_zero, hk.ne', false_or, pow_eq_zero_iff, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, norm_eq_zero] at hm0
    simpa [V, kxExt, q.2] using hm0
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hinj) (fun n : S => F n)
  refine ⟨kxExt S v, fun m hm => by simp [kxExt, hm], fun n hn => ?_⟩
  rw [hext v ⟨n, hn⟩, hv]

/-- `|(K_ρ W)(k)| ≤ |k| ‖ρ̂‖₁ ‖W‖_{H¹}`. -/
theorem kx_norm_kAct_le {ρ : Fn D} (hρ : Summable ρ) {W : Fn D} (hW : MemHs 1 W) (n : Mom D) :
    ‖kAct ρ W n‖ ≤ √(kSq n) * (∑' q, ‖ρ q‖) * √(normHsSq 1 W) := by
  have hH : ∀ q, √(kSq q) * ‖W q‖ ≤ √(normHsSq 1 W) := fun q => by
    have h1 : (1 + kSq q ^ 1) * ‖W q‖ ^ 2 ≤ normHsSq 1 W :=
      hW.le_tsum q (fun m _ => mul_nonneg (by have := kSq_nonneg m; positivity) (sq_nonneg _))
    rw [← Real.sqrt_sq (norm_nonneg (W q)), ← Real.sqrt_mul (kSq_nonneg q)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖W q‖])
  have hρ' : Summable fun q => ‖ρ (n - q)‖ :=
    ((Equiv.subLeft n).summable_iff (f := fun q => ‖ρ q‖)).mpr (summable_norm_iff.mpr hρ)
  have hle : ∀ q, ‖(kDot n q : ℂ) * ρ (n - q) * W q‖ ≤
      √(kSq n) * √(normHsSq 1 W) * ‖ρ (n - q)‖ := fun q => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_kDot_le n q
    have h2 := hH q
    have := norm_nonneg (ρ (n - q))
    have := norm_nonneg (W q)
    calc |kDot n q| * ‖ρ (n - q)‖ * ‖W q‖ ≤ √(kSq n) * √(kSq q) * ‖ρ (n - q)‖ * ‖W q‖ := by
          gcongr
      _ = √(kSq n) * ‖ρ (n - q)‖ * (√(kSq q) * ‖W q‖) := by ring
      _ ≤ √(kSq n) * ‖ρ (n - q)‖ * √(normHsSq 1 W) := by gcongr
      _ = _ := by ring
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (hρ'.mul_left _)
  have e : ∑' q, ‖ρ (n - q)‖ = ∑' q, ‖ρ q‖ :=
    (Equiv.subLeft n).tsum_eq (f := fun q => ‖ρ q‖)
  calc ‖kAct ρ W n‖ ≤ ∑' q, ‖(kDot n q : ℂ) * ρ (n - q) * W q‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' q, √(kSq n) * √(normHsSq 1 W) * ‖ρ (n - q)‖ :=
        Summable.tsum_le_tsum hle hs (hρ'.mul_left _)
    _ = _ := by rw [tsum_mul_left, e]; ring

/-- **Lemma 3.2, existence**: for `Re ρ ≥ c > 0` and `∑ (1 + |k|²) |ρ̂| ≤ A`, every mean-zero
`F ∈ L²` is `K_ρ V` for a mean-zero `V ∈ H²` with `‖V‖²_{H²} ≤ C ‖F‖²₂`, `C` depending only on
`c`, `A` and `D`. -/
theorem kAct_exists {c : ℝ} (hc : 0 < c) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : Fn D, Summable (fun m => (1 + kSq m) * ‖ρ m‖) →
      ∑' m, (1 + kSq m) * ‖ρ m‖ ≤ A → (∀ x, c ≤ (pointValue ρ x).re) →
      ∀ F : Fn D, MemL2 F → F 0 = 0 →
        ∃ V : Fn D, MemHs 2 V ∧ V 0 = 0 ∧ kAct ρ V = F ∧ normHsSq 2 V ≤ C * normL2Sq F := by
  obtain ⟨C, hC0, hest⟩ := kx_H2_estimate (D := D) hc A
  refine ⟨C, hC0, fun ρ hρ hA hpos F hF hF0 => ?_⟩
  have hρs := ke_summable_of_l1 hρ
  choose Vs hVs hVK using fun M : ℕ => kx_galerkin hc hρs hpos (kxBox M)
    (fun h => (kx_mem_kxBox.mp h).2 rfl) F
  set B := C * normL2Sq F with hB
  have hfin : ∀ M, ∀ g : Fn D, (∀ m, m ∉ kxBox M → g m = 0) → ∀ s, MemHs s g :=
    fun M g hg s => summable_of_ne_finset_zero (s := kxBox M) (fun m hm => by simp [hg m hm])
  have hV0 : ∀ M, Vs M 0 = 0 := fun M => hVs M 0 (fun h => (kx_mem_kxBox.mp h).2 rfl)
  have hbd : ∀ M, MemHs 2 (Vs M) ∧ normHsSq 2 (Vs M) ≤ B := by
    intro M
    have hV2 := hfin M (Vs M) (hVs M) 2
    set G : Fn D := fun n => if n ∈ kxBox M then F n else 0 with hG
    have hGL : MemL2 G :=
      summable_of_ne_finset_zero (s := kxBox M) (fun m hm => by simp [hG, hm])
    have hGle : normL2Sq G ≤ normL2Sq F := by
      refine Summable.tsum_le_tsum (fun m => ?_) hGL hF
      by_cases h : m ∈ kxBox M <;> simp [hG, h]
    have hp1 : ∑' m, conj (Vs M m) * kAct ρ (Vs M) m = ∑' m, conj (Vs M m) * G m :=
      tsum_congr fun m => by
        by_cases h : m ∈ kxBox M
        · simp [hG, h, hVK M m h]
        · simp [hVs M m h]
    have hp2 : ∑' m, conj (keLap (Vs M) m) * kAct ρ (Vs M) m
        = ∑' m, conj (keLap (Vs M) m) * G m :=
      tsum_congr fun m => by
        by_cases h : m ∈ kxBox M
        · simp [hG, h, hVK M m h]
        · simp [keLap, hVs M m h]
    exact ⟨hV2, (hest ρ hρ hA hpos (Vs M) G hV2 (hV0 M) hGL hp1 hp2).trans
      (mul_le_mul_of_nonneg_left hGle hC0)⟩
  obtain ⟨φ, V, hφ, hV2, hVB, hconv⟩ := rellich_Hs (s := 1) (s' := 2) (by norm_num) hbd
  have hmem : ∀ k, MemHs 1 (Vs (φ k) - V) := fun k =>
    (memHs_mono (by norm_num) (hbd (φ k)).1).sub (memHs_mono (by norm_num) hV2)
  refine ⟨V, hV2, ?_, ?_, hVB⟩
  · have h : ∀ k, ‖V 0‖ ^ 2 ≤ normHsSq 1 (Vs (φ k) - V) := fun k => by
      have := norm_sq_le_normHsSq (hmem k) 0
      simpa [hV0] using this
    have h0 : ‖V 0‖ ^ 2 ≤ 0 := ge_of_tendsto' hconv h
    have : ‖V 0‖ = 0 := by nlinarith [norm_nonneg (V 0)]
    exact norm_eq_zero.mp this
  · funext n
    by_cases hn : n = 0
    · subst hn
      rw [hF0, kAct]
      simp [kDot]
    -- `(K_ρ V_{φ k})(n) → (K_ρ V)(n)`
    have hlim : Tendsto (fun k => kAct ρ (Vs (φ k)) n) atTop (𝓝 (kAct ρ V n)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hb : Tendsto (fun k => √(kSq n) * (∑' q, ‖ρ q‖) * √(normHsSq 1 (Vs (φ k) - V)))
          atTop (𝓝 0) := by
        have := ((Real.continuous_sqrt.tendsto 0).comp hconv).const_mul
          (√(kSq n) * ∑' q, ‖ρ q‖)
        simpa using this
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hb
      have hk1 := memHs_mono (s := 1) (by norm_num) (hbd (φ k)).1
      have hv1 := memHs_mono (s := 1) (by norm_num) hV2
      have e : kAct ρ (Vs (φ k)) n - kAct ρ V n = kAct ρ (Vs (φ k) - V) n := by
        simp only [kAct, Pi.sub_apply, mul_sub]
        exact ((summable_kAct_of_summable hρs hk1 n).tsum_sub
          (summable_kAct_of_summable hρs hv1 n)).symm
      rw [e]
      exact kx_norm_kAct_le hρs (hk1.sub hv1) n
    have hev : ∀ᶠ k in atTop, kAct ρ (Vs (φ k)) n = F n := by
      filter_upwards [eventually_ge_atTop (⌈kSq n⌉₊)] with k hk
      refine hVK (φ k) n (kx_mem_kxBox.mpr ⟨?_, hn⟩)
      calc kSq n ≤ ⌈kSq n⌉₊ := Nat.le_ceil _
        _ ≤ (k : ℝ) := by exact_mod_cast hk
        _ ≤ (φ k : ℝ) := by exact_mod_cast hφ.id_le k
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm))

/-! ## For the data of Theorem 2.6 -/

/-- The reflected conjugate `V'(k) = conj V̂(-k)`. -/
noncomputable def kxRefl (V : Fn D) : Fn D := fun m => conj (V (-m))

theorem kx_memHs_kxRefl {s : ℕ} {V : Fn D} (hV : MemHs s V) : MemHs s (kxRefl V) := by
  have h := (Equiv.neg (Mom D)).summable_iff.mpr hV
  refine h.congr fun m => ?_
  simp [kxRefl, kSq_neg]

/-- For real `ρ`, `K_ρ` commutes with `V ↦ conj V̂(-·)`. -/
theorem kx_kAct_kxRefl {ρ : Fn D} (hρ : IsReal ρ) (V : Fn D) (n : Mom D) :
    kAct ρ (kxRefl V) n = conj (kAct ρ V (-n)) := by
  rw [kAct, kAct, Complex.conj_tsum, ← (Equiv.neg (Mom D)).tsum_eq]
  refine tsum_congr fun q => ?_
  have hk : kDot n (-q) = kDot (-n) q := by unfold kDot; simp
  have hr : conj (ρ (-n - q)) = ρ (n - -q) := by
    rw [show -n - q = -(n - -q) by abel, hρ (n - -q), Complex.conj_conj]
  simp only [Equiv.neg_apply, kxRefl, map_mul, Complex.conj_ofReal, hk, hr, neg_neg]

variable {N : ℕ} [NeZero N]

/-- **Lemma 3.2, existence**, for the data of Theorem 2.6 (`D ≤ 3`): for every `t ∈ [0,T]` and
mean-zero `F ∈ L²` there is a mean-zero `V ∈ H²` with `K_{ρ(t)} V = F`, real when `F` is real,
and `‖V‖²_{H²} ≤ C ‖F‖²₂` with `C` uniform in `t`. -/
theorem DensityData.invert_K_exists (hD : D ≤ 3) {fermionic : Bool} {Ψ₀ : Wf N D}
    {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ} (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ F : Fn D, MemL2 F → F 0 = 0 →
      ∃ V : Fn D, MemHs 2 V ∧ V 0 = 0 ∧ kAct (ρ t) V = F ∧ normHsSq 2 V ≤ C * normL2Sq F ∧
        (IsReal F → IsReal V) := by
  obtain ⟨C₄, hC₄, hl1⟩ := ke_l1_le_H4 (D := D) hD
  obtain ⟨B, hB⟩ := hdata.mem_D.1.bdd
  set A := √(C₄ * B)
  obtain ⟨C, hC0, hex⟩ := kAct_exists (D := D) hdata.c_pos A
  refine ⟨C, hC0, fun t ht F hF hF0 => ?_⟩
  obtain ⟨hl, hlb⟩ := hl1 _ (hB t ht).1
  have hAt : ∑' m, (1 + kSq m) * ‖ρ t m‖ ≤ A := by
    have h0 : 0 ≤ ∑' m, (1 + kSq m) * ‖ρ t m‖ :=
      tsum_nonneg fun m => mul_nonneg (bracket_pos m).le (norm_nonneg _)
    rw [← Real.sqrt_sq h0]
    exact Real.sqrt_le_sqrt (hlb.trans (mul_le_mul_of_nonneg_left (hB t ht).2 hC₄))
  obtain ⟨V, hV2, hV0, hVK, hVb⟩ := hex (ρ t) hl hAt (hdata.positivity t ht) F hF hF0
  refine ⟨V, hV2, hV0, hVK, hVb, fun hFr => ?_⟩
  have hK' : kAct (ρ t) (kxRefl V) = kAct (ρ t) V := by
    funext n
    rw [kx_kAct_kxRefl (hdata.real t ht), hVK, hFr n, Complex.conj_conj]
  have h0' : kxRefl V 0 = 0 := by simp [kxRefl, hV0]
  have heq := hdata.invert_K_unique hD t ht _ _ (kx_memHs_kxRefl hV2) hV2 h0' hV0 hK'
  intro m
  have := congrFun heq (-m)
  simp only [kxRefl, neg_neg] at this
  exact this.symm

end DFT.Continuum.Torus.TimeDependent.Density
