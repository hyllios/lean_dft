/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.Energy
import QM.ManyBody.Torus.ContinuityEq
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Basic.NonlinearPotential
import Mathlib.Analysis.Normed.Group.Tannery
import ForMathlib.Analysis.Normed.WeightedWeakContinuity
import ForMathlib.Analysis.Fourier.TorusTruncatedSymbol

/-!
# Lemma 3.12: density-reproducing solutions lie in `C⁰([0,T]; H¹₂)`

The former analytic input `regularity` (a field of the former `AnalyticInputs`):
`DensityData.regularity`. Proof (Lemma 3.12 of arXiv:2611.22942):

* the continuity equation gives `∇·j_Ψ = -∂ₜρ`, bounded in `H²`;
* `rg_uniform` (Grönwall for the regularized energies `E^M` and `M → ∞`) gives `Ψ ∈ L^∞H¹₂`
  and `|E^M(t) - E^M(s)| ≤ L |t - s|` uniformly in `M`;
* passing to `M → ∞` at fixed times, `Q(|𝒫|²Ψ(t))` is continuous in `t`
  (`Q(Φ) = Re ⟨Φ, (H₀ + K)Φ⟩`); the `V_ee` part of `Q` and the `L²` norm of `|𝒫|²Ψ(t)` are
  continuous because `‖|𝒫|²(Ψ(t) - Ψ(s))‖₂ ≤ N ‖Ψ(t) - Ψ(s)‖_{H²}`; hence the `H¹` norm of
  `|𝒫|²Ψ(t)` is continuous, and with coefficientwise convergence this gives convergence in `H¹`
  by weak convergence against every weighted Hilbert test and convergence of the norms.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## Continuity of the form `Q` on `H¹` -/

section NeZero

variable [NeZero N] {Vee : Fn D} (hVee : VeeAssumption Vee)
include hVee

/-- `|Re ⟨X, V_ee X⟩ - Re ⟨Y, V_ee Y⟩| ≤ ‖X - Y‖₂ (‖V_ee X‖₂ + ‖V_ee Y‖₂)`. -/
theorem rg_vee_diff {X Y : Wf N D} (hX : MemHsN 1 X) (hY : MemHsN 1 Y) :
    |(innerN X (veeAct Vee X)).re - (innerN Y (veeAct Vee Y)).re|
      ≤ √(normL2SqN (X - Y)) * (√(normL2SqN (veeAct Vee X)) + √(normL2SqN (veeAct Vee Y))) := by
  obtain ⟨Cv, -, hv⟩ := ne_veeAct_bound (N := N) hVee
  have hl2 : ∀ Z : Wf N D, MemHsN 1 Z → MemL2N Z := fun Z hZ =>
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => le_mul_of_one_le_left (sq_nonneg _)
      (by have := kSqN_nonneg p; simp only [pow_one]; linarith)) hZ
  have hX2 := hl2 X hX
  have hY2 := hl2 Y hY
  have hvX := (hv X hX).1
  have hvY := (hv Y hY).1
  have hd := hX2.sub hY2
  have e : innerN X (veeAct Vee X) - innerN Y (veeAct Vee Y)
      = innerN (X - Y) (veeAct Vee X) + innerN (veeAct Vee Y) (X - Y) := by
    rw [ne_inner_sub_left (ne_summable_inner hX2 hvX) (ne_summable_inner hY2 hvX),
      ← ne_veeAct_sym hVee hY hd, veeAct_sub hVee.summable_sq hX2 hY2,
      ne_inner_sub_right (ne_summable_inner hY2 hvX) (ne_summable_inner hY2 hvY)]
    ring
  rw [← Complex.sub_re, e]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  have b1 := ne_norm_inner_le hd hvX
  have b2 := ne_norm_inner_le hvY hd
  nlinarith [b1, b2, Real.sqrt_nonneg (normL2SqN (X - Y))]

/-- **`Q` is locally Lipschitz on `H¹`**:
`|Q(X) - Q(Y)| ≤ C ‖X - Y‖_{H¹} (‖X‖_{H¹} + ‖Y‖_{H¹})`. -/
theorem rg_Qf_lip {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ 0, ∀ X Y : Wf N D, MemHsN 1 X → MemHsN 1 Y →
      |rgQf Vee K X - rgQf Vee K Y|
        ≤ C * √(normHsSqN 1 (X - Y)) * (√(normHsSqN 1 X) + √(normHsSqN 1 Y)) := by
  obtain ⟨Cv, hCv, hv⟩ := ne_veeAct_bound (N := N) hVee
  refine ⟨√(2 * (1 + K) ^ 2) + √Cv, by positivity, fun X Y hX hY => ?_⟩
  set w : (Fin N → Mom D) → ℝ := fun p => kSqN p + K with hw
  have hw0 : ∀ p, 0 ≤ w p := fun p => by have := kSqN_nonneg p; simp only [hw]; linarith
  have hwle : ∀ (Z : Wf N D) p, w p * ‖Z p‖ ^ 2 ≤ (1 + K) * ((1 + kSqN p ^ 1) * ‖Z p‖ ^ 2) :=
    fun Z p => by
      have := kSqN_nonneg p
      simp only [hw, pow_one]
      nlinarith [sq_nonneg ‖Z p‖, mul_nonneg hK (mul_nonneg this (sq_nonneg ‖Z p‖))]
  have hsw : ∀ Z : Wf N D, MemHsN 1 Z → Summable (fun p => w p * ‖Z p‖ ^ 2) ∧
      ∑' p, w p * ‖Z p‖ ^ 2 ≤ (1 + K) * normHsSqN 1 Z := fun Z hZ => by
    have hs := Summable.of_nonneg_of_le (fun p => mul_nonneg (hw0 p) (sq_nonneg _)) (hwle Z)
      (hZ.mul_left (1 + K))
    refine ⟨hs, ?_⟩
    rw [normHsSqN, ← tsum_mul_left]
    exact Summable.tsum_le_tsum (hwle Z) hs (hZ.mul_left _)
  have hd : MemHsN 1 (X - Y) := ne_memHsN_sub hX hY
  obtain ⟨sX, bX⟩ := hsw X hX
  obtain ⟨sY, bY⟩ := hsw Y hY
  obtain ⟨-, bd⟩ := hsw (X - Y) hd
  have hkin := rg_sq_diff hw0 sX sY
  have hvee := rg_vee_diff hVee hX hY
  set a := √(normHsSqN 1 (X - Y))
  set x := √(normHsSqN 1 X)
  set y := √(normHsSqN 1 Y)
  have hx2 : x ^ 2 = normHsSqN 1 X := Real.sq_sqrt (ne_normHsSqN_nonneg 1 X)
  have hy2 : y ^ 2 = normHsSqN 1 Y := Real.sq_sqrt (ne_normHsSqN_nonneg 1 Y)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  -- kinetic part
  have k1 : √(∑' p, w p * ‖(X - Y) p‖ ^ 2) ≤ √(1 + K) * a := by
    rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt bd
  have k2 : √(2 * ∑' p, w p * ‖X p‖ ^ 2 + 2 * ∑' p, w p * ‖Y p‖ ^ 2)
      ≤ √(2 * (1 + K)) * (x + y) := by
    rw [show √(2 * (1 + K)) * (x + y) = √((√(2 * (1 + K)) * (x + y)) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith [mul_nonneg hx0 hy0]
  -- `V_ee` part
  have v1 : √(normL2SqN (X - Y)) ≤ a := Real.sqrt_le_sqrt (Summable.tsum_le_tsum
    (fun p => le_mul_of_one_le_left (sq_nonneg _) (by
      have := kSqN_nonneg p; simp only [pow_one]; linarith)) (Summable.of_nonneg_of_le
        (fun _ => sq_nonneg _) (fun p => le_mul_of_one_le_left (sq_nonneg _) (by
          have := kSqN_nonneg p; simp only [pow_one]; linarith)) hd) hd)
  have v2 : √(normL2SqN (veeAct Vee X)) ≤ √Cv * x := by
    rw [← Real.sqrt_mul hCv]; exact Real.sqrt_le_sqrt (hv X hX).2
  have v3 : √(normL2SqN (veeAct Vee Y)) ≤ √Cv * y := by
    rw [← Real.sqrt_mul hCv]; exact Real.sqrt_le_sqrt (hv Y hY).2
  have e2 : √(1 + K) * √(2 * (1 + K)) = √(2 * (1 + K) ^ 2) := by
    rw [← Real.sqrt_mul (by linarith)]; ring_nf
  rw [rgQf, rgQf, show ∀ a b c d : ℝ, a + b - (c + d) = (a - c) + (b - d) from
    fun a b c d => by ring]
  refine (abs_add_le _ _).trans ?_
  have t1 := hkin.trans (mul_le_mul k1 k2 (Real.sqrt_nonneg _) (by positivity))
  have t2 := hvee.trans (mul_le_mul v1 (add_le_add v2 v3) (by positivity) ha0)
  calc _ ≤ √(1 + K) * a * (√(2 * (1 + K)) * (x + y)) + a * (√Cv * x + √Cv * y) :=
        add_le_add t1 t2
    _ = (√(1 + K) * √(2 * (1 + K)) + √Cv) * a * (x + y) := by ring
    _ = _ := by rw [e2]

/-- `Q` is continuous on `H¹`. -/
theorem rg_Qf_tendsto {K : ℝ} (hK : 0 ≤ K) {α : Type*} {F : Filter α} {X : α → Wf N D}
    {X₀ : Wf N D} (hX : ∀ᶠ a in F, MemHsN 1 (X a)) (hX₀ : MemHsN 1 X₀)
    (h : Tendsto (fun a => normHsSqN 1 (X a - X₀)) F (𝓝 0)) :
    Tendsto (fun a => rgQf Vee K (X a)) F (𝓝 (rgQf Vee K X₀)) := by
  obtain ⟨C, hC, hL⟩ := rg_Qf_lip hVee (N := N) hK
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set n0 := normHsSqN 1 X₀
  have hlim : Tendsto (fun a => C * √(normHsSqN 1 (X a - X₀))
      * (√(2 * normHsSqN 1 (X a - X₀) + 2 * n0) + √n0)) F (𝓝 0) := by
    have h1 : Tendsto (fun a => √(normHsSqN 1 (X a - X₀))) F (𝓝 0) := by
      simpa using h.sqrt
    have h2 : Tendsto (fun a => √(2 * normHsSqN 1 (X a - X₀) + 2 * n0) + √n0) F
        (𝓝 (√(2 * 0 + 2 * n0) + √n0)) :=
      (((h.const_mul 2).add_const (2 * n0)).sqrt).add_const _
    simpa using (h1.const_mul C).mul h2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hX] with a ha
  have hw : ∀ p : Fin N → Mom D, 0 ≤ 1 + kSqN p ^ 1 := fun p => by
    have := kSqN_nonneg p; positivity
  have hb := tsum_weighted_le hw ha hX₀ (summable_weighted_sub hw ha hX₀)
  have hsa : √(normHsSqN 1 (X a)) ≤ √(2 * normHsSqN 1 (X a - X₀) + 2 * n0) :=
    Real.sqrt_le_sqrt (by
      have hb' : normHsSqN 1 (X a) ≤ 2 * n0 + 2 * normHsSqN 1 (X a - X₀) := hb
      linarith)
  rw [Real.norm_eq_abs]
  refine (hL (X a) X₀ ha hX₀).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add hsa le_rfl) (by positivity)

end NeZero

/-! ## Removing the truncation at fixed time -/

section NeZero

variable [NeZero N]

omit [NeZero N] in
/-- `‖X‖²_{H¹₂} = ‖X‖²_{H¹} + ‖|𝒫|²X‖²_{H¹}`. -/
theorem rg_normH12Sq_eq {X : Wf N D} (hX : MemH12 X) :
    MemHsN 1 X ∧ MemHsN 1 (rgMul rgP2 X) ∧
      normH12Sq X = normHsSqN 1 X + normHsSqN 1 (rgMul rgP2 X) := by
  have e : ∀ p, (1 + kSq (totalMom p) ^ 2) * (1 + kSqN p) * ‖X p‖ ^ 2
      = (1 + kSqN p ^ 1) * ‖X p‖ ^ 2 + (1 + kSqN p ^ 1) * ‖rgMul rgP2 X p‖ ^ 2 := fun p => by
    simp only [rgMul, rgP2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      pow_one]
    ring
  have h1 : MemHsN 1 X := Summable.of_nonneg_of_le (fun p => mul_nonneg (by
      have := kSqN_nonneg p; positivity) (sq_nonneg _)) (fun p => by
    rw [e]
    exact le_add_of_nonneg_right (mul_nonneg (by have := kSqN_nonneg p; positivity)
      (sq_nonneg _))) hX
  have h2 : MemHsN 1 (rgMul rgP2 X) := Summable.of_nonneg_of_le (fun p => mul_nonneg (by
      have := kSqN_nonneg p; positivity) (sq_nonneg _)) (fun p => by
    have := e p
    have : 0 ≤ (1 + kSqN p ^ 1) * ‖X p‖ ^ 2 := mul_nonneg (by
      have := kSqN_nonneg p; positivity) (sq_nonneg _)
    linarith) hX
  refine ⟨h1, h2, ?_⟩
  rw [normH12Sq, tsum_congr e, h1.tsum_add h2]
  rfl

omit [NeZero N] in
/-- **`b_M Ψ → |𝒫|²Ψ` in `H¹`** as `M → ∞`, for `Ψ ∈ H¹₂` (dominated convergence). -/
theorem rg_bM_tendsto {Ψ : Wf N D} (hΨ : MemH12 Ψ) :
    Tendsto (fun n : ℕ => normHsSqN 1 (rgMul (rgB n) Ψ - rgMul rgP2 Ψ)) atTop (𝓝 0) := by
  have hb : ∀ (n : ℕ) p, (1 + kSqN p ^ 1) * ‖(rgMul (rgB n) Ψ - rgMul rgP2 Ψ) p‖ ^ 2
      = (1 + kSqN p) * (kSq (totalMom p) - rgB n (totalMom p)) ^ 2 * ‖Ψ p‖ ^ 2 := by
    intro n p
    simp only [rgMul, rgP2, Pi.sub_apply, ← sub_mul, norm_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, pow_one]
    ring
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (n : ℕ) p => (1 + kSqN p ^ 1) * ‖(rgMul (rgB n) Ψ - rgMul rgP2 Ψ) p‖ ^ 2)
    (g := fun _ => (0 : ℝ)) (bound := fun p => (1 + kSq (totalMom p) ^ 2) * (1 + kSqN p)
      * ‖Ψ p‖ ^ 2) hΨ (fun p => ?_) (Eventually.of_forall fun n p => ?_)
  · simpa [normHsSqN] using hlim
  · -- eventually `b_n(P) = |P|²`
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (√(kSq (totalMom p)))
    filter_upwards [eventually_ge_atTop n₀] with n hn
    rw [hb, rgB, min_eq_left]
    · simp
    · have h1 : √(kSq (totalMom p)) ≤ n := hn₀.trans (by exact_mod_cast hn)
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (kSq_nonneg _)] at this
  · rw [hb, Real.norm_eq_abs, abs_of_nonneg (by have := kSqN_nonneg p; positivity)]
    have h0 : 0 ≤ kSq (totalMom p) - rgB n (totalMom p) := by
      have := rgB_le (n : ℝ) (totalMom p); linarith
    have h1 : kSq (totalMom p) - rgB n (totalMom p) ≤ kSq (totalMom p) := by
      have := rgB_nonneg (n : ℝ) (totalMom p); linarith
    have h2 := pow_le_pow_left₀ h0 h1 2
    have h3 : 0 ≤ (1 + kSqN p) * ‖Ψ p‖ ^ 2 := mul_nonneg (by
      have := kSqN_nonneg p; linarith) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]

omit [NeZero N] in
/-- `‖|𝒫|² X‖²₂ ≤ N² ‖X‖²_{H²}`. -/
theorem rg_P2_L2 {X : Wf N D} (hX : MemHsN 2 X) :
    MemL2N (rgMul rgP2 X) ∧ normL2SqN (rgMul rgP2 X) ≤ (N : ℝ) ^ 2 * normHsSqN 2 X := by
  have hle : ∀ p, ‖rgMul rgP2 X p‖ ^ 2 ≤ (N : ℝ) ^ 2 * ((1 + kSqN p ^ 2) * ‖X p‖ ^ 2) := by
    intro p
    simp only [rgMul, rgP2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have h1 := kSq_totalMom_le p
    have h0 := kSq_nonneg (totalMom p)
    have h2 : kSq (totalMom p) ^ 2 ≤ ((N : ℝ) * kSqN p) ^ 2 := pow_le_pow_left₀ h0 h1 2
    have h3 : 0 ≤ ‖X p‖ ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h2 h3, sq_nonneg (N : ℝ)]
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle (hX.mul_left _)
  refine ⟨hs, (Summable.tsum_le_tsum hle hs (hX.mul_left _)).trans_eq ?_⟩
  rw [tsum_mul_left]; rfl

variable {Vee : Fn D} (hVee : VeeAssumption Vee)
include hVee

omit hVee in
/-- `‖Φ‖²_{H¹} = Q(Φ) - Re ⟨Φ, V_ee Φ⟩ + (1 - K) ‖Φ‖²₂`. -/
theorem rg_n1_eq_Qf (K : ℝ) {Φ : Wf N D} (hΦ : MemHsN 1 Φ) :
    normHsSqN 1 Φ = rgQf Vee K Φ - (innerN Φ (veeAct Vee Φ)).re + (1 - K) * normL2SqN Φ := by
  have hΦ2 : MemL2N Φ := Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun p => le_mul_of_one_le_left (sq_nonneg _) (by
      have := kSqN_nonneg p; simp only [pow_one]; linarith)) hΦ
  have hk : Summable fun p => (kSqN p + K) * ‖Φ p‖ ^ 2 :=
    (hΦ.add (hΦ2.mul_left (K - 1))).congr fun p => by simp only [pow_one]; ring
  rw [rgQf, normL2SqN, normHsSqN, ← tsum_mul_left]
  have : ∑' p, (1 + kSqN p ^ 1) * ‖Φ p‖ ^ 2
      = ∑' p, ((kSqN p + K) * ‖Φ p‖ ^ 2 + (1 - K) * ‖Φ p‖ ^ 2) :=
    tsum_congr fun p => by simp only [pow_one]; ring
  rw [this, hk.tsum_add (hΦ2.mul_left _)]
  ring

/-- **Continuity of `Q(|𝒫|²Ψ(t))`, quantitatively**: passing to `M → ∞` in the uniform Lipschitz
bound of `E^M = Q(Ψ) + Q(b_M Ψ)`. -/
theorem rg_QP2_lip {K : ℝ} (hK : 0 ≤ K) {T : ℝ} {Ψ : ℝ → Wf N D} {L : ℝ}
    (hH2 : ∀ t ∈ Icc 0 T, MemHsN 2 (Ψ t)) (hH12 : ∀ t ∈ Icc 0 T, MemH12 (Ψ t))
    (hL : ∀ M ≥ 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      |rgEM Vee K M (Ψ t) - rgEM Vee K M (Ψ s)| ≤ L * |t - s|)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |rgQf Vee K (rgMul rgP2 (Ψ s)) - rgQf Vee K (rgMul rgP2 (Ψ t))|
      ≤ L * |s - t| + |rgQf Vee K (Ψ s) - rgQf Vee K (Ψ t)| := by
  have hlim : ∀ r ∈ Icc 0 T, Tendsto (fun n : ℕ => rgQf Vee K (rgMul (rgB n) (Ψ r))) atTop
      (𝓝 (rgQf Vee K (rgMul rgP2 (Ψ r)))) := fun r hr =>
    rg_Qf_tendsto hVee hK (Eventually.of_forall fun n =>
      (ne_memHsN_one (rg_memHsN_rgMul_b 2 n (hH2 r hr))).1)
      (rg_normH12Sq_eq (hH12 r hr)).2.1 (rg_bM_tendsto (hH12 r hr))
  have h := ((hlim s hs).sub (hlim t ht)).abs
  refine le_of_tendsto h (Eventually.of_forall fun n => ?_)
  have hn := hL n (Nat.cast_nonneg n) t ht s hs
  rw [rg_EM_eq hVee K n (hH2 s hs), rg_EM_eq hVee K n (hH2 t ht)] at hn
  calc |rgQf Vee K (rgMul (rgB n) (Ψ s)) - rgQf Vee K (rgMul (rgB n) (Ψ t))|
      = |(rgQf Vee K (Ψ s) + rgQf Vee K (rgMul (rgB n) (Ψ s))
          - (rgQf Vee K (Ψ t) + rgQf Vee K (rgMul (rgB n) (Ψ t))))
        - (rgQf Vee K (Ψ s) - rgQf Vee K (Ψ t))| := by congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by linarith [hn]

/-- **The `H¹` norm of `|𝒫|²Ψ(t)` is continuous** (from `Q(|𝒫|²Ψ)` continuous and the continuity
of the lower-order parts in `L²`). -/
theorem rg_P2_norm_tendsto {K : ℝ} (hK : 0 ≤ K) {T : ℝ} {Ψ : ℝ → Wf N D} {B L : ℝ}
    (hc : ContHsN 2 Ψ T) (hB : ∀ t ∈ Icc 0 T, MemH12 (Ψ t) ∧ normH12Sq (Ψ t) ≤ B)
    (hL : ∀ M ≥ 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      |rgEM Vee K M (Ψ t) - rgEM Vee K M (Ψ s)| ≤ L * |t - s|) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun s => normL2SqN (rgMul rgP2 (Ψ s) - rgMul rgP2 (Ψ t))) (𝓝[Icc 0 T] t) (𝓝 0) ∧
    Tendsto (fun s => normHsSqN 1 (rgMul rgP2 (Ψ s))) (𝓝[Icc 0 T] t)
      (𝓝 (normHsSqN 1 (rgMul rgP2 (Ψ t)))) := by
  obtain ⟨Cv, hCv, hv⟩ := ne_veeAct_bound (N := N) hVee
  set F := 𝓝[Icc 0 T] t
  have hin : ∀ᶠ s in F, s ∈ Icc 0 T := self_mem_nhdsWithin
  set Φ : ℝ → Wf N D := fun s => rgMul rgP2 (Ψ s) with hΦ
  have hH2 := hc.1
  have hΦ1 : ∀ s ∈ Icc 0 T, MemHsN 1 (Φ s) := fun s hs => (rg_normH12Sq_eq (hB s hs).1).2.1
  have hΦB : ∀ s ∈ Icc 0 T, normHsSqN 1 (Φ s) ≤ B := fun s hs => by
    have := (rg_normH12Sq_eq (hB s hs).1).2.2
    have := (hB s hs).2
    have := ne_normHsSqN_nonneg 1 (Ψ s)
    simp only [hΦ]; linarith
  have hl2 : ∀ Z : Wf N D, MemHsN 1 Z → MemL2N Z ∧ normL2SqN Z ≤ normHsSqN 1 Z := fun Z hZ => by
    have hle : ∀ p, ‖Z p‖ ^ 2 ≤ (1 + kSqN p ^ 1) * ‖Z p‖ ^ 2 := fun p =>
      le_mul_of_one_le_left (sq_nonneg _) (by have := kSqN_nonneg p; simp only [pow_one]; linarith)
    have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hZ
    exact ⟨hs, Summable.tsum_le_tsum hle hs hZ⟩
  -- `L²` convergence of `Φ`
  have hd2 := hc.2 t ht
  have hΦL2 : Tendsto (fun s => normL2SqN (Φ s - Φ t)) F (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => ne_normL2SqN_nonneg _) ?_
      (by simpa using hd2.const_mul ((N : ℝ) ^ 2))
    filter_upwards [hin] with s hs
    simp only [hΦ]
    rw [← rgMul_sub]
    exact (rg_P2_L2 (ne_memHsN_sub (hH2 s hs) (hH2 t ht))).2
  have hsq : Tendsto (fun s => √(normL2SqN (Φ s - Φ t))) F (𝓝 0) := by simpa using hΦL2.sqrt
  refine ⟨hΦL2, ?_⟩
  -- `Q(Φ)` converges
  have hd1 : Tendsto (fun s => normHsSqN 1 (Ψ s - Ψ t)) F (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => ne_normHsSqN_nonneg _ _) ?_
      (by simpa using hd2.const_mul 2)
    filter_upwards [hin] with s hs
    exact (ne_memHsN_one (ne_memHsN_sub (hH2 s hs) (hH2 t ht))).2
  have hQΨ := rg_Qf_tendsto hVee hK (hin.mono fun s hs => (ne_memHsN_one (hH2 s hs)).1)
    (ne_memHsN_one (hH2 t ht)).1 hd1
  have hQΦ : Tendsto (fun s => rgQf Vee K (Φ s)) F (𝓝 (rgQf Vee K (Φ t))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun s => L * |s - t| + |rgQf Vee K (Ψ s) - rgQf Vee K (Ψ t)|) F
        (𝓝 0) := by
      have h1 : Tendsto (fun s => L * |s - t|) F (𝓝 0) := by
        have : Tendsto (fun s : ℝ => |s - t|) F (𝓝 0) := by
          have h0 : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) :=
            (continuous_sub_right t).tendsto' t 0 (by simp)
          simpa using (h0.abs).mono_left nhdsWithin_le_nhds
        simpa using this.const_mul L
      have h2 : Tendsto (fun s => |rgQf Vee K (Ψ s) - rgQf Vee K (Ψ t)|) F (𝓝 0) := by
        simpa using (hQΨ.sub_const (rgQf Vee K (Ψ t))).abs
      simpa using h1.add h2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hin] with s hs
    rw [Real.norm_eq_abs]
    exact rg_QP2_lip hVee hK hH2 (fun r hr => (hB r hr).1) hL hs ht
  -- the `V_ee` part converges
  have hVt : Tendsto (fun s => (innerN (Φ s) (veeAct Vee (Φ s))).re) F
      (𝓝 (innerN (Φ t) (veeAct Vee (Φ t))).re) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [zero_mul] using hsq.mul_const (2 * √(Cv * B)))
    filter_upwards [hin] with s hs
    rw [Real.norm_eq_abs]
    refine (rg_vee_diff hVee (hΦ1 s hs) (hΦ1 t ht)).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    have b1 : √(normL2SqN (veeAct Vee (Φ s))) ≤ √(Cv * B) :=
      Real.sqrt_le_sqrt ((hv _ (hΦ1 s hs)).2.trans (mul_le_mul_of_nonneg_left (hΦB s hs) hCv))
    have b2 : √(normL2SqN (veeAct Vee (Φ t))) ≤ √(Cv * B) :=
      Real.sqrt_le_sqrt ((hv _ (hΦ1 t ht)).2.trans (mul_le_mul_of_nonneg_left (hΦB t ht) hCv))
    linarith
  -- the `L²` norm converges
  have hw1 : ∀ p : Fin N → Mom D, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hNt : Tendsto (fun s => normL2SqN (Φ s)) F (𝓝 (normL2SqN (Φ t))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [zero_mul] using hsq.mul_const (√(4 * B)))
    filter_upwards [hin] with s hs
    have h := rg_sq_diff hw1 (X := Φ s) (Y := Φ t)
      (Summable.congr (hl2 _ (hΦ1 s hs)).1 fun p => (one_mul _).symm)
      (Summable.congr (hl2 _ (hΦ1 t ht)).1 fun p => (one_mul _).symm)
    simp only [one_mul] at h
    rw [Real.norm_eq_abs]
    refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    have := (hl2 _ (hΦ1 s hs)).2.trans (hΦB s hs)
    have := (hl2 _ (hΦ1 t ht)).2.trans (hΦB t ht)
    change 2 * normL2SqN (Φ s) + 2 * normL2SqN (Φ t) ≤ 4 * B
    linarith
  -- conclusion
  have hlim := (hQΦ.sub hVt).add (hNt.const_mul (1 - K))
  rw [← rg_n1_eq_Qf (Vee := Vee) K (hΦ1 t ht)] at hlim
  refine hlim.congr' ?_
  filter_upwards [hin] with s hs
  exact (rg_n1_eq_Qf (Vee := Vee) K (hΦ1 s hs)).symm

/-- **Continuity in `H¹₂`** from the uniform bounds of `rg_uniform`: `Ψ ∈ C⁰H²`, bounded in
`H¹₂`, with `E^M(Ψ(t))` Lipschitz uniformly in `M`, lies in `C⁰([0,T]; H¹₂)`. -/
theorem rg_contH12_of {K : ℝ} (hK : 0 ≤ K) {T : ℝ} {Ψ : ℝ → Wf N D} {B L : ℝ}
    (hc : ContHsN 2 Ψ T) (hB : ∀ t ∈ Icc 0 T, MemH12 (Ψ t) ∧ normH12Sq (Ψ t) ≤ B)
    (hL : ∀ M ≥ 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      |rgEM Vee K M (Ψ t) - rgEM Vee K M (Ψ s)| ≤ L * |t - s|) : ContH12 Ψ T := by
  refine ⟨fun t ht => (hB t ht).1, fun t ht => ?_⟩
  obtain ⟨hL2, hnorm⟩ := rg_P2_norm_tendsto hVee hK hc hB hL ht
  set F := 𝓝[Icc 0 T] t
  have hin : ∀ᶠ s in F, s ∈ Icc 0 T := self_mem_nhdsWithin
  set Φ : ℝ → Wf N D := fun s => rgMul rgP2 (Ψ s) with hΦ
  have hΦ1 : ∀ s ∈ Icc 0 T, MemHsN 1 (Φ s) := fun s hs => (rg_normH12Sq_eq (hB s hs).1).2.1
  -- coefficientwise convergence
  have hcoef : ∀ p, Tendsto (fun s => Φ s p) F (𝓝 (Φ t p)) := by
    intro p
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using hL2.sqrt)
    filter_upwards [hin] with s hs
    have hm : MemL2N (Φ s - Φ t) := by
      simp only [hΦ]; rw [← rgMul_sub]
      exact (rg_P2_L2 (ne_memHsN_sub (hc.1 s hs) (hc.1 t ht))).1
    have h1 : ‖(Φ s - Φ t) p‖ ^ 2 ≤ normL2SqN (Φ s - Φ t) :=
      hm.le_tsum p (fun _ _ => sq_nonneg _)
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (norm_nonneg _)] at h2
  have hw : ∀ p : Fin N → Mom D, 0 ≤ 1 + kSqN p ^ 1 := fun p => by
    have := kSqN_nonneg p; positivity
  have hpair s (hs : s ∈ Icc 0 T) : MemHsN 1 (Φ s) ∧ normHsSqN 1 (Φ s) ≤ B := by
    refine ⟨hΦ1 s hs, ?_⟩
    have bound := (hB s hs).2
    rw [(rg_normH12Sq_eq (hB s hs).1).2.2] at bound
    linarith [ne_normHsSqN_nonneg 1 (Ψ s)]
  have hRR := ForMathlib.weighted_tendsto_strong_of_norm hw (f := Φ) (g := Φ t)
    (hin.mono fun s hs => hpair s hs) (hΦ1 t ht) hcoef hnorm
  -- the difference in `H¹`
  have hd1 : Tendsto (fun s => normHsSqN 1 (Ψ s - Ψ t)) F (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => ne_normHsSqN_nonneg _ _) ?_
      (by simpa using (hc.2 t ht).const_mul 2)
    filter_upwards [hin] with s hs
    exact (ne_memHsN_one (ne_memHsN_sub (hc.1 s hs) (hc.1 t ht))).2
  have hsum := hd1.add hRR
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hin] with s hs
  have hm : MemH12 (Ψ s - Ψ t) := summable_weighted_sub (w := fun p =>
    (1 + kSq (totalMom p) ^ 2) * (1 + kSqN p)) (fun p => mul_nonneg (by positivity)
      (by have := kSqN_nonneg p; linarith)) (hB s hs).1 (hB t ht).1
  rw [(rg_normH12Sq_eq hm).2.2, rgMul_sub]
  rfl

end NeZero

/-! ## Lemma 3.12 -/

section Main

variable [NeZero N] {Vee : Fn D} {fermionic : Bool} {Ψ₀ : Wf N D} {ρ ρ' ρ'' : ℝ → Fn D}
  {T c : ℝ}

/-- **Lemma 3.12, the former input `regularity`**: for `D ≤ 3`, Assumption 2.1 and the data of
Theorem 2.6, a solution `Ψ ∈ C⁰([0,T'']; H²) ∩ C¹([0,T'']; L²)` of `i∂ₜΨ = H_W Ψ`,
`Ψ(0) = Ψ₀`, with `W` real and bounded in `H²` and density `ρ`, lies in `C⁰([0,T'']; H¹₂)`. -/
theorem DensityData.regularity (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∀ T'' ∈ Ioc 0 T, ∀ (W : ℝ → Fn D) (Ψ : ℝ → Wf N D),
    BddHs 2 W T'' → (∀ t ∈ Icc 0 T'', IsReal (W t)) → IsSolution Vee W Ψ₀ T'' Ψ →
    (∀ t ∈ Icc 0 T'', density (Ψ t) = ρ t) → ContH12 Ψ T'' := by
  intro T'' hT'' W Ψ hWb hWr hsol hdens
  have hpos : 0 < T'' := hT''.1
  have hsub : Icc 0 T'' ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT''.2
  obtain ⟨hρ4, hd1ρ, hρ'c, -, -⟩ := hdata.mem_D
  obtain ⟨BW, hBW⟩ := hWb
  -- the continuity equation: `∇·j_Ψ = -∂ₜρ`
  have hdivEq : ∀ t ∈ Icc 0 T'', divCurrent (Ψ t) = -ρ' t := by
    intro t ht
    funext m
    have h1 := continuity_equation hD hVee (fun u hu => ⟨hWr u hu,
      memHs_mono (by norm_num) (hBW u hu).1⟩) hsol m t ht
    have h2 : HasDerivWithinAt (fun u => ρ u m) (ρ' t m) (Icc 0 T'') t :=
      (hasDerivWithinAt_coeff hd1ρ (fun u hu => memHs_mono (by norm_num) (hρ4.1 u hu)) m t
        (hsub ht)).mono hsub
    have h1' : HasDerivWithinAt (fun u => ρ u m) (-divCurrent (Ψ t) m) (Icc 0 T'') t :=
      h1.congr (fun u hu => (congrFun (hdens u hu) m).symm) (congrFun (hdens t ht) m).symm
    have := (uniqueDiffOn_Icc hpos t ht).eq_deriv _ h1' h2
    simp only [Pi.neg_apply]
    linear_combination -this
  have hdiv : ∃ B, ∀ t ∈ Icc 0 T'', MemHs 2 (divCurrent (Ψ t)) ∧
      normHsSq 2 (divCurrent (Ψ t)) ≤ B := by
    obtain ⟨B, hB⟩ := ContHs.bdd hρ'c
    refine ⟨B, fun t ht => ?_⟩
    rw [hdivEq t ht]
    refine ⟨(hB t (hsub ht)).1.neg, ?_⟩
    have e : normHsSq 2 (-ρ' t) = normHsSq 2 (ρ' t) := by simp [normHsSq, norm_neg]
    rw [e]
    exact (hB t (hsub ht)).2
  obtain ⟨K, hK, B, L, hB, hL⟩ := rg_uniform hVee hD hpos.le hsol ⟨BW, hBW⟩ hWr hdata.symm
    hdata.mem_H12 hdiv
  exact rg_contH12_of hVee hK hsol.1 hB hL

end Main

end DFT.Continuum.Torus.TimeDependent.Density
