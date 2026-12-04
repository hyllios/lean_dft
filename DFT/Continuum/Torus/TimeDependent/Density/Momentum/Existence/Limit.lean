/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.Uniform
import ForMathlib.Analysis.Fourier.TorusSobolevBounds

/-!
# Passing to the limit in the regularized equations (Lemma 3.9)

Tools for the limit `Ψ` of a subsequence of the regularized solutions (Lemma 3.9 of
arXiv:2611.22942), stated abstractly:

* `nx_tendsto_qPsi`, `nx_isSymm_of_tendsto` (with `nx_isReal_of_tendsto` of
  `ForMathlib/Analysis/Fourier/TorusSobolevBounds.lean`): `Q_Ψ` converges
  coefficientwise under `H¹` convergence with bounded `H¹₂` norms, and reality and
  (anti)symmetry pass to coefficientwise limits;
* `nx_coeff_ham_le`: one coefficient of `H_W a - H_U b` is controlled by `‖a - b‖₂` and
  `‖W - U‖₂`;
* `nx_diffquot_le`: if finite-dimensional curves `ψ_k` (in `ℂ^{S_k}`, with `S_k` exhausting the
  momenta) converge coefficientwise to `Ψ` and their derivatives converge coefficientwise
  uniformly in time to `g`, then `‖Ψ(t) - Ψ(s) - (t - s) g(s)‖²₂ ≤ δ |t - s|²` whenever
  `‖g(u) - g(s)‖²₂ ≤ δ` between `s` and `t` (a mean-value inequality on finite sets of momenta,
  in place of the Duhamel/integral formulation of the paper);
* `nx_hasDerivL2N_of`: hence `∂ₜΨ = g` in `L²` when `g ∈ C⁰([0,T]; L²)`.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology Metric
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## Norm comparisons -/

/-- `‖Φ‖²₂ ≤ ‖Φ‖²_{H¹₁}`. -/
theorem nx_normL2SqN_le_H11 {Φ : Wf N D} (hΦ : NxH11 Φ) : normL2SqN Φ ≤ normH11Sq Φ := by
  have hle : ∀ p, ‖Φ p‖ ^ 2 ≤ (1 + kSq (totalMom p)) * (1 + kSqN p) * ‖Φ p‖ ^ 2 := fun p =>
    le_mul_of_one_le_left (sq_nonneg _) (by
      have := kSq_nonneg (totalMom p); have := kSqN_nonneg p; nlinarith)
  exact Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hΦ) hΦ

/-- `‖Φ‖²_{H¹} ≤ ‖Φ‖²_{H¹₁}`. -/
theorem nx_H1_le_H11 {Φ : Wf N D} (hΦ : NxH11 Φ) : normHsSqN 1 Φ ≤ normH11Sq Φ := by
  have hle : ∀ p, (1 + kSqN p ^ 1) * ‖Φ p‖ ^ 2
      ≤ (1 + kSq (totalMom p)) * (1 + kSqN p) * ‖Φ p‖ ^ 2 := fun p => by
    have := kSq_nonneg (totalMom p); have := kSqN_nonneg p
    have := sq_nonneg ‖Φ p‖
    have h5 : 0 ≤ kSq (totalMom p) * ((1 + kSqN p) * ‖Φ p‖ ^ 2) := by positivity
    simp only [pow_one]; nlinarith
  exact Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun p => mul_nonneg
    (by have := kSqN_nonneg p; positivity) (sq_nonneg _)) hle hΦ) hΦ

/-- `H¹₂ ⊂ H¹₁`, `‖Φ‖²_{H¹₁} ≤ 2 ‖Φ‖²_{H¹₂}`. -/
theorem nx_H11_le_H12 {Φ : Wf N D} (hΦ : MemH12 Φ) : NxH11 Φ ∧ normH11Sq Φ ≤ 2 * normH12Sq Φ := by
  have hle : ∀ p, (1 + kSq (totalMom p)) * (1 + kSqN p) * ‖Φ p‖ ^ 2
      ≤ 2 * ((1 + kSq (totalMom p) ^ 2) * (1 + kSqN p) * ‖Φ p‖ ^ 2) := fun p => by
    have h1 := kSq_nonneg (totalMom p); have h2 := kSqN_nonneg p
    have h3 := sq_nonneg ‖Φ p‖
    have h4 : 1 + kSq (totalMom p) ≤ 2 * (1 + kSq (totalMom p) ^ 2) := by
      nlinarith [sq_nonneg (kSq (totalMom p) - 1)]
    have h5 : 0 ≤ (1 + kSqN p) * ‖Φ p‖ ^ 2 := by positivity
    nlinarith
  have hs : NxH11 Φ := Summable.of_nonneg_of_le (fun p => by
    have := kSq_nonneg (totalMom p); have := kSqN_nonneg p; positivity) hle (hΦ.mul_left 2)
  refine ⟨hs, (Summable.tsum_le_tsum hle hs (hΦ.mul_left 2)).trans_eq ?_⟩
  rw [tsum_mul_left]; rfl

/-- `‖r Φ‖²₂ = r² ‖Φ‖²₂` for real `r`. -/
theorem nx_normL2SqN_rsmul (r : ℝ) (Φ : Wf N D) : normL2SqN (r • Φ) = r ^ 2 * normL2SqN Φ := by
  rw [normL2SqN, normL2SqN, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-! ## Coefficientwise limits -/

/-- (Anti)symmetry passes to coefficientwise limits. -/
theorem nx_isSymm_of_tendsto {fermionic : Bool} {f : ℕ → Wf N D} {g : Wf N D}
    (hf : ∀ᶠ k in atTop, IsSymm fermionic (f k))
    (h : ∀ p, Tendsto (fun k => f k p) atTop (𝓝 (g p))) : IsSymm fermionic g := fun σ p => by
  have h2 : Tendsto (fun k => f k (p ∘ σ)) atTop
      (𝓝 ((if fermionic then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1) * g p)) := by
    refine ((h p).const_mul _).congr' ?_
    filter_upwards [hf] with k hk
    exact (hk σ p).symm
  exact tendsto_nhds_unique (h (p ∘ σ)) h2

variable [NeZero N]

/-- **`Q_Ψ` converges coefficientwise** under `H¹` convergence with bounded `H¹₂` norms. -/
theorem nx_tendsto_qPsi (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) {a : ℕ → Wf N D}
    {b : Wf N D} {B : ℝ} (ha : ∀ k, MemH12 (a k) ∧ normH12Sq (a k) ≤ B) (hb : MemH12 b)
    (hbB : normH12Sq b ≤ B) (hconv : Tendsto (fun k => normHsSqN 1 (a k - b)) atTop (𝓝 0)) :
    ∀ m, Tendsto (fun k => qPsi Vee (a k) m) atTop (𝓝 (qPsi Vee b m)) := by
  obtain ⟨C, hC, hQ⟩ := ne_qPsi_dual (N := N) hD hVee
  intro m
  have hw : 0 < ((1 + kSq m) ^ 2)⁻¹ := by have := kSq_nonneg m; positivity
  have hbd : ∀ k, ‖qPsi Vee (a k) m - qPsi Vee b m‖ ^ 2
      ≤ (1 + kSq m) ^ 2 * (C * (2 * B) * normHsSqN 1 (a k - b)) := by
    intro k
    obtain ⟨hs, hle⟩ := hQ (a k) b (ha k).1 hb
    have h1 := hs.le_tsum m (fun _ _ => mul_nonneg (inv_nonneg.2 (by positivity))
      (sq_nonneg _))
    have h2 : C * normHsSqN 1 (a k - b) * (normH12Sq (a k) + normH12Sq b)
        ≤ C * (2 * B) * normHsSqN 1 (a k - b) := by
      have := mul_le_mul_of_nonneg_left (by linarith [(ha k).2] :
        normH12Sq (a k) + normH12Sq b ≤ 2 * B) (mul_nonneg hC (ne_normHsSqN_nonneg 1 (a k - b)))
      linarith
    have h3 := (h1.trans hle).trans h2
    have hpos : 0 < (1 + kSq m) ^ 2 := by have := kSq_nonneg m; positivity
    rw [inv_mul_le_iff₀ hpos] at h3
    exact h3
  have hlim : Tendsto (fun k => (1 + kSq m) ^ 2 * (C * (2 * B) * normHsSqN 1 (a k - b)))
      atTop (𝓝 0) := by simpa using (hconv.const_mul (C * (2 * B))).const_mul ((1 + kSq m) ^ 2)
  have hsq : Tendsto (fun k => ‖qPsi Vee (a k) m - qPsi Vee b m‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) hbd hlim
  have hn : Tendsto (fun k => ‖qPsi Vee (a k) m - qPsi Vee b m‖) atTop (𝓝 0) := by
    have := hsq.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  exact tendsto_iff_norm_sub_tendsto_zero.2 hn

omit [NeZero N] in
/-- **One coefficient of `H_W a - H_U b`**. -/
theorem nx_coeff_ham_le {Vee : Fn D} (hVee : VeeAssumption Vee) {W U : Fn D} {a b : Wf N D}
    (hW : MemL2 W) (hU : MemL2 U) (ha : MemL2N a) (hb : MemL2N b) (p : Fin N → Mom D) :
    ‖hamAct Vee W a p - hamAct Vee U b p‖ ≤ kSqN p * √(normL2SqN (a - b))
      + N * (√(normL2Sq (W - U)) * √(normL2SqN a)) + N * (√(normL2Sq U) * √(normL2SqN (a - b)))
      + N * N * (√(∑' q, ‖Vee q‖ ^ 2) * √(normL2SqN (a - b))) := by
  have hab := MemL2N.sub ha hb
  have hWU : MemL2 (W - U) := qb_memL2_sub hW hU
  have e1 : potAct W a - potAct U a = potAct (W - U) a := nx_potAct_sub_left hW hU ha
  have e2 : potAct U a - potAct U b = potAct U (a - b) := (potAct_sub hU ha hb).symm
  have e3 : veeAct Vee a - veeAct Vee b = veeAct Vee (a - b) :=
    (veeAct_sub hVee.summable_sq ha hb).symm
  have key : hamAct Vee W a p - hamAct Vee U b p = (kSqN p : ℂ) * (a - b) p
      + potAct (W - U) a p + potAct U (a - b) p + veeAct Vee (a - b) p := by
    rw [← e1, ← e2, ← e3]
    simp only [hamAct, kinAct, Pi.add_apply, Pi.sub_apply]
    ring
  rw [key]
  have c1 : ‖(kSqN p : ℂ) * (a - b) p‖ ≤ kSqN p * √(normL2SqN (a - b)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kSqN_nonneg p)]
    refine mul_le_mul_of_nonneg_left ?_ (kSqN_nonneg p)
    exact Real.le_sqrt_of_sq_le (nx_norm_coeff_le _ hab p)
  have c2 := nx_norm_coeff_potAct_le hWU ha p
  have c3 := nx_norm_coeff_potAct_le hU hab p
  have c4 := nx_norm_coeff_veeAct_le hVee.summable_sq hab p
  calc _ ≤ ‖(kSqN p : ℂ) * (a - b) p‖ + ‖potAct (W - U) a p‖ + ‖potAct U (a - b) p‖
        + ‖veeAct Vee (a - b) p‖ := norm_add₄_le
    _ ≤ _ := by
      have : ∑' q, ‖(W - U) q‖ ^ 2 = normL2Sq (W - U) := rfl
      have : ∑' q, ‖U q‖ ^ 2 = normL2Sq U := rfl
      simp only [normL2Sq] at *
      linarith

/-! ## The derivative of the limit -/

omit [NeZero N] in
/-- `‖P_F Φ‖² = ∑_{p ∈ F} |Φ̂(p)|²`. -/
theorem nx_norm_res_sq_sum (F : Finset (Fin N → Mom D)) (Φ : Wf N D) :
    ‖nxRes F Φ‖ ^ 2 = ∑ p ∈ F, ‖Φ p‖ ^ 2 := by
  rw [nx_norm_sq_res, normL2SqN, tsum_eq_sum (s := F) fun p hp => by simp [nxProj, hp]]
  exact Finset.sum_congr rfl fun p hp => by simp [nxProj, hp]

omit [NeZero N] in
theorem nxRes_rsmul (F : Finset (Fin N → Mom D)) (r : ℝ) (Φ : Wf N D) :
    nxRes F (r • Φ) = r • nxRes F Φ := by
  have : r • Φ = (r : ℂ) • Φ := by funext p; simp [Complex.real_smul]
  rw [this, nxRes_smul]
  ext i; simp [Complex.real_smul]

/-- The coordinates in `F` of `ext x`, `x ∈ ℂ^S`, as a linear map `ℂ^S → ℂ^F`. -/
noncomputable def nxRF (S F : Finset (Fin N → Mom D)) : NxE S →ₗ[ℂ] NxE F where
  toFun x := nxRes F (nxExt S x)
  map_add' x y := by rw [nxExt_add, nxRes_add]
  map_smul' c x := by rw [nxExt_smul, nxRes_smul]; rfl

omit [NeZero N] in
/-- **Mean-value inequality for the limit**: if `ψ_k ∈ C¹([0,T]; ℂ^{S_k})` converge
coefficientwise to `Ψ`, their derivatives converge coefficientwise uniformly in time to `g`, and
`‖g(u) - g(s)‖²₂ ≤ δ` between `s` and `t`, then `‖Ψ(t) - Ψ(s) - (t-s) g(s)‖²₂ ≤ δ |t-s|²`. -/
theorem nx_diffquot_le {T : ℝ} {S : ℕ → Finset (Fin N → Mom D)}
    {ψ y : ∀ k, ℝ → NxE (S k)} {Ψ g : ℝ → Wf N D}
    (hd : ∀ k, ∀ u ∈ Icc 0 T, HasDerivWithinAt (ψ k) (y k u) (Icc 0 T) u)
    (hc : ∀ u ∈ Icc 0 T, ∀ p, Tendsto (fun k => nxExt (S k) (ψ k u) p) atTop (𝓝 (Ψ u p)))
    (hy : ∀ p, ∀ ε > 0, ∀ᶠ k in atTop, ∀ u ∈ Icc 0 T, ‖nxExt (S k) (y k u) p - g u p‖ ≤ ε)
    (hg : ∀ u ∈ Icc 0 T, MemL2N (g u)) {s t δ : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hδ : ∀ u ∈ uIcc s t, normL2SqN (g u - g s) ≤ δ) :
    normL2SqN (Ψ t - Ψ s - (t - s) • g s) ≤ δ * |t - s| ^ 2 := by
  have hsub : uIcc s t ⊆ Icc 0 T := uIcc_subset_Icc hs ht
  have hδ0 : 0 ≤ δ := (ne_normL2SqN_nonneg _).trans (hδ s left_mem_uIcc)
  refine tsum_le_of_sum_le' (by positivity) fun F => ?_
  have key : ∀ ε > 0, ∑ p ∈ F, ‖(Ψ t - Ψ s - (t - s) • g s) p‖ ^ 2
      ≤ (√(F.card) * ε + √δ) ^ 2 * |t - s| ^ 2 := by
    intro ε hε
    have hev : ∀ᶠ k in atTop,
        ∀ p ∈ F, ∀ u ∈ Icc 0 T, ‖nxExt (S k) (y k u) p - g u p‖ ≤ ε :=
      (Filter.eventually_all_finset F).2 fun p _ => hy p ε hε
    have hbk : ∀ᶠ k in atTop, ∑ p ∈ F,
        ‖(nxExt (S k) (ψ k t) - nxExt (S k) (ψ k s) - (t - s) • g s) p‖ ^ 2
          ≤ (√(F.card) * ε + √δ) ^ 2 * |t - s| ^ 2 := by
      filter_upwards [hev] with k hk
      set L := ((nxRF (S k) F).toContinuousLinearMap).restrictScalars ℝ with hL
      have hLx : ∀ x, L x = nxRes F (nxExt (S k) x) := fun x => rfl
      set Y := nxRes F (g s) with hY
      have hf : ∀ u ∈ uIcc s t, HasDerivWithinAt (fun u => L (ψ k u) - (u - s) • Y)
          (L (y k u) - Y) (uIcc s t) u := by
        intro u hu
        have h1 := L.hasFDerivAt.comp_hasDerivWithinAt u ((hd k u (hsub hu)).mono hsub)
        have h2 : HasDerivWithinAt (fun u : ℝ => (u - s) • Y) ((1 : ℝ) • Y) (uIcc s t) u :=
          ((hasDerivWithinAt_id u _).sub_const s).smul_const Y
        rw [one_smul] at h2
        exact h1.sub h2
      have hb : ∀ u ∈ uIcc s t, ‖L (y k u) - Y‖ ≤ √(F.card) * ε + √δ := by
        intro u hu
        have e : L (y k u) - Y = nxRes F (nxExt (S k) (y k u) - g u) + nxRes F (g u - g s) := by
          rw [hLx, hY, nxRes_sub, nxRes_sub]; abel
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · have h1 : ‖nxRes F (nxExt (S k) (y k u) - g u)‖ ^ 2 ≤ F.card * ε ^ 2 := by
            rw [nx_norm_res_sq_sum]
            have : ∀ p ∈ F, ‖(nxExt (S k) (y k u) - g u) p‖ ^ 2 ≤ ε ^ 2 := fun p hp =>
              pow_le_pow_left₀ (norm_nonneg _) (hk p hp u (hsub hu)) 2
            refine (Finset.sum_le_sum this).trans ?_
            rw [Finset.sum_const, nsmul_eq_mul]
          have h2 := Real.abs_le_sqrt h1
          rwa [abs_of_nonneg (norm_nonneg _), Real.sqrt_mul (by positivity),
            Real.sqrt_sq hε.le] at h2
        · have h1 := (nx_norm_res_le (S := F) (MemL2N.sub (hg u (hsub hu)) (hg s hs))).trans
            (hδ u hu)
          have h2 := Real.abs_le_sqrt h1
          rwa [abs_of_nonneg (norm_nonneg _)] at h2
      have hmv := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hf hb
        left_mem_uIcc right_mem_uIcc
      have e2 : (L (ψ k t) - (t - s) • Y) - (L (ψ k s) - (s - s) • Y)
          = nxRes F (nxExt (S k) (ψ k t) - nxExt (S k) (ψ k s) - (t - s) • g s) := by
        rw [hLx, hLx, hY, nxRes_sub, nxRes_sub, nxRes_rsmul, sub_self, zero_smul, sub_zero]; abel
      rw [e2, Real.norm_eq_abs] at hmv
      rw [← nx_norm_res_sq_sum]
      have h0 : 0 ≤ ‖nxRes F (nxExt (S k) (ψ k t) - nxExt (S k) (ψ k s) - (t - s) • g s)‖ :=
        norm_nonneg _
      have := pow_le_pow_left₀ h0 hmv 2
      rwa [mul_pow] at this
    have hlim : Tendsto (fun k => ∑ p ∈ F,
        ‖(nxExt (S k) (ψ k t) - nxExt (S k) (ψ k s) - (t - s) • g s) p‖ ^ 2) atTop
        (𝓝 (∑ p ∈ F, ‖(Ψ t - Ψ s - (t - s) • g s) p‖ ^ 2)) := by
      refine tendsto_finsetSum _ fun p _ => ?_
      have h := (((hc t ht p).sub (hc s hs p)).sub
        (tendsto_const_nhds (x := ((t - s) • g s) p))).norm.pow 2
      simpa only [Pi.sub_apply] using h
    exact le_of_tendsto hlim hbk
  have hcont : Tendsto (fun ε : ℝ => (√(F.card) * ε + √δ) ^ 2 * |t - s| ^ 2) (𝓝[>] 0)
      (𝓝 (δ * |t - s| ^ 2)) := by
    have h : Continuous fun ε : ℝ => (√(F.card) * ε + √δ) ^ 2 * |t - s| ^ 2 := by fun_prop
    have h0 := h.tendsto 0
    simp only [mul_zero, zero_add, Real.sq_sqrt hδ0] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

omit [NeZero N] in
/-- **`∂ₜΨ = g` in `L²`** from the mean-value inequality and `g ∈ C⁰([0,T]; L²)`. -/
theorem nx_hasDerivL2N_of {T : ℝ} {Ψ g : ℝ → Wf N D} (hg : ContL2N g T)
    (hq : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ δ : ℝ, (∀ u ∈ uIcc s t, normL2SqN (g u - g s) ≤ δ) →
      normL2SqN (Ψ t - Ψ s - (t - s) • g s) ≤ δ * |t - s| ^ 2) : HasDerivL2N Ψ g T := by
  refine ⟨hg.1, fun t ht => ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have h1 := hg.2 t ht
  rw [Metric.tendsto_nhdsWithin_nhds] at h1
  obtain ⟨η, hη, hη'⟩ := h1 (ε / 2) (by positivity)
  refine ⟨η, hη, fun t' ht' hd => ?_⟩
  have ht'I : t' ∈ Icc 0 T := ht'.1
  have hne : t' - t ≠ 0 := sub_ne_zero.2 ht'.2
  have hb : ∀ u ∈ uIcc t t', normL2SqN (g u - g t) ≤ ε / 2 := by
    intro u hu
    have hu' : u ∈ Icc 0 T := uIcc_subset_Icc ht ht'I hu
    have hdu : dist u t < η := by
      rw [Real.dist_eq]; rw [Real.dist_eq] at hd
      exact lt_of_le_of_lt (abs_sub_left_of_mem_uIcc hu) hd
    have := hη' hu' hdu
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ne_normL2SqN_nonneg _)] at this
    exact this.le
  have hq' := hq t ht t' ht'I (ε / 2) hb
  have e : (t' - t)⁻¹ • (Ψ t' - Ψ t) - g t = (t' - t)⁻¹ • (Ψ t' - Ψ t - (t' - t) • g t) := by
    rw [smul_sub (t' - t)⁻¹ (Ψ t' - Ψ t), smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [Real.dist_eq, sub_zero, e, nx_normL2SqN_rsmul,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) (ne_normL2SqN_nonneg _))]
  have hpos : 0 < (t' - t) ^ 2 := by positivity
  calc (t' - t)⁻¹ ^ 2 * normL2SqN (Ψ t' - Ψ t - (t' - t) • g t)
      ≤ (t' - t)⁻¹ ^ 2 * (ε / 2 * |t' - t| ^ 2) := mul_le_mul_of_nonneg_left hq' (by positivity)
    _ = ε / 2 := by rw [sq_abs, inv_pow]; field_simp
    _ < ε := by linarith

end DFT.Continuum.Torus.TimeDependent.Density
