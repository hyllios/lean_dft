/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.Cont
import ForMathlib.Analysis.Fourier.TorusSobolevBounds

/-!
# Lemma 3.9: a solution of the `U_Ψ` equation (2.8)

`DensityData.nls_exists` proves the last former analytic input `nls_exists` (a field of the
former structure `AnalyticInputs`), with exactly the conclusion of that field:
`∃ T' ∈ Ioc 0 T, ∃ Ψ V, IsNLS Vee ρ ρ' ρ'' Ψ₀ T' Ψ V`. With it, `inverse_problem` needs only the
hypotheses of Theorem 2.6.

Proof (Lemmas 3.6–3.9 of arXiv:2611.22942, with the deviations described in the files
`Galerkin.lean`, `Uniform.lean`, `Limit.lean` and
`Cont.lean`): the regularized solutions `Ψ_n` (momentum cutoff `S_n`) are bounded in
`H² ∩ H¹₂` and uniformly `L²`-Lipschitz on a common `[0,T']` (`DensityData.nx_uniform`); a
subsequence converges uniformly in `H¹₁` (`lemma39_compactness`) to `Ψ`. With
`V(t) = V_{Ψ(t)}(t)` (`nxV`) and `U = V - ∇·j_Ψ - ∂ₜρ`, the derivatives of the regularized
solutions converge coefficientwise, uniformly in time, to `g = -i H_U Ψ`, which gives
`∂ₜΨ = g` in `L²` (`nx_diffquot_le`, `nx_hasDerivL2N_of`) once `g ∈ C⁰L²`, i.e. once
`Ψ ∈ C⁰H²` (`nx_contHsN_two`).

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology Metric
open scoped ComplexConjugate

variable {D N : ℕ} [NeZero N] {Vee : Fn D} {fermionic : Bool} {Ψ₀ : Wf N D}
  {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

/-- **Lipschitz bound for `U_Φ(t)`** in `L²`, uniformly in `t ∈ [0,T]`. -/
theorem DensityData.nx_U_lip (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ a b : Wf N D, MemH12 a → MemH12 b → MemHsN 2 a → MemHsN 2 b →
      MemL2 (qPsi Vee a) → MemL2 (qPsi Vee b) → IsReal (qPsi Vee a) → IsReal (qPsi Vee b) →
      normL2Sq (nxU Vee ρ ρ' ρ'' T t a - nxU Vee ρ ρ' ρ'' T t b)
        ≤ C * normH11Sq (a - b) * (normH12Sq a + normH12Sq b) := by
  obtain ⟨CL, hCL, hL⟩ := hdata.nx_V_lip hD hVee
  obtain ⟨CV, -, hV⟩ := hdata.nx_V_spec (Vee := Vee) hD
  obtain ⟨Cj, hCj, hj⟩ := nx_dj_lip (N := N) hD
  refine ⟨2 * CL + 4 * Cj, by positivity, fun t ht a b ha hb ha2 hb2 hQa hQb hra hrb => ?_⟩
  have hcl := nx_clamp_of_mem ht
  have e : nxU Vee ρ ρ' ρ'' T t a - nxU Vee ρ ρ' ρ'' T t b
      = (nxV Vee ρ ρ'' t a - nxV Vee ρ ρ'' t b) - (divCurrent a - divCurrent b) := by
    rw [nxU, nxU, hcl]; abel
  rw [e]
  obtain ⟨ha11, ha11le⟩ := nx_H11_le_H12 ha
  obtain ⟨hb11, hb11le⟩ := nx_H11_le_H12 hb
  have hVa := (hV t ht a ha hQa hra).2.1.1
  have hVb := (hV t ht b hb hQb hrb).2.1.1
  obtain ⟨hdm, hdle⟩ := hj a b ha2 hb2 ha11 hb11
  have h1 := nx_normL2Sq_sub_le2 (hVa.sub hVb).memL2 hdm
  have h2 := hL t ht a b ha hb hQa hQb hra hrb
  have h3 : normHsSqN 1 (a - b) ≤ normH11Sq (a - b) := nx_H1_le_H11 (ha11.sub hb11)
  have h0 : 0 ≤ normH12Sq a + normH12Sq b :=
    add_nonneg (normH12Sq_nonneg' ha) (normH12Sq_nonneg' hb)
  have h4 : CL * normHsSqN 1 (a - b) * (normH12Sq a + normH12Sq b)
      ≤ CL * normH11Sq (a - b) * (normH12Sq a + normH12Sq b) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hCL) h0
  have h5 : Cj * normH11Sq (a - b) * (normH11Sq a + normH11Sq b)
      ≤ Cj * normH11Sq (a - b) * (2 * (normH12Sq a + normH12Sq b)) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCj (normH11Sq_nonneg' _))
  have e2 : (2 * CL + 4 * Cj) * normH11Sq (a - b) * (normH12Sq a + normH12Sq b)
      = 2 * (CL * normH11Sq (a - b) * (normH12Sq a + normH12Sq b))
        + 2 * (Cj * normH11Sq (a - b) * (2 * (normH12Sq a + normH12Sq b))) := by ring
  linarith

/-- `‖H_W a - H_U b‖²₂ ≤ C (‖a-b‖²_{H²} + ‖W-U‖²₂ ‖a‖²_{H²} + ‖U‖²₂ ‖a-b‖²_{H²})`. -/
theorem nx_ham_sub_L2 (hD : D ≤ 3) (hVee : VeeAssumption Vee) :
    ∃ C ≥ 0, ∀ (W U : Fn D) (a b : Wf N D), MemL2 W → MemL2 U → MemHsN 2 a → MemHsN 2 b →
      MemL2N (hamAct Vee W a - hamAct Vee U b) ∧
      normL2SqN (hamAct Vee W a - hamAct Vee U b) ≤ C * (normHsSqN 2 (a - b)
        + normL2Sq (W - U) * normHsSqN 2 a + normL2Sq U * normHsSqN 2 (a - b)) := by
  obtain ⟨Cp, hCp, hp⟩ := nx_potAct_L2 (N := N) hD
  obtain ⟨Cv, hCv, hv⟩ := ne_veeAct_bound (N := N) hVee
  refine ⟨3 * (2 + 4 * Cv + Cp), by positivity, fun W U a b hW hU ha hb => ?_⟩
  have hab := ne_memHsN_sub ha hb
  have hWU : MemL2 (W - U) := qb_memL2_sub hW hU
  have e1 : potAct W a - potAct U a = potAct (W - U) a := nx_potAct_sub_left hW hU ha.memL2N
  have e2 : potAct U a - potAct U b = potAct U (a - b) :=
    (potAct_sub hU ha.memL2N hb.memL2N).symm
  have e3 : veeAct Vee a - veeAct Vee b = veeAct Vee (a - b) :=
    (veeAct_sub hVee.summable_sq ha.memL2N hb.memL2N).symm
  have ek : kinAct a - kinAct b = kinAct (a - b) := by funext p; simp [kinAct, mul_sub]
  have key : hamAct Vee W a - hamAct Vee U b
      = (kinAct (a - b) + veeAct Vee (a - b)) + potAct (W - U) a + potAct U (a - b) := by
    rw [← e1, ← e2, ← e3, ← ek]; simp only [hamAct]; abel
  rw [key]
  obtain ⟨hk, hkeq⟩ := nx_H2_eq' hab
  obtain ⟨hvm, hvle⟩ := hv _ (ne_memHsN_one hab).1
  obtain ⟨hp1, hp1le⟩ := hp (W - U) a hWU ha
  obtain ⟨hp2, hp2le⟩ := hp U (a - b) hU hab
  have hkv := normL2SqN_add_le hk hvm
  have hkvm : MemL2N (kinAct (a - b) + veeAct Vee (a - b)) :=
    (summable_weighted_add (w := fun _ => 1) (fun _ => zero_le_one)
      (hk.congr fun _ => (one_mul _).symm) (hvm.congr fun _ => (one_mul _).symm)).congr
      fun _ => one_mul _
  obtain ⟨hm, hle⟩ := nx_normL2SqN_three_add hkvm hp1 hp2
  refine ⟨hm, hle.trans ?_⟩
  have h1 := (ne_memHsN_one hab).2
  have hl0 := ne_normL2SqN_nonneg (a - b)
  have a1 : Cv * normHsSqN 1 (a - b) ≤ Cv * (2 * normHsSqN 2 (a - b)) :=
    mul_le_mul_of_nonneg_left h1 hCv
  have n1 := mul_nonneg (nx_normL2Sq_nonneg (W - U)) (ne_normHsSqN_nonneg 2 a)
  have n2 := mul_nonneg (nx_normL2Sq_nonneg U) (ne_normHsSqN_nonneg 2 (a - b))
  have n3 := ne_normHsSqN_nonneg 2 (a - b)
  have e4 : 3 * (2 + 4 * Cv + Cp) * (normHsSqN 2 (a - b)
        + normL2Sq (W - U) * normHsSqN 2 a + normL2Sq U * normHsSqN 2 (a - b))
      = 3 * ((2 + 4 * Cv) * normHsSqN 2 (a - b) + Cp * normHsSqN 2 (a - b)
        + (2 + 4 * Cv + Cp) * (normL2Sq (W - U) * normHsSqN 2 a)
        + (2 + 4 * Cv + Cp) * (normL2Sq U * normHsSqN 2 (a - b))) := by ring
  have m1 : Cp * normL2Sq (W - U) * normHsSqN 2 a
      ≤ (2 + 4 * Cv + Cp) * (normL2Sq (W - U) * normHsSqN 2 a) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) n1
  have m2 : Cp * normL2Sq U * normHsSqN 2 (a - b)
      ≤ (2 + 4 * Cv + Cp) * (normL2Sq U * normHsSqN 2 (a - b)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) n2
  have m3 : 0 ≤ Cp * normHsSqN 2 (a - b) := mul_nonneg hCp n3
  linarith

omit [NeZero N] in
theorem nx_memL2N_negI {Y : Wf N D} (h : MemL2N Y) : MemL2N (-I • Y) :=
  h.congr fun p => by rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]

/-- **Continuity in time of `U_Φ(t)`** in `L²`, for fixed `Φ`. -/
theorem DensityData.nx_U_time (hD : D ≤ 3) (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c)
    {Φ : Wf N D} (hΦ : MemH12 Φ) (hQ : MemL2 (qPsi Vee Φ)) (hQr : IsReal (qPsi Vee Φ))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun t' => normL2Sq (nxU Vee ρ ρ' ρ'' T t' Φ - nxU Vee ρ ρ' ρ'' T t Φ))
      (𝓝[Icc 0 T] t) (𝓝 0) := by
  have hVc := hdata.nx_V_cont hD hΦ hQ hQr
  obtain ⟨-, -, hc2, -, -⟩ := hdata.mem_D
  have hlim := ((hVc.2 t ht).const_mul 2).add ((hc2.2 t ht).const_mul 2)
  rw [mul_zero, add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => nx_normL2Sq_nonneg _)
    (eventually_nhdsWithin_of_forall fun t' ht' => ?_) hlim
  have e : nxU Vee ρ ρ' ρ'' T t' Φ - nxU Vee ρ ρ' ρ'' T t Φ
      = (nxV Vee ρ ρ'' t' Φ - nxV Vee ρ ρ'' t Φ) - (ρ' t' - ρ' t) := by
    rw [nxU, nxU, nx_clamp_of_mem ht, nx_clamp_of_mem ht']; abel
  rw [e]
  have hm1 : MemHs 2 (nxV Vee ρ ρ'' t' Φ - nxV Vee ρ ρ'' t Φ) := (hVc.1 t' ht').sub (hVc.1 t ht)
  have hm2 : MemHs 2 (ρ' t' - ρ' t) := (hc2.1 t' ht').sub (hc2.1 t ht)
  have h1 := nx_normL2Sq_sub_le2 hm1.memL2 hm2.memL2
  have h2 := nx_normL2Sq_le_H2 hm1
  have h3 := nx_normL2Sq_le_H2 hm2
  linarith

/-- **Lemma 3.9** (with Lemmas 3.6–3.8): the `U_Ψ` equation (2.8) has a solution on some
`[0,T']`, `0 < T' ≤ T`, in the class of `IsNLS`. This was the field `nls_exists` of the
former `AnalyticInputs`. -/
theorem DensityData.nls_exists (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∃ T' ∈ Ioc 0 T, ∃ (Ψ : ℝ → Wf N D) (V : ℝ → Fn D), IsNLS Vee ρ ρ' ρ'' Ψ₀ T' Ψ V := by
  obtain ⟨K, hK0, T', hT', B, hB0, hU⟩ := hdata.nx_uniform hD hVee
  choose ψ h0 hd hW hlin hsn hbd hEx hL using hU
  choose E' hEd hEb using hEx
  have hsub : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT'.2
  set Ψn : ℕ → ℝ → Wf N D := fun n t => nxExt (nxS n) (ψ n t) with hΨn
  have hsuppn : ∀ n t, NxSupp (nxS (N := N) (D := D) n) (Ψn n t) := fun n t => nx_supp_ext _
  obtain ⟨φ, Ψ, hφm, hcoef, hΨH2, hΨH12, hΨLip, hunif, hΨc⟩ :=
    lemma39_compactness (T := T') (B := B) (K := B) (Ψ := Ψn)
      (fun n t ht => ⟨(hsuppn n t).memHsN 2, (hbd n t ht).1⟩)
      (fun n t ht => ⟨(hsuppn n t).memH12, (hbd n t ht).2.1⟩)
      (fun n s hs t ht => hL n s hs t ht)
  -- the subsequence exhausts the momenta
  have hSp : ∀ p, ∀ᶠ k in atTop, p ∈ nxS (N := N) (D := D) (φ k) := by
    intro p
    filter_upwards [eventually_ge_atTop ⌈kSqN p⌉₊] with k hk
    refine nx_mem_nxS.2 ?_
    have h1 : (k : ℝ) ≤ φ k := by exact_mod_cast hφm.id_le k
    have h2 : kSqN p ≤ (⌈kSqN p⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈kSqN p⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hT'0 : 0 ≤ T' := hT'.1.le
  have hT0 : 0 ≤ T := hdata.T_pos.le
  -- convergence of the subsequence at each time
  have hdiff11 : ∀ k, ∀ t ∈ Icc 0 T', NxH11 (Ψn (φ k) t - Ψ t) := fun k t ht =>
    (nx_H11_le_H12 (hsuppn _ t).memH12).1.sub (nx_H11_le_H12 (hΨH12 t ht).1).1
  have hH11 : ∀ t ∈ Icc 0 T', Tendsto (fun k => normH11Sq (Ψn (φ k) t - Ψ t)) atTop (𝓝 0) := by
    intro t ht
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun k => lt_of_lt_of_le ha (normH11Sq_nonneg' _),
      fun a ha => ?_⟩
    filter_upwards [hunif a ha] with k hk using hk t ht
  have hconvL2 : ∀ t ∈ Icc 0 T',
      Tendsto (fun k => normL2SqN (Ψn (φ k) t - Ψ t)) atTop (𝓝 0) := fun t ht =>
    squeeze_zero (fun _ => ne_normL2SqN_nonneg _)
      (fun k => nx_normL2SqN_le_H11 (hdiff11 k t ht)) (hH11 t ht)
  have hconvH1 : ∀ t ∈ Icc 0 T',
      Tendsto (fun k => normHsSqN 1 (Ψn (φ k) t - Ψ t)) atTop (𝓝 0) := fun t ht =>
    squeeze_zero (fun _ => ne_normHsSqN_nonneg _ _)
      (fun k => nx_H1_le_H11 (hdiff11 k t ht)) (hH11 t ht)
  have hΨ2 : ∀ t ∈ Icc 0 T', MemHsN 2 (Ψ t) := fun t ht => (hΨH2 t ht).1
  have hΨ12 : ∀ t ∈ Icc 0 T', MemH12 (Ψ t) := fun t ht => (hΨH12 t ht).1
  have hΨs : ∀ t ∈ Icc 0 T', IsSymm fermionic (Ψ t) := fun t ht =>
    nx_isSymm_of_tendsto (Eventually.of_forall fun k => (hsn (φ k) t (hsub ht)).1) (hcoef t ht)
  have hΨl : ∀ t ∈ Icc 0 T', normL2SqN (Ψ t) ≤ 1 := by
    intro t ht
    refine tsum_le_of_sum_le' zero_le_one fun F => le_of_tendsto
      (tendsto_finsetSum F fun p _ => ((hcoef t ht p).norm).pow 2) (Eventually.of_forall
        fun k => ?_)
    have h1 := Summable.sum_le_tsum F (fun _ _ => sq_nonneg _) (hsuppn (φ k) t).memL2N
    have h2 : normL2SqN (Ψn (φ k) t) = ‖ψ (φ k) t‖ ^ 2 := (nx_norm_sq _).symm
    have h3 := (hsn (φ k) t (hsub ht)).2
    exact h1.trans (h2.trans_le h3)
  -- the potential `V(t) = V_{Ψ(t)}(t)`
  obtain ⟨CQ, hCQ, hQb⟩ := nx_qPsi_bound (N := N) hD hVee
  obtain ⟨CV, hCV, hVsp⟩ := hdata.nx_V_spec (Vee := Vee) hD
  have hQm : ∀ t ∈ Icc 0 T', MemL2 (qPsi Vee (Ψ t)) := fun t ht => (hQb _ (hΨ12 t ht)).1
  have hQr : ∀ t ∈ Icc 0 T', IsReal (qPsi Vee (Ψ t)) := fun t ht =>
    nx_isReal_of_tendsto (fun k => nx_isReal_qPsi hVee (hsuppn (φ k) t))
      (nx_tendsto_qPsi hD hVee (a := fun k => Ψn (φ k) t) (B := B)
        (fun k => ⟨(hsuppn _ t).memH12, (hbd _ t ht).2.1⟩) (hΨ12 t ht) (hΨH12 t ht).2
        (hconvH1 t ht))
  set V : ℝ → Fn D := fun t => nxV Vee ρ ρ'' t (Ψ t) with hVd
  have hVs : ∀ t ∈ Icc 0 T', IsReal (V t) ∧ IsVPsi Vee ρ ρ'' t (Ψ t) (V t) ∧
      normHsSq 2 (V t) ≤ CV * (1 + normL2Sq (qPsi Vee (Ψ t))) := fun t ht =>
    hVsp t (hsub ht) (Ψ t) (hΨ12 t ht) (hQm t ht) (hQr t ht)
  have hVbd : ∀ t ∈ Icc 0 T', normHsSq 2 (V t) ≤ CV * (1 + CQ * B ^ 2) := by
    intro t ht
    refine (hVs t ht).2.2.trans (mul_le_mul_of_nonneg_left ?_ hCV)
    have h1 := (hQb _ (hΨ12 t ht)).2
    have h2 : normH12Sq (Ψ t) ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (normH12Sq_nonneg' (hΨ12 t ht)) (hΨH12 t ht).2 2
    have := mul_le_mul_of_nonneg_left h2 hCQ
    linarith
  have hVB : BddHs 2 V T' :=
    ⟨CV * (1 + CQ * B ^ 2), fun t ht => ⟨(hVs t ht).2.1.1, hVbd t ht⟩⟩
  -- `Ψ(0) = Ψ₀`
  have hΨ0 : Ψ 0 = Ψ₀ := by
    funext p
    refine tendsto_nhds_unique (hcoef 0 ⟨le_rfl, hT'0⟩ p) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hSp p] with k hk
    show Ψ₀ p = nxExt (nxS (φ k)) (ψ (φ k) 0) p
    rw [h0, nxExt_res]; simp [nxProj, hk]
  -- the `U` potential
  set U : ℝ → Fn D := nlsPot V ρ' Ψ with hUd
  have hUeq : ∀ t ∈ Icc 0 T', U t = nxU Vee ρ ρ' ρ'' T t (Ψ t) := fun t ht => by
    rw [hUd, nlsPot, nxU, nx_clamp_of_mem (hsub ht)]
  obtain ⟨Cd, hCd, hdjb⟩ := du_divCurrent_bound (N := N) hD
  obtain ⟨-, -, hc2, -, -⟩ := hdata.mem_D
  obtain ⟨Bρ, hBρ⟩ := hc2.bdd
  set BU : ℝ := 3 * (CV * (1 + CQ * B ^ 2) + Cd * B ^ 2 + Bρ) with hBU
  have hUL : ∀ t ∈ Icc 0 T', MemL2 (U t) ∧ normL2Sq (U t) ≤ BU := by
    intro t ht
    obtain ⟨hdm, hdle⟩ := hdjb _ (hΨ12 t ht)
    have hVm := (hVs t ht).2.1.1
    have hrm := (hBρ t (hsub ht)).1
    obtain ⟨hm, hle⟩ := nx_normL2Sq_three hVm.memL2 hdm.memL2 hrm.memL2
    refine ⟨hm, hle.trans ?_⟩
    have a1 := (nx_normL2Sq_le_H2 hVm).trans (hVbd t ht)
    have a2 : normL2Sq (divCurrent (Ψ t)) ≤ Cd * B ^ 2 := by
      refine (nx_normL2Sq_le_H1 hdm).trans (hdle.trans ?_)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normH12Sq_nonneg' (hΨ12 t ht))
        (hΨH12 t ht).2 2) hCd
    have a3 := (nx_normL2Sq_le_H2 hrm).trans (hBρ t (hsub ht)).2
    rw [hBU]; linarith
  -- `Ψ ∈ C⁰([0,T']; H²)`
  have hΨcH1 : ∀ t ∈ Icc 0 T',
      Tendsto (fun t' => normHsSqN 1 (Ψ t' - Ψ t)) (𝓝[Icc 0 T'] t) (𝓝 0) := by
    intro t ht
    refine squeeze_zero' (Eventually.of_forall fun _ => ne_normHsSqN_nonneg _ _)
      (eventually_nhdsWithin_of_forall fun t' ht' => nx_H1_le_H11
        ((nx_H11_le_H12 (hΨ12 t' ht')).1.sub (nx_H11_le_H12 (hΨ12 t ht)).1)) (hΨc t ht)
  have hΨC : ContHsN 2 Ψ T' :=
    nx_contHsN_two hD hVee K hT'.2 (S := fun k => nxS (φ k))
      (fun k => nx_permInv_nxS (φ k)) hSp
      (W := fun k => nxWc Vee ρ ρ' ρ'' T (nxS (φ k)) (ψ (φ k)))
      (fun k t => (hW (φ k) t).1) (fun k t => (hW (φ k) t).2) (ψ := fun k => ψ (φ k))
      (fun k => hd (φ k)) (fun k => hlin (φ k))
      (E := fun k t => rgEM Vee K (nxM N (φ k)) (Ψn (φ k) t)) (E' := fun k => E' (φ k))
      (X := fun k t => √(normHsSq 2 (divCurrent (Ψn (φ k) t)))) (B := B)
      (fun k => hEd (φ k)) (fun k t ht => ⟨(hbd (φ k) t ht).2.2.1, (hbd (φ k) t ht).2.2.2.1⟩)
      (fun k t ht => by
        have := hEb (φ k) t ht
        rwa [Real.sq_sqrt (nx_normHsSq_nonneg 2 _)])
      (fun k t ht => ⟨Real.sqrt_nonneg _, (hbd (φ k) t ht).2.2.2.2.2⟩)
      hΨ2 hΨs hΨl hconvL2 hΨcH1
  -- `g = -i H_U Ψ`
  set g : ℝ → Wf N D := fun t => -I • hamAct Vee (U t) (Ψ t) with hgd
  obtain ⟨CHs, hCHs, hHs⟩ := nx_ham_sub_L2 (N := N) hD hVee
  have hH0 : hamAct Vee (0 : Fn D) (0 : Wf N D) = 0 := by
    funext q; simp [hamAct, kinAct, potAct, veeAct]
  have h0L : MemL2 (0 : Fn D) := by simp [MemL2]
  have h0H : MemHsN 2 (0 : Wf N D) := by simp [MemHsN]
  have hgm : ∀ t ∈ Icc 0 T', MemL2N (g t) := by
    intro t ht
    have h := (hHs (U t) 0 (Ψ t) 0 (hUL t ht).1 h0L (hΨ2 t ht) h0H).1
    rw [hH0, sub_zero] at h
    exact nx_memL2N_negI h
  -- `U` is continuous in `L²`
  obtain ⟨CU, hCU, hUlip⟩ := hdata.nx_U_lip hD hVee
  have hUm : ∀ t ∈ Icc 0 T, ∀ Φ : Wf N D, MemH12 Φ → MemL2 (qPsi Vee Φ) →
      IsReal (qPsi Vee Φ) → MemL2 (nxU Vee ρ ρ' ρ'' T t Φ) := by
    intro t ht Φ hΦ hQ hQ'
    rw [nxU, nx_clamp_of_mem ht]
    exact qb_memL2_sub (qb_memL2_sub (hVsp t ht Φ hΦ hQ hQ').2.1.1.memL2 (hdjb Φ hΦ).1.memL2)
      (hBρ t ht).1.memL2
  have hUc : ∀ t ∈ Icc 0 T',
      Tendsto (fun t' => normL2Sq (U t' - U t)) (𝓝[Icc 0 T'] t) (𝓝 0) := by
    intro t ht
    have h1 : Tendsto (fun t' => 2 * (CU * normH11Sq (Ψ t' - Ψ t) * (2 * B)))
        (𝓝[Icc 0 T'] t) (𝓝 0) := by
      simpa using (((hΨc t ht).const_mul CU).mul_const (2 * B)).const_mul 2
    have h2 := ((hdata.nx_U_time hD (hΨ12 t ht) (hQm t ht) (hQr t ht) (hsub ht)).mono_left
      (nhdsWithin_mono t hsub)).const_mul 2
    rw [mul_zero] at h2
    have h12 := h1.add h2
    rw [add_zero] at h12
    refine squeeze_zero' (Eventually.of_forall fun _ => nx_normL2Sq_nonneg _)
      (eventually_nhdsWithin_of_forall fun t' ht' => ?_) h12
    rw [hUeq t' ht', hUeq t ht]
    have e : nxU Vee ρ ρ' ρ'' T t' (Ψ t') - nxU Vee ρ ρ' ρ'' T t (Ψ t)
        = (nxU Vee ρ ρ' ρ'' T t' (Ψ t') - nxU Vee ρ ρ' ρ'' T t' (Ψ t))
          - (nxU Vee ρ ρ' ρ'' T t (Ψ t) - nxU Vee ρ ρ' ρ'' T t' (Ψ t)) := by abel
    rw [e]
    have m1 := hUm t' (hsub ht') (Ψ t') (hΨ12 t' ht') (hQm t' ht') (hQr t' ht')
    have m2 := hUm t' (hsub ht') (Ψ t) (hΨ12 t ht) (hQm t ht) (hQr t ht)
    have m3 := hUm t (hsub ht) (Ψ t) (hΨ12 t ht) (hQm t ht) (hQr t ht)
    have h3 := nx_normL2Sq_sub_le2 (qb_memL2_sub m1 m2) (qb_memL2_sub m3 m2)
    have h4 := hUlip t' (hsub ht') (Ψ t') (Ψ t) (hΨ12 t' ht') (hΨ12 t ht) (hΨ2 t' ht')
      (hΨ2 t ht) (hQm t' ht') (hQm t ht) (hQr t' ht') (hQr t ht)
    have h5 : CU * normH11Sq (Ψ t' - Ψ t) * (normH12Sq (Ψ t') + normH12Sq (Ψ t))
        ≤ CU * normH11Sq (Ψ t' - Ψ t) * (2 * B) :=
      mul_le_mul_of_nonneg_left (by linarith [(hΨH12 t' ht').2, (hΨH12 t ht).2])
        (mul_nonneg hCU (normH11Sq_nonneg' _))
    rw [nx_normL2Sq_comm (nxU Vee ρ ρ' ρ'' T t (Ψ t))] at h3
    linarith
  -- `g ∈ C⁰([0,T']; L²)`
  have hgc : ContL2N g T' := by
    refine ⟨hgm, fun t ht => ?_⟩
    have hlim : Tendsto (fun t' => CHs * (normHsSqN 2 (Ψ t' - Ψ t) + normL2Sq (U t' - U t) * B
        + BU * normHsSqN 2 (Ψ t' - Ψ t))) (𝓝[Icc 0 T'] t) (𝓝 0) := by
      simpa using ((((hΨC.2 t ht).add ((hUc t ht).mul_const B)).add
        ((hΨC.2 t ht).const_mul BU))).const_mul CHs
    refine squeeze_zero' (Eventually.of_forall fun _ => ne_normL2SqN_nonneg _)
      (eventually_nhdsWithin_of_forall fun t' ht' => ?_) hlim
    have e : g t' - g t = -I • (hamAct Vee (U t') (Ψ t') - hamAct Vee (U t) (Ψ t)) := by
      rw [hgd, smul_sub]
    rw [e, nx_normL2SqN_negI]
    obtain ⟨-, hle⟩ := hHs (U t') (U t) (Ψ t') (Ψ t) (hUL t' ht').1 (hUL t ht).1 (hΨ2 t' ht')
      (hΨ2 t ht)
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ hCHs)
    have a1 := mul_le_mul_of_nonneg_left (hΨH2 t' ht').2 (nx_normL2Sq_nonneg (U t' - U t))
    have a2 := mul_le_mul_of_nonneg_right (hUL t ht).2 (ne_normHsSqN_nonneg 2 (Ψ t' - Ψ t))
    linarith
  -- uniform coefficient convergence of the derivatives
  have hy : ∀ p, ∀ ε > 0, ∀ᶠ k in atTop, ∀ u ∈ Icc 0 T',
      ‖nxExt (nxS (φ k)) (nxLin Vee (nxS (φ k))
        (nxWc Vee ρ ρ' ρ'' T (nxS (φ k)) (ψ (φ k)) u) (ψ (φ k) u)) p - g u p‖ ≤ ε := by
    intro p ε hε
    set a1 : ℝ := kSqN p + N * √BU + N * N * √(∑' q, ‖Vee q‖ ^ 2) with ha1
    set a2 : ℝ := N * √(CU * (2 * B)) with ha2
    have hβ : Continuous fun η : ℝ => a1 * √η + a2 * √η := by fun_prop
    obtain ⟨η, hη0, hηε⟩ := ((hβ.tendsto 0).eventually
      (gt_mem_nhds (by simpa using hε))).exists_gt
    filter_upwards [hunif η hη0, hSp p] with k hk hpk
    intro u hu
    set Φk := Ψn (φ k) u with hΦk
    have hsk := hsuppn (φ k) u
    have e1 : nxExt (nxS (φ k)) (nxLin Vee (nxS (φ k))
        (nxWc Vee ρ ρ' ρ'' T (nxS (φ k)) (ψ (φ k)) u) (ψ (φ k) u)) p
        = -I * hamAct Vee (nxU Vee ρ ρ' ρ'' T u Φk) Φk p := by
      rw [nxLin, nxExt_res, nx_Wc_eq (hsub hu)]
      simp [nxProj, hpk]; rfl
    rw [e1, hgd]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul, hUeq u hu]
    have hWm := hUm u (hsub hu) Φk hsk.memH12 (hQb _ hsk.memH12).1 (nx_isReal_qPsi hVee hsk)
    have hUm' := hUm u (hsub hu) (Ψ u) (hΨ12 u hu) (hQm u hu) (hQr u hu)
    have hc := nx_coeff_ham_le hVee hWm hUm' hsk.memL2N (hΨ2 u hu).memL2N p
    -- the small quantities
    have hd11 : normH11Sq (Φk - Ψ u) < η := hk u hu
    have hdL : normL2SqN (Φk - Ψ u) ≤ η :=
      (nx_normL2SqN_le_H11 (hdiff11 k u hu)).trans hd11.le
    have hWU : normL2Sq (nxU Vee ρ ρ' ρ'' T u Φk - nxU Vee ρ ρ' ρ'' T u (Ψ u))
        ≤ CU * (2 * B) * η := by
      have h := hUlip u (hsub hu) Φk (Ψ u) hsk.memH12 (hΨ12 u hu) (hsk.memHsN 2) (hΨ2 u hu)
        (hQb _ hsk.memH12).1 (hQm u hu) (nx_isReal_qPsi hVee hsk) (hQr u hu)
      have h1 : normH12Sq Φk + normH12Sq (Ψ u) ≤ 2 * B := by
        linarith [(hbd (φ k) u hu).2.1, (hΨH12 u hu).2]
      have h2 : CU * normH11Sq (Φk - Ψ u) * (normH12Sq Φk + normH12Sq (Ψ u))
          ≤ CU * η * (2 * B) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd11.le hCU) h1
          (add_nonneg (normH12Sq_nonneg' hsk.memH12) (normH12Sq_nonneg' (hΨ12 u hu)))
          (mul_nonneg hCU hη0.le)
      linarith
    have hn1 : normL2SqN Φk ≤ 1 := by
      rw [hΦk, hΨn]; simp only; rw [← nx_norm_sq]; exact (hsn (φ k) u (hsub hu)).2
    have s1 : √(normL2SqN (Φk - Ψ u)) ≤ √η := Real.sqrt_le_sqrt hdL
    have s2 : √(normL2Sq (nxU Vee ρ ρ' ρ'' T u Φk - nxU Vee ρ ρ' ρ'' T u (Ψ u)))
        ≤ √(CU * (2 * B)) * √η := by
      rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hWU
    have s3 : √(normL2SqN Φk) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hn1
    have s4 : √(normL2Sq (nxU Vee ρ ρ' ρ'' T u (Ψ u))) ≤ √BU := by
      rw [← hUeq u hu]; exact Real.sqrt_le_sqrt (hUL u hu).2
    have hs0 := Real.sqrt_nonneg η
    have hk0 := kSqN_nonneg p
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have hV0 := Real.sqrt_nonneg (∑' q, ‖Vee q‖ ^ 2)
    have t1 : kSqN p * √(normL2SqN (Φk - Ψ u)) ≤ kSqN p * √η :=
      mul_le_mul_of_nonneg_left s1 hk0
    have t2 : (N : ℝ) * (√(normL2Sq (nxU Vee ρ ρ' ρ'' T u Φk - nxU Vee ρ ρ' ρ'' T u (Ψ u)))
        * √(normL2SqN Φk)) ≤ a2 * √η := by
      rw [ha2]
      have := mul_le_mul s2 s3 (Real.sqrt_nonneg _) (by positivity)
      nlinarith
    have t3 : (N : ℝ) * (√(normL2Sq (nxU Vee ρ ρ' ρ'' T u (Ψ u))) * √(normL2SqN (Φk - Ψ u)))
        ≤ N * √BU * √η := by
      have := mul_le_mul s4 s1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    have t4 : (N : ℝ) * N * (√(∑' q, ‖Vee q‖ ^ 2) * √(normL2SqN (Φk - Ψ u)))
        ≤ N * N * √(∑' q, ‖Vee q‖ ^ 2) * √η := by
      have := mul_le_mul_of_nonneg_left s1 hV0
      nlinarith
    have e2 : a1 * √η + a2 * √η
        = kSqN p * √η + N * √BU * √η + N * N * √(∑' q, ‖Vee q‖ ^ 2) * √η + a2 * √η := by
      rw [ha1]; ring
    linarith
  -- `∂ₜΨ = g` in `L²`
  have hderiv : HasDerivL2N Ψ g T' := by
    refine nx_hasDerivL2N_of hgc fun s hs t ht δ hδ => ?_
    exact nx_diffquot_le (S := fun k => nxS (φ k)) (ψ := fun k => ψ (φ k))
      (y := fun k u => nxLin Vee (nxS (φ k)) (nxWc Vee ρ ρ' ρ'' T (nxS (φ k)) (ψ (φ k)) u)
        (ψ (φ k) u))
      (fun k u hu => (hd (φ k) u (hsub hu)).mono hsub) hcoef hy hgm hs ht hδ
  refine ⟨T', hT', Ψ, V, ⟨hΨC, ⟨B, hΨH12⟩, g, hderiv, hgc⟩, hVB,
    fun t ht => ⟨(hVs t ht).1, (hVs t ht).2.1⟩, hΨC, hΨ0, g, hderiv, hgc, fun t _ => ?_⟩
  rw [hgd, smul_smul]
  simp only [mul_neg, I_mul_I, neg_neg, one_smul]
  rfl

end DFT.Continuum.Torus.TimeDependent.Density
