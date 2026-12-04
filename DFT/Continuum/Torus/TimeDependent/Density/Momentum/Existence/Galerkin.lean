/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.ODE
import ForMathlib.Analysis.Fourier.TorusSobolevBounds

/-!
# The regularized solutions `Ψ_S` (Lemma 3.6 with a momentum cutoff)

For a finite set `S` of momenta, the regularized equation
`i∂ₜΨ = P_S H_{U_Ψ(t)} Ψ`, `Ψ(0) = P_S Ψ₀` on `ℂ^S`, with `U_Ψ(t) = V_Ψ(t) - ∇·j_Ψ - ∂ₜρ(t)`
(`nxU`, time clamped to `[0,T]`), has a unique global solution (`DensityData.nx_galerkin`): the
potential `G(t, x) = U_{ext x}(t)` is real, in `H²`, locally Lipschitz in `x` and continuous in `t`.

## Main results

* `nx_divCurrent_supp`: `∇·j_Φ` is finitely supported when `Φ` is.
* `DensityData.nx_G_props`: the hypotheses of `nx_ode_exists` for `G(t, x) = U_{ext x}(t)`.
* `DensityData.nx_galerkin`: the regularized solution.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology Metric
open scoped ComplexConjugate

variable {D N : ℕ} [NeZero N]

/-! ## The current of a finitely supported function -/

/-- The momenta `k = r₁ - p₁`, `p⃗, r⃗ ∈ S`. -/
noncomputable def nxMS (S : Finset (Fin N → Mom D)) : Finset (Mom D) :=
  (S ×ˢ S).image fun x => x.2 0 - x.1 0

theorem nx_divCurrent_supp {S : Finset (Fin N → Mom D)} {Φ : Wf N D} (hΦ : NxSupp S Φ) :
    ∀ m, m ∉ nxMS S → divCurrent Φ m = 0 := by
  intro m hm
  rw [nx_divCurrent_eq (hΦ.memHsN 2)]
  have : ∀ pv, ((kDot m (pv 0) + kDot m (pv 0 + m) : ℝ) : ℂ)
      * (conj (Φ pv) * Φ (Function.update pv 0 (pv 0 + m))) = 0 := by
    intro pv
    by_cases h1 : pv ∈ S
    · by_cases h2 : Function.update pv 0 (pv 0 + m) ∈ S
      · exfalso; apply hm
        refine Finset.mem_image.2 ⟨(pv, Function.update pv 0 (pv 0 + m)),
          Finset.mem_product.2 ⟨h1, h2⟩, ?_⟩
        simp
      · simp [hΦ _ h2]
    · simp [hΦ _ h1]
  rw [tsum_congr this, tsum_zero, mul_zero]

theorem nx_divCurrent_memHs {S : Finset (Fin N → Mom D)} {Φ : Wf N D} (hΦ : NxSupp S Φ)
    (s : ℕ) : MemHs s (divCurrent Φ) :=
  summable_of_ne_finset_zero (s := nxMS S) fun m hm => by simp [nx_divCurrent_supp hΦ m hm]

theorem nx_divCurrent_zero : divCurrent (0 : Wf N D) = 0 := by
  funext m; simp [divCurrent, rhoBil, lapOne]

omit [NeZero N] in
theorem nx_normHsSqN_le_L2 {S : Finset (Fin N → Mom D)} {Φ : Wf N D} (hΦ : NxSupp S Φ) (s : ℕ) :
    normHsSqN s Φ ≤ (∑ p ∈ S, (1 + kSqN p ^ s)) * normL2SqN Φ :=
  nx_weighted_le hΦ fun p => by have := pow_nonneg (kSqN_nonneg p) s; linarith

omit [NeZero N] in
theorem nx_normH12Sq_le_L2 {S : Finset (Fin N → Mom D)} {Φ : Wf N D} (hΦ : NxSupp S Φ) :
    normH12Sq Φ ≤ (∑ p ∈ S, (1 + kSq (totalMom p) ^ 2) * (1 + kSqN p)) * normL2SqN Φ :=
  nx_weighted_le hΦ fun p => mul_nonneg (by positivity) (by have := kSqN_nonneg p; linarith)

omit [NeZero N] in
theorem nx_normH11Sq_le_L2 {S : Finset (Fin N → Mom D)} {Φ : Wf N D} (hΦ : NxSupp S Φ) :
    normH11Sq Φ ≤ (∑ p ∈ S, (1 + kSq (totalMom p)) * (1 + kSqN p)) * normL2SqN Φ :=
  nx_weighted_le hΦ fun p => mul_nonneg (bracket_pos _).le (by have := kSqN_nonneg p; linarith)

/-! ## The potential along `ℂ^S` -/

variable {Vee : Fn D} {fermionic : Bool} {Ψ₀ : Wf N D} {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

/-- The data of `ext x` used for `V_{ext x}`. -/
theorem nx_ext_data (hD : D ≤ 3) (hVee : VeeAssumption Vee) {S : Finset (Fin N → Mom D)}
    (x : NxE S) : MemH12 (nxExt S x) ∧ MemL2 (qPsi Vee (nxExt S x)) ∧
      IsReal (qPsi Vee (nxExt S x)) := by
  obtain ⟨CQ, -, hQ⟩ := nx_qPsi_bound (N := N) hD hVee
  have hs := nx_supp_ext x
  exact ⟨hs.memH12, (hQ _ hs.memH12).1, nx_isReal_qPsi hVee hs⟩

/-- **The hypotheses of `nx_ode_exists`** for `G(t, x) = U_{ext x}(t)`. -/
theorem DensityData.nx_G_props (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) (S : Finset (Fin N → Mom D)) :
    (∀ t (x : NxE S), MemHs 2 (nxU Vee ρ ρ' ρ'' T t (nxExt S x))) ∧
    (∀ t (x : NxE S), IsReal (nxU Vee ρ ρ' ρ'' T t (nxExt S x))) ∧
    (∀ R : ℝ, ∃ L ≥ 0, ∀ t (x y : NxE S), ‖x‖ ≤ R → ‖y‖ ≤ R →
      normL2Sq (nxU Vee ρ ρ' ρ'' T t (nxExt S x) - nxU Vee ρ ρ' ρ'' T t (nxExt S y))
        ≤ L * ‖x - y‖ ^ 2) ∧
    (∀ R : ℝ, ∃ M ≥ 0, ∀ t (x : NxE S), ‖x‖ ≤ R →
      normL2Sq (nxU Vee ρ ρ' ρ'' T t (nxExt S x)) ≤ M) ∧
    (∀ (x : NxE S) t₀, Tendsto (fun t => normL2Sq (nxU Vee ρ ρ' ρ'' T t (nxExt S x)
      - nxU Vee ρ ρ' ρ'' T t₀ (nxExt S x))) (𝓝 t₀) (𝓝 0)) := by
  have hT0 := hdata.T_pos.le
  obtain ⟨CV, hCV, hV⟩ := hdata.nx_V_spec (Vee := Vee) hD
  obtain ⟨CL, hCL, hL⟩ := hdata.nx_V_lip hD hVee
  obtain ⟨Cj, hCj, hj⟩ := nx_dj_lip (N := N) hD
  obtain ⟨CQ, hCQ, hQ⟩ := nx_qPsi_bound (N := N) hD hVee
  obtain ⟨-, -, hc2, -, -⟩ := hdata.mem_D
  obtain ⟨B', hB'⟩ := hc2.bdd
  have hB'0 : 0 ≤ B' := (tsum_nonneg fun m => mul_nonneg (by have := kSq_nonneg m; positivity)
    (sq_nonneg _)).trans (hB' 0 ⟨le_rfl, hT0⟩).2
  have hcl := nx_clamp_mem hT0
  set w1 : ℝ := ∑ p ∈ S, (1 + kSqN p ^ 1) with hw1
  set w12 : ℝ := ∑ p ∈ S, (1 + kSq (totalMom p) ^ 2) * (1 + kSqN p) with hw12
  set w11 : ℝ := ∑ p ∈ S, (1 + kSq (totalMom p)) * (1 + kSqN p) with hw11
  have hw10 : 0 ≤ w1 := Finset.sum_nonneg fun p _ => by have := kSqN_nonneg p; positivity
  have hw120 : 0 ≤ w12 := Finset.sum_nonneg fun p _ =>
    mul_nonneg (by positivity) (by have := kSqN_nonneg p; linarith)
  have hw110 : 0 ≤ w11 := Finset.sum_nonneg fun p _ =>
    mul_nonneg (bracket_pos _).le (by have := kSqN_nonneg p; linarith)
  have hdat := fun x : NxE S => nx_ext_data hD hVee x
  have hVs := fun t (x : NxE S) =>
    hV (nxClamp T t) (hcl t) (nxExt S x) (hdat x).1 (hdat x).2.1 (hdat x).2.2
  have hρ' : ∀ t, MemHs 2 (ρ' (nxClamp T t)) := fun t => hc2.1 _ (hcl t)
  have hnorm : ∀ x : NxE S, normL2SqN (nxExt S x) = ‖x‖ ^ 2 := fun x => (nx_norm_sq x).symm
  refine ⟨fun t x => ((hVs t x).2.1.1.sub (nx_divCurrent_memHs (nx_supp_ext x) 2)).sub (hρ' t),
    fun t x => (((hVs t x).1.sub (isReal_divCurrent _)).sub
      (InD.isReal_deriv hdata.T_pos hdata.mem_D hdata.real _ (hcl t)).1), ?_, ?_, ?_⟩
  · -- Lipschitz
    intro R
    refine ⟨2 * (CL * w1 * (w12 * (2 * R ^ 2))) + 2 * (Cj * w11 * (w11 * (2 * R ^ 2))),
      by positivity, fun t x y hx hy => ?_⟩
    set a := nxExt S x
    set b := nxExt S y
    have ha := nx_supp_ext x
    have hb := nx_supp_ext y
    have hab : NxSupp S (a - b) := ha.sub hb
    have e : nxU Vee ρ ρ' ρ'' T t a - nxU Vee ρ ρ' ρ'' T t b
        = (nxV Vee ρ ρ'' (nxClamp T t) a - nxV Vee ρ ρ'' (nxClamp T t) b)
          - (divCurrent a - divCurrent b) := by
      simp only [nxU]; abel
    have hVL := hL (nxClamp T t) (hcl t) a b (hdat x).1 (hdat y).1 (hdat x).2.1 (hdat y).2.1
      (hdat x).2.2 (hdat y).2.2
    obtain ⟨hjm, hjL⟩ := hj a b (ha.memHsN 2) (hb.memHsN 2) (ha.summable _) (hb.summable _)
    have hVm : MemL2 (nxV Vee ρ ρ'' (nxClamp T t) a - nxV Vee ρ ρ'' (nxClamp T t) b) :=
      qb_memL2_sub (hVs t x).2.1.1.memL2 (hVs t y).2.1.1.memL2
    rw [e]
    refine (nx_normL2Sq_sub_le2 hVm hjm).trans ?_
    have hxy : normL2SqN (a - b) = ‖x - y‖ ^ 2 := by rw [← nxExt_sub, hnorm]
    have hx2 : normL2SqN a ≤ R ^ 2 := by
      rw [hnorm]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    have hy2 : normL2SqN b ≤ R ^ 2 := by
      rw [hnorm]; exact pow_le_pow_left₀ (norm_nonneg _) hy 2
    have h1 : normHsSqN 1 (a - b) ≤ w1 * ‖x - y‖ ^ 2 := by
      rw [← hxy]; exact nx_normHsSqN_le_L2 hab 1
    have h2 : normH12Sq a + normH12Sq b ≤ w12 * (2 * R ^ 2) := by
      have := nx_normH12Sq_le_L2 ha
      have := nx_normH12Sq_le_L2 hb
      nlinarith
    have h3 : normH11Sq (a - b) ≤ w11 * ‖x - y‖ ^ 2 := by
      rw [← hxy]; exact nx_normH11Sq_le_L2 hab
    have h4 : normH11Sq a + normH11Sq b ≤ w11 * (2 * R ^ 2) := by
      have := nx_normH11Sq_le_L2 ha
      have := nx_normH11Sq_le_L2 hb
      nlinarith
    have hn1 : 0 ≤ normHsSqN 1 (a - b) := tsum_nonneg fun p =>
      mul_nonneg (by have := kSqN_nonneg p; positivity) (sq_nonneg _)
    have hn2 : 0 ≤ normH12Sq a + normH12Sq b := add_nonneg (normH12Sq_nonneg' ha.memH12)
      (normH12Sq_nonneg' hb.memH12)
    have hn3 := normH11Sq_nonneg' (a - b)
    have hn4 := add_nonneg (normH11Sq_nonneg' a) (normH11Sq_nonneg' b)
    have k1 : CL * normHsSqN 1 (a - b) * (normH12Sq a + normH12Sq b)
        ≤ CL * (w1 * ‖x - y‖ ^ 2) * (w12 * (2 * R ^ 2)) := by gcongr
    have k2 : Cj * normH11Sq (a - b) * (normH11Sq a + normH11Sq b)
        ≤ Cj * (w11 * ‖x - y‖ ^ 2) * (w11 * (2 * R ^ 2)) := by gcongr
    nlinarith
  · -- bound
    intro R
    refine ⟨4 * (CV * (1 + CQ * (w12 * R ^ 2) ^ 2)) + 4 * (Cj * (w11 * R ^ 2) * (w11 * R ^ 2))
      + 2 * B', by positivity, fun t x hx => ?_⟩
    set a := nxExt S x
    have ha := nx_supp_ext x
    have hx2 : normL2SqN a ≤ R ^ 2 := by
      rw [hnorm]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    have hVm := (hVs t x).2.1.1.memL2
    obtain ⟨hjm, hjL⟩ := hj a 0 (ha.memHsN 2) (by simp [MemHsN]) (ha.summable _)
      (by simp [NxH11])
    rw [nx_divCurrent_zero, sub_zero] at hjm hjL
    rw [sub_zero] at hjL
    have hρL := (hρ' t).memL2
    refine (nx_normL2Sq_sub_le2 (qb_memL2_sub hVm hjm) hρL).trans ?_
    have e1 := nx_normL2Sq_sub_le2 hVm hjm
    have hVb : normL2Sq (nxV Vee ρ ρ'' (nxClamp T t) a) ≤ CV * (1 + CQ * (w12 * R ^ 2) ^ 2) := by
      refine (nx_normL2Sq_le_H2 (hVs t x).2.1.1).trans ((hVs t x).2.2.trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ hCV
      have hq := (hQ a ha.memH12).2
      have h12 : normH12Sq a ≤ w12 * R ^ 2 :=
        (nx_normH12Sq_le_L2 ha).trans (mul_le_mul_of_nonneg_left hx2 hw120)
      have h12' : normH12Sq a ^ 2 ≤ (w12 * R ^ 2) ^ 2 :=
        pow_le_pow_left₀ (normH12Sq_nonneg' ha.memH12) h12 2
      nlinarith
    have hjb : normL2Sq (divCurrent a) ≤ Cj * (w11 * R ^ 2) * (w11 * R ^ 2) := by
      have h11 : normH11Sq a ≤ w11 * R ^ 2 :=
        (nx_normH11Sq_le_L2 ha).trans (mul_le_mul_of_nonneg_left hx2 hw110)
      have h0 : normH11Sq (0 : Wf N D) = 0 := by simp [normH11Sq]
      rw [h0, add_zero] at hjL
      have hn := normH11Sq_nonneg' a
      refine hjL.trans ?_
      gcongr
    have hρb : normL2Sq (ρ' (nxClamp T t)) ≤ B' :=
      (nx_normL2Sq_le_H2 (hρ' t)).trans (hB' _ (hcl t)).2
    nlinarith
  · -- continuity in time
    intro x t₀
    set a := nxExt S x
    have hcont := hdata.nx_V_cont (Vee := Vee) hD (hdat x).1 (hdat x).2.1 (hdat x).2.2
    have hclt : Tendsto (nxClamp T) (𝓝 t₀) (𝓝[Icc 0 T] (nxClamp T t₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨(nx_continuous_clamp T).tendsto t₀,
        Eventually.of_forall fun t => hcl t⟩
    have l1 := (hcont.2 _ (hcl t₀)).comp hclt
    have l2 := (hc2.2 _ (hcl t₀)).comp hclt
    have hlim := (l1.const_mul 2).add (l2.const_mul 2)
    simp only [mul_zero, add_zero] at hlim
    refine squeeze_zero (fun _ => nx_normL2Sq_nonneg _) (fun t => ?_) hlim
    have e : nxU Vee ρ ρ' ρ'' T t a - nxU Vee ρ ρ' ρ'' T t₀ a
        = (nxV Vee ρ ρ'' (nxClamp T t) a - nxV Vee ρ ρ'' (nxClamp T t₀) a)
          - (ρ' (nxClamp T t) - ρ' (nxClamp T t₀)) := by
      simp only [nxU]; abel
    rw [e]
    have hm1 := (hVs t x).2.1.1.sub (hVs t₀ x).2.1.1
    have hm2 := (hρ' t).sub (hρ' t₀)
    refine (nx_normL2Sq_sub_le2 hm1.memL2 hm2.memL2).trans ?_
    simp only [Function.comp]
    have := nx_normL2Sq_le_H2 hm1
    have := nx_normL2Sq_le_H2 hm2
    linarith

/-! ## The regularized solution -/

/-- **The regularized solution** (Lemma 3.6 with the momentum cutoff `P_S`). -/
theorem DensityData.nx_galerkin (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) (S : Finset (Fin N → Mom D)) :
    ∃ ψ : ℝ → NxE S, ψ 0 = nxRes S Ψ₀ ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt ψ (nxLin Vee S (nxU Vee ρ ρ' ρ'' T t (nxExt S (ψ t))) (ψ t))
        (Icc 0 T) t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hdata.nx_G_props hD hVee S
  obtain ⟨ψ, h0, hψ, -⟩ := nx_ode_exists hD hVee h1 h2 h3 h4 h5 hdata.T_pos.le (nxRes S Ψ₀)
  exact ⟨ψ, h0, hψ⟩

omit [NeZero N] in
/-- A solution on `[0,T]` is continuous there, hence bounded. -/
theorem nx_bdd_of_deriv {S : Finset (Fin N → Mom D)} {ψ ψ' : ℝ → NxE S} {T : ℝ}
    (hψ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (ψ' t) (Icc 0 T) t) :
    ContinuousOn ψ (Icc 0 T) ∧ ∃ R, ∀ t ∈ Icc 0 T, ‖ψ t‖ ≤ R := by
  have hc : ContinuousOn ψ (Icc 0 T) := fun t ht => (hψ t ht).continuousWithinAt
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨hc, R, hR⟩

omit [NeZero N] in
/-- **The potential along a solution** `W(t) = G(t, ψ(clamp t))` satisfies the hypotheses of
`nx_ode_exists` (as a potential independent of the state). -/
theorem nx_curve_props {S : Finset (Fin N → Mom D)} {G : ℝ → NxE S → Fn D}
    (hGm : ∀ t x, MemHs 2 (G t x))
    (hG1 : ∀ R : ℝ, ∃ L ≥ 0, ∀ t x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      normL2Sq (G t x - G t y) ≤ L * ‖x - y‖ ^ 2)
    (hG2 : ∀ R : ℝ, ∃ M ≥ 0, ∀ t x, ‖x‖ ≤ R → normL2Sq (G t x) ≤ M)
    (hG3 : ∀ x t₀, Tendsto (fun t => normL2Sq (G t x - G t₀ x)) (𝓝 t₀) (𝓝 0))
    {T : ℝ} (hT : 0 ≤ T) {ψ : ℝ → NxE S} (hc : ContinuousOn ψ (Icc 0 T)) {R : ℝ}
    (hR : ∀ t ∈ Icc 0 T, ‖ψ t‖ ≤ R) :
    (∀ R' : ℝ, ∃ L ≥ 0, ∀ t (x y : NxE S), ‖x‖ ≤ R' → ‖y‖ ≤ R' →
      normL2Sq (G t (ψ (nxClamp T t)) - G t (ψ (nxClamp T t))) ≤ L * ‖x - y‖ ^ 2) ∧
    (∀ R' : ℝ, ∃ M ≥ 0, ∀ t (x : NxE S), ‖x‖ ≤ R' → normL2Sq (G t (ψ (nxClamp T t))) ≤ M) ∧
    (∀ (_x : NxE S) t₀, Tendsto (fun t => normL2Sq (G t (ψ (nxClamp T t))
      - G t₀ (ψ (nxClamp T t₀)))) (𝓝 t₀) (𝓝 0)) := by
  have hcl := nx_clamp_mem hT
  refine ⟨fun _ => ⟨0, le_rfl, fun t x y _ _ => by simp [normL2Sq]⟩, fun _ => ?_, fun _ t₀ => ?_⟩
  · obtain ⟨M, hM0, hM⟩ := hG2 R
    exact ⟨M, hM0, fun t _ _ => hM t _ (hR _ (hcl t))⟩
  · obtain ⟨L, hL0, hL⟩ := hG1 R
    have hψc : Tendsto (fun t => ψ (nxClamp T t)) (𝓝 t₀) (𝓝 (ψ (nxClamp T t₀))) :=
      (hc _ (hcl t₀)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(nx_continuous_clamp T).tendsto t₀,
        Eventually.of_forall hcl⟩)
    have hn : Tendsto (fun t => ‖ψ (nxClamp T t) - ψ (nxClamp T t₀)‖) (𝓝 t₀) (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 hψc)
      exact this
    have hlim := ((hn.pow 2).const_mul (2 * L)).add ((hG3 (ψ (nxClamp T t₀)) t₀).const_mul 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      at hlim
    refine squeeze_zero (fun _ => nx_normL2Sq_nonneg _) (fun t => ?_) hlim
    have hm : ∀ t x t' x', MemL2 (G t x - G t' x') := fun t x t' x' =>
      qb_memL2_sub (hGm t x).memL2 (hGm t' x').memL2
    refine (nx_normL2Sq_sub_le (hm t (ψ (nxClamp T t)) t (ψ (nxClamp T t₀)))
      (hm t (ψ (nxClamp T t₀)) t₀ (ψ (nxClamp T t₀)))).trans ?_
    have := hL t _ _ (hR _ (hcl t)) (hR _ (hcl t₀))
    linarith

/-! ## Permutation symmetry of the regularized solutions -/

/-- The permutation action on `ℂ^S`. -/
noncomputable def nxPermL (S : Finset (Fin N → Mom D)) (σ : Equiv.Perm (Fin N)) :
    NxE S →ₗ[ℂ] NxE S where
  toFun x := nxRes S (permWf σ (nxExt S x))
  map_add' x y := by ext i; simp [nxExt_add, permWf]
  map_smul' c x := by ext i; simp [nxExt_smul, permWf]

/-- `S` is invariant under permutations of the particles. -/
def NxPermInv (S : Finset (Fin N → Mom D)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) p, p ∈ S ↔ p ∘ σ ∈ S

omit [NeZero N] in
theorem nx_permInv_nxS (n : ℕ) : NxPermInv (nxS (N := N) (D := D) n) := fun σ p => by
  simp only [nx_mem_nxS, kSqN_comp_perm]

omit [NeZero N] in
theorem nx_ext_permL {S : Finset (Fin N → Mom D)} (hS : NxPermInv S) (σ : Equiv.Perm (Fin N))
    (x : NxE S) : nxExt S (nxPermL S σ x) = permWf σ (nxExt S x) := by
  refine nxExt_res_of_supp fun p hp => ?_
  have : p ∘ σ ∉ S := fun h => hp ((hS σ p).2 h)
  simp [permWf, nx_supp_ext x _ this]

omit [NeZero N] in
theorem nx_permL_res {S : Finset (Fin N → Mom D)} (hS : NxPermInv S) (σ : Equiv.Perm (Fin N))
    (Y : Wf N D) : nxPermL S σ (nxRes S Y) = nxRes S (permWf σ Y) := by
  ext i
  have : i.1 ∘ σ ∈ S := (hS σ i.1).1 i.2
  simp [nxPermL, permWf, nxExt_res, nxProj, this]

omit [NeZero N] in
theorem nx_permL_lin {S : Finset (Fin N → Mom D)} (hS : NxPermInv S) (hVee : VeeAssumption Vee)
    (σ : Equiv.Perm (Fin N)) (W : Fn D) (x : NxE S) :
    nxPermL S σ (nxLin Vee S W x) = nxLin Vee S W (nxPermL S σ x) := by
  rw [nxLin, nxLin, nx_permL_res hS, nx_ext_permL hS, hamAct_permWf σ hVee.even]
  congr 1

omit [NeZero N] in
theorem nx_lin_smul (S : Finset (Fin N → Mom D)) (W : Fn D) (c : ℂ) (x : NxE S) :
    nxLin Vee S W (c • x) = c • nxLin Vee S W x := by
  rw [nxLin, nxLin, nxExt_smul, hamAct_smul, smul_comm, nxRes_smul]

/-- **Symmetry is preserved**: a solution of the linear truncated equation with potential `W(t)`
that starts from `P_S Ψ₀`, `Ψ₀` (anti)symmetric, is (anti)symmetric for all times, provided the
linear equation has unique solutions. -/
theorem nx_isSymm_of_unique {S : Finset (Fin N → Mom D)} (hS : NxPermInv S)
    (hVee : VeeAssumption Vee) {W : ℝ → Fn D} {T : ℝ} {ψ : ℝ → NxE S}
    (hψ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (nxLin Vee S (W t) (ψ t)) (Icc 0 T) t)
    (huniq : ∀ φ : ℝ → NxE S, φ 0 = ψ 0 →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt φ (nxLin Vee S (W t) (φ t)) (Icc 0 T) t) →
        ∀ t ∈ Icc 0 T, φ t = ψ t)
    (h0 : IsSymm fermionic (nxExt S (ψ 0))) :
    ∀ t ∈ Icc 0 T, IsSymm fermionic (nxExt S (ψ t)) := by
  intro t ht σ p
  set ε : ℂ := if fermionic then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1 with hε
  have hεε : ε * ε = 1 := by
    rw [hε]; split_ifs
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    · simp
  have hperm0 : nxPermL S σ (ψ 0) = ε • ψ 0 := by
    apply_fun nxExt S using fun x y h => by rw [← nxRes_ext x, ← nxRes_ext y, h]
    rw [nx_ext_permL hS, nxExt_smul]
    funext r; simp only [permWf, Pi.smul_apply, smul_eq_mul]; exact h0 σ r
  set Lσ := LinearMap.toContinuousLinearMap (nxPermL S σ)
  have hφ : ∀ u ∈ Icc 0 T, HasDerivWithinAt (fun u => ε • nxPermL S σ (ψ u))
      (nxLin Vee S (W u) (ε • nxPermL S σ (ψ u))) (Icc 0 T) u := by
    intro u hu
    have h : HasDerivWithinAt (fun u => ε • nxPermL S σ (ψ u))
        (ε • nxPermL S σ (nxLin Vee S (W u) (ψ u))) (Icc 0 T) u :=
      (((Lσ.restrictScalars ℝ).hasFDerivAt).comp_hasDerivWithinAt u (hψ u hu)).const_smul ε
    rwa [nx_permL_lin hS hVee, ← nx_lin_smul] at h
  have heq := huniq _ (by rw [hperm0, smul_smul, hεε, one_smul]) hφ t ht
  have hpt : nxPermL S σ (ψ t) = ε • ψ t :=
    calc nxPermL S σ (ψ t) = ε • (ε • nxPermL S σ (ψ t)) := by rw [smul_smul, hεε, one_smul]
      _ = ε • ψ t := by rw [heq]
  have := congrFun (congrArg (nxExt S) hpt) p
  rw [nx_ext_permL hS, nxExt_smul] at this
  simpa [permWf] using this

end DFT.Continuum.Torus.TimeDependent.Density
