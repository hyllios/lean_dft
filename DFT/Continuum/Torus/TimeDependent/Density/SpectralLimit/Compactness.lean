/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.GalerkinBounds

/-!
# Compactness of the interacting spectral approximation

## Main results

A cofinal sequence of normalized spectral solutions converges on the time interval supplied
by Lemma 3.7, uniformly in the mixed H¹₁ norm. Statements are (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter Topology MeasureTheory
open scoped lp

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)

local notation3 "S" => ↥(exchangeSector N D fermionic)

/-- Physical spectral solutions, their common estimates, and their strong limit. -/
structure SpectralLimitData (Vee : Fn D) (ρ ρ' ρ'' : ℝ → Fn D) (T τ B : ℝ) (x₀ : S)
    (L : ℕ → ℝ) (ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range) (x : ℝ → S) :
    Prop where
  strictMono : StrictMono L
  cofinal : Tendsto L atTop atTop
  eligible : ∀ n, 0 < L n ∧ 1 / 2 < ‖b.energyProjection E hf (L n) x₀‖
  init : ∀ n, let p : (b.energyProjection E hf (L n)).range :=
                  ⟨b.energyProjection E hf (L n) x₀, x₀, rfl⟩
              ψ n 0 = (‖p‖⁻¹ : ℝ) • p
  unit : ∀ n, ∀ t ∈ Icc 0 T, ‖ψ n t‖ = 1
  ode : ∀ n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (ψ n)
    (spectralLin b E hf (L n) Vee (nxU Vee ρ ρ' ρ'' T t (ψ n t).val.val) (ψ n t)) (Icc 0 T) t
  initial_limit : x 0 = x₀
  strong : ∀ t ∈ Icc 0 τ, Tendsto (fun n => (ψ n t).val) atTop (𝓝 (x t))
  uniform_h11 : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ,
    normH11Sq ((ψ n t).val.val - (x t).val) < ε
  continuous_h11 : ∀ t ∈ Icc 0 τ,
    Tendsto (fun s => normH11Sq ((x s).val - (x t).val)) (𝓝[Icc 0 τ] t) (𝓝 0)
  approx_h2 : ∀ n, ∀ t ∈ Icc 0 τ, MemHsN 2 (ψ n t).val.val ∧ normHsSqN 2 (ψ n t).val.val ≤ B
  approx_h12 : ∀ n, ∀ t ∈ Icc 0 τ, MemH12 (ψ n t).val.val ∧ normH12Sq (ψ n t).val.val ≤ B
  limit_h2 : ∀ t ∈ Icc 0 τ, MemHsN 2 (x t).val ∧ normHsSqN 2 (x t).val ≤ B
  limit_h12 : ∀ t ∈ Icc 0 τ, MemH12 (x t).val ∧ normH12Sq (x t).val ≤ B
  potential_integrable : ∀ n, IntervalIntegrable
    (fun t => normHsSq 2 (nxU Vee ρ ρ' ρ'' T t (ψ n t).val.val)) volume 0 τ
  potential_bound : ∀ n, (∫ t in (0 : ℝ)..τ,
    normHsSq 2 (nxU Vee ρ ρ' ρ'' T t (ψ n t).val.val)) ≤ B

omit [NeZero N] in
private theorem compact_norm_sq (z : ℓ²(Fin N → Mom D, ℂ)) : ‖z‖ ^ 2 = normL2SqN z := by
  simpa [normL2SqN] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z

private theorem compact_cutoffs (x₀ : S) (h₀ : ‖x₀‖ = 1) :
    ∃ L : ℕ → ℝ, StrictMono L ∧ Tendsto L atTop atTop ∧
      ∀ n, 0 < L n ∧ 1 / 2 < ‖b.energyProjection E hf (L n) x₀‖ := by
  have hp := ((spectralCutoff_projection b E hf).2 x₀).norm
  rw [h₀] at hp
  obtain ⟨d, hd⟩ := eventually_atTop.1 (hp.eventually_const_lt (by norm_num : (1 : ℝ) / 2 < 1))
  let a := max d 0 + 1
  refine ⟨fun n => (n : ℝ) + a, fun i j hij => add_lt_add_left (Nat.cast_lt.mpr hij) a,
    tendsto_atTop_add_const_right _ a tendsto_natCast_atTop_atTop, fun n => ?_⟩
  have hn : (0 : ℝ) ≤ n := by positivity
  exact ⟨by dsimp [a]; linarith [le_max_right d 0],
    hd _ (by dsimp [a]; linarith [le_max_left d 0])⟩

omit [NeZero N] in
/-- Uniform graph, mixed and time-Lipschitz bounds yield a strongly convergent subsequence
in the exchange sector. -/
theorem spectral_state_compactness {τ B K : ℝ} (z : ℕ → ℝ → S)
    (h₂ : ∀ n, ∀ t ∈ Icc 0 τ, MemHsN 2 (z n t).val ∧ normHsSqN 2 (z n t).val ≤ B)
    (h₁₂ : ∀ n, ∀ t ∈ Icc 0 τ, MemH12 (z n t).val ∧ normH12Sq (z n t).val ≤ B)
    (hLip : ∀ n, ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ,
      normL2SqN ((z n t).val - (z n s).val) ≤ K * |t - s| ^ 2) :
    ∃ (φ : ℕ → ℕ) (x : ℝ → S), StrictMono φ ∧
      (∀ t ∈ Icc 0 τ, Tendsto (fun n => z (φ n) t) atTop (𝓝 (x t))) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, normH11Sq ((z (φ n) t).val - (x t).val) < ε) ∧
      (∀ t ∈ Icc 0 τ, Tendsto (fun s => normH11Sq ((x s).val - (x t).val))
        (𝓝[Icc 0 τ] t) (𝓝 0)) ∧
      (∀ t ∈ Icc 0 τ, MemHsN 2 (x t).val ∧ normHsSqN 2 (x t).val ≤ B) ∧
      (∀ t ∈ Icc 0 τ, MemH12 (x t).val ∧ normH12Sq (x t).val ≤ B) := by
  classical
  obtain ⟨φ, u, hφ, hcoef, hu₂, hu₁₂, _, huni, hcont⟩ :=
    lemma39_compactness (Ψ := fun n t => (z n t).val) h₂ h₁₂ hLip
  have hsym t (ht : t ∈ Icc 0 τ) : IsSymm fermionic (u t) :=
    nx_isSymm_of_tendsto (Eventually.of_forall fun k => (z (φ k) t).property) (hcoef t ht)
  have hmem t (ht : t ∈ Icc 0 τ) : Memℓp (u t) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa [MemL2N] using (hu₂ t ht).1.memL2N
  let x (t : ℝ) : S := if ht : t ∈ Icc 0 τ then ⟨⟨u t, hmem t ht⟩, hsym t ht⟩ else 0
  have hx t (ht : t ∈ Icc 0 τ) : ⇑(x t).val = u t := by simp only [x, dite_eq_left ht]
  refine ⟨φ, x, hφ, ?_, ?_, ?_, fun t ht => hx t ht ▸ hu₂ t ht,
    fun t ht => hx t ht ▸ hu₁₂ t ht⟩
  · intro t ht
    have hsmall : Tendsto (fun k => normH11Sq (⇑(z (φ k) t).val - u t)) atTop (𝓝 0) := by
      rw [tendsto_order]
      exact ⟨fun r hr => Eventually.of_forall fun _ => hr.trans_le (normH11Sq_nonneg' _),
        fun r hr => (huni r hr).mono fun _ hk => hk t ht⟩
    have hq : Tendsto (fun k => ‖z (φ k) t - x t‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun k => ?_) hsmall
      rw [show ‖z (φ k) t - x t‖ ^ 2 = normL2SqN ((z (φ k) t).val - (x t).val) from
        compact_norm_sq ((z (φ k) t).val - (x t).val), lp.coeFn_sub, hx t ht]
      exact nx_normL2SqN_le_H11 ((nx_H11_le_H12 (h₁₂ (φ k) t ht).1).1.sub
        (nx_H11_le_H12 (hu₁₂ t ht).1).1)
    exact tendsto_iff_norm_sub_tendsto_zero.2 (by simpa using hq.sqrt)
  · intro ε hε
    filter_upwards [huni ε hε] with k hk t ht
    rw [lp.coeFn_sub, hx t ht]
    exact hk t ht
  · intro t ht
    refine (hcont t ht).congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)
    simp only [lp.coeFn_sub, hx t ht, hx s hs]

/-- A cofinal family for an arbitrary prescribed nonlinear field. The stored ODE
uses the actual finite-space field and the stored bounds control its weak limit. -/
structure SpectralFlowLimitData (Vee : Fn D) (G : ℝ → Wf N D → Fn D) (T τ B : ℝ) (x₀ : S)
    (L : ℕ → ℝ) (ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range) (x : ℝ → S) :
    Prop where
  strictMono : StrictMono L
  cofinal : Tendsto L atTop atTop
  eligible : ∀ n, 0 < L n ∧ 1 / 2 < ‖b.energyProjection E hf (L n) x₀‖
  init : ∀ n, let p : (b.energyProjection E hf (L n)).range :=
                  ⟨b.energyProjection E hf (L n) x₀, x₀, rfl⟩
              ψ n 0 = (‖p‖⁻¹ : ℝ) • p
  unit : ∀ n, ∀ t ∈ Icc 0 T, ‖ψ n t‖ = 1
  ode : ∀ n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (ψ n)
    (spectralLin b E hf (L n) Vee (G t (ψ n t).val.val) (ψ n t)) (Icc 0 T) t
  rhs_continuous : ∀ n, ContinuousOn
    (fun t => spectralLin b E hf (L n) Vee (G t (ψ n t).val.val) (ψ n t)) (Icc 0 T)
  initial_limit : x 0 = x₀
  strong : ∀ t ∈ Icc 0 τ, Tendsto (fun n => (ψ n t).val) atTop (𝓝 (x t))
  uniform_h11 : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ,
    normH11Sq ((ψ n t).val.val - (x t).val) < ε
  continuous_h11 : ∀ t ∈ Icc 0 τ,
    Tendsto (fun s => normH11Sq ((x s).val - (x t).val)) (𝓝[Icc 0 τ] t) (𝓝 0)
  approx_h2 : ∀ n, ∀ t ∈ Icc 0 τ, MemHsN 2 (ψ n t).val.val ∧ normHsSqN 2 (ψ n t).val.val ≤ B
  approx_h12 : ∀ n, ∀ t ∈ Icc 0 τ, MemH12 (ψ n t).val.val ∧ normH12Sq (ψ n t).val.val ≤ B
  limit_h2 : ∀ t ∈ Icc 0 τ, MemHsN 2 (x t).val ∧ normHsSqN 2 (x t).val ≤ B
  limit_h12 : ∀ t ∈ Icc 0 τ, MemH12 (x t).val ∧ normH12Sq (x t).val ≤ B
  potential_integrable : ∀ n, IntervalIntegrable
    (fun t => normHsSq 2 (G t (ψ n t).val.val)) volume 0 τ
  potential_bound : ∀ n, (∫ t in (0 : ℝ)..τ,
    normHsSq 2 (G t (ψ n t).val.val)) ≤ B

set_option maxHeartbeats 1200000 in -- Extract and normalize dependent spectral solutions.
/-- Compactness of normalized projected solutions on their common interval,
independent of the constitutive formula for the multiplicative potential. -/
theorem spectral_flow_compactness
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
    (hD : D ≤ 3) (hv : VeeAssumption Vee) {T τ C : ℝ} (hτ : τ ∈ Ioc 0 T) (hC : 0 ≤ C)
    (x₀ : S) (hunit₀ : ‖x₀‖ = 1) (G : ℝ → Wf N D → Fn D)
    (hsol : ∀ L > (0 : ℝ), 1 / 2 < ‖b.energyProjection E hf L x₀‖ →
      let p : (b.energyProjection E hf L).range := ⟨b.energyProjection E hf L x₀, x₀, rfl⟩
      ∃ ψ : ℝ → (b.energyProjection E hf L).range,
        let Φ := fun t => ((ψ t).val.val : Wf N D)
        let F := fun t => spectralLin b E hf L Vee (G t (Φ t)) (ψ t)
        ψ 0 = (‖p‖⁻¹ : ℝ) • p ∧ (∀ t ∈ Icc 0 T, ‖ψ t‖ = 1 ∧
          HasDerivWithinAt ψ (F t) (Icc 0 T) t) ∧ ContinuousOn F (Icc 0 T) ∧
        (∀ t ∈ Icc 0 τ, normH12Sq (Φ t) ≤ C ∧ √(normHsSqN 2 (Φ t)) ≤ C ∧ ‖F t‖ ≤ C) ∧
        IntervalIntegrable (fun t => normHsSq 2 (G t (Φ t))) volume 0 τ ∧
        (∫ t in (0 : ℝ)..τ, normHsSq 2 (G t (Φ t))) ≤ C) :
    ∃ B ≥ 0, ∃ (L : ℕ → ℝ) (ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range)
      (x : ℝ → S), SpectralFlowLimitData b E hf Vee G T τ B x₀ L ψ x := by
  classical
  obtain ⟨l, hlm, hlt, hle⟩ := compact_cutoffs b E hf x₀ hunit₀
  choose ψ hi hd hfc hb hwi hwb using fun n => hsol (l n) (hle n).1 (hle n).2
  let B := C + C ^ 2
  have hCB : C ≤ B := by dsimp [B]; nlinarith [sq_nonneg C]
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
  let z (n : ℕ) (t : ℝ) : S := (ψ n t).val
  have hdom n t : MemHsN 2 (z n t).val ∧ MemH12 (z n t).val := by
    obtain ⟨_, _, h⟩ := spectral_current_control b E hf (l n) he hD hv
    exact ⟨(h (ψ n t)).1, (h (ψ n t)).2.1⟩
  have h₂ n t (ht : t ∈ Icc 0 τ) : MemHsN 2 (z n t).val ∧ normHsSqN 2 (z n t).val ≤ B := by
    refine ⟨(hdom n t).1, ?_⟩
    have h := (hb n t ht).2.1
    change √(normHsSqN 2 (z n t).val) ≤ C at h
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt (ne_normHsSqN_nonneg _ _)] at hh
    dsimp [B]
    linarith
  have h₁₂ n t (ht : t ∈ Icc 0 τ) : MemH12 (z n t).val ∧ normH12Sq (z n t).val ≤ B :=
    ⟨(hdom n t).2, (hb n t ht).1.trans hCB⟩
  have hLip n s (hs : s ∈ Icc 0 τ) t (ht : t ∈ Icc 0 τ) :
      normL2SqN ((z n t).val - (z n s).val) ≤ C ^ 2 * |t - s| ^ 2 := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := C)
      (fun u hu => ((hd n u (hsub hu)).2).mono hsub) (fun u hu => (hb n u hu).2.2)
      (convex_Icc 0 τ) hs ht
    rw [Real.norm_eq_abs] at h
    rw [← compact_norm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  obtain ⟨φ, x, hφ, hs, hu, hc, hx₂, hx₁₂⟩ := spectral_state_compactness z h₂ h₁₂ hLip
  let L := l ∘ φ
  have hL : Tendsto L atTop atTop := hlt.comp hφ.tendsto_atTop
  refine ⟨B, hC.trans hCB, L, fun n => ψ (φ n), x, hlm.comp hφ, hL,
    fun n => hle (φ n), fun n => hi (φ n), fun n t ht => (hd (φ n) t ht).1,
    fun n t ht => (hd (φ n) t ht).2, fun n => hfc (φ n), ?_, hs, hu, hc, fun n => h₂ (φ n),
    fun n => h₁₂ (φ n), hx₂, hx₁₂, fun n => hwi (φ n), fun n => (hwb (φ n)).trans hCB⟩
  have hp := ((spectralCutoff_projection b E hf).2 x₀).comp hL
  have hr := hp.norm.inv₀ (by simp [hunit₀])
  have hinit : Tendsto (fun n => z (φ n) 0) atTop (𝓝 x₀) := by
    have h := hr.smul hp
    rw [hunit₀, inv_one, one_smul] at h
    refine h.congr fun n => ?_
    change _ = (ψ (φ n) 0).val
    rw [hi]
    rfl
  exact tendsto_nhds_unique (hs 0 ⟨le_rfl, hτ.1.le⟩) hinit

set_option maxHeartbeats 1200000 in -- Extract and normalize dependent spectral solutions.
/-- Lemma 3.7 yields a cofinal convergent sequence of actual interacting energy cutoffs. -/
theorem spectral_compactness
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
    (hD : D ≤ 3) (hv : VeeAssumption Vee) {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ} (x₀ : S)
    (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c) :
    ∃ τ ∈ Ioc 0 T, ∃ B ≥ 0, ∃ (L : ℕ → ℝ)
      (ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range) (x : ℝ → S),
      SpectralLimitData b E hf Vee ρ ρ' ρ'' T τ B x₀ L ψ x := by
  classical
  have hnorm := compact_norm_sq x₀.val
  rw [data.normalized] at hnorm
  have hunit₀ : ‖x₀‖ = 1 := by change ‖x₀.val‖ = 1; nlinarith [norm_nonneg x₀.val]
  obtain ⟨τ, hτ, C, hC, hsol⟩ := paper_lemma_3_7 b E hf he hD hv x₀ data
  let G : ℝ → Wf N D → Fn D := nxU Vee ρ ρ' ρ'' T
  obtain ⟨B, hB, L, ψ, x, h⟩ := spectral_flow_compactness b E hf he hD hv hτ hC x₀ hunit₀ G
    (fun L hL hp => by
      obtain ⟨ψ, hi, hd, hc, hb, _, _, hw, hw'⟩ := hsol L hL hp
      exact ⟨ψ, hi, hd, hc, fun t ht => (hb t ht).2, hw, hw'⟩)
  exact ⟨τ, hτ, B, hB, L, ψ, x, h.strictMono, h.cofinal, h.eligible, h.init, h.unit, h.ode,
    h.initial_limit, h.strong, h.uniform_h11, h.continuous_h11, h.approx_h2, h.approx_h12,
    h.limit_h2, h.limit_h12, h.potential_integrable, h.potential_bound⟩

end DFT.Continuum.Torus.TimeDependent.Density
