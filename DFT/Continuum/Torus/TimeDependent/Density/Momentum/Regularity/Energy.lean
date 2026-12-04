/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.EnergyPropagation
import Mathlib.Analysis.ODE.Gronwall

/-!
# The regularized energy `E₂^M` along a solution (proof of Lemma 3.12, first part)

For a solution `Ψ ∈ C⁰([0,T]; H²) ∩ C¹([0,T]; L²)` of `i∂ₜΨ = H_W Ψ` we consider
`E^M(t) = Re ⟨Ψ, (H₀ + K) Ψ⟩ + Re ⟨bΨ, (H₀ + K) bΨ⟩`, `b = b_M(𝒫) = |𝒫|²_M` (`rgEM`).

* `rg_Qf_bounds`: for `K ≥ K₀` the form `Q(Φ) = Re ⟨Φ, (H₀ + K)Φ⟩` is equivalent to `‖Φ‖²_{H¹}`
  (form bound of `V_ee`); hence `Ē/2 ≤ E^M ≤ C Ē`.
* `rg_EM_deriv`: `E^M` is continuous on `[0,T]` with derivative `rgD` (`Lemma 3.8`), by the
  product rule for `Re ⟨δ, Aδ⟩` (`ne_quad_deriv`) and the equation; since `b` is bounded,
  `bΨ ∈ C⁰H² ∩ C¹L²` as well.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## Multiplication by a bounded function of `𝒫` along curves -/

section Curves

variable {g : Mom D → ℝ} {G : ℝ} (hg : ∀ P, |g P| ≤ G)
include hg

theorem rg_contHsN_rgMul {Ψ : ℝ → Wf N D} {T : ℝ} (hΨ : ContHsN 2 Ψ T) :
    ContHsN 2 (fun t => rgMul g (Ψ t)) T := by
  have hw : ∀ p : Fin N → Mom D, 0 ≤ 1 + kSqN p ^ 2 := fun p => by
    have := kSqN_nonneg p; positivity
  refine ⟨fun t ht => (rg_rgMul_weighted hg hw (hΨ.1 t ht)).1, fun t ht => ?_⟩
  have h0 := hΨ.2 t ht
  refine squeeze_zero' (Eventually.of_forall fun _ => ne_normHsSqN_nonneg 2 _) ?_
    (by simpa using h0.const_mul (G ^ 2))
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [← rgMul_sub]
  exact (rg_rgMul_weighted hg hw (ne_memHsN_sub (hΨ.1 u hu) (hΨ.1 t ht))).2

theorem rg_hasDerivL2N_rgMul {Ψ Ψ' : ℝ → Wf N D} {T : ℝ} (hΨ : ∀ t ∈ Icc 0 T, MemL2N (Ψ t))
    (hd : HasDerivL2N Ψ Ψ' T) :
    HasDerivL2N (fun t => rgMul g (Ψ t)) (fun t => rgMul g (Ψ' t)) T := by
  have hw : ∀ p : Fin N → Mom D, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have key : ∀ X : Wf N D, MemL2N X → MemL2N (rgMul g X) ∧
      normL2SqN (rgMul g X) ≤ G ^ 2 * normL2SqN X := fun X hX => by
    have h := rg_rgMul_weighted hg hw (Summable.congr hX fun p => (one_mul _).symm)
    refine ⟨Summable.congr h.1 fun p => one_mul _, ?_⟩
    have e1 : ∑' p, (1 : ℝ) * ‖rgMul g X p‖ ^ 2 = normL2SqN (rgMul g X) :=
      tsum_congr fun p => one_mul _
    have e2 : ∑' p, (1 : ℝ) * ‖X p‖ ^ 2 = normL2SqN X := tsum_congr fun p => one_mul _
    rw [← e1, ← e2]; exact h.2
  refine ⟨fun t ht => (key _ (hd.1 t ht)).1, fun t ht => ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => ne_normL2SqN_nonneg _) ?_
    (by simpa using (hd.2 t ht).const_mul (G ^ 2))
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [← rgMul_sub, ← rgMul_rsmul, ← rgMul_sub]
  exact (key _ ((((hΨ u hu.1).sub (hΨ t ht)).smul _).sub (hd.1 t ht))).2

end Curves

/-! ## The form `Q(Φ) = Re ⟨Φ, (H₀ + K) Φ⟩` -/

/-- The form `Q(Φ) = ∑ (|p⃗|² + K) |Φ̂|² + Re ⟨Φ, V_ee Φ⟩`, defined on `H¹`. -/
noncomputable def rgQf [NeZero N] (Vee : Fn D) (K : ℝ) (Φ : Wf N D) : ℝ :=
  ∑' p, (kSqN p + K) * ‖Φ p‖ ^ 2 + (innerN Φ (veeAct Vee Φ)).re

section NeZero

variable [NeZero N] {Vee : Fn D} (hVee : VeeAssumption Vee)
include hVee

theorem rg_Q_eq (K : ℝ) {Φ : Wf N D} (hΦ : MemHsN 2 Φ) :
    (innerN Φ (hamK Vee K Φ)).re = rgQf Vee K Φ := by
  obtain ⟨Cv, -, hv⟩ := ne_veeAct_bound (N := N) hVee
  have hΦ2 := hΦ.memL2N
  have hk := rg_kap_memL2N K hΦ
  have hvv := (hv Φ (ne_memHsN_one hΦ).1).1
  rw [rg_hamK_eq_kap, ne_inner_add_right (ne_summable_inner hΦ2 hk)
    (ne_summable_inner hΦ2 hvv), Complex.add_re, rgQf]
  congr 1
  rw [innerN, Complex.re_tsum (ne_summable_inner hΦ2 hk)]
  refine tsum_congr fun p => ?_
  simp only [rgKap, kinAct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show conj (Φ p) * ((kSqN p : ℂ) * Φ p + (K : ℂ) * Φ p)
      = (((kSqN p + K) * ‖Φ p‖ ^ 2 : ℝ) : ℂ) by
    rw [show conj (Φ p) * ((kSqN p : ℂ) * Φ p + (K : ℂ) * Φ p)
      = ((kSqN p : ℂ) + K) * (conj (Φ p) * Φ p) by ring, Complex.conj_mul']
    push_cast; ring]
  exact Complex.ofReal_re _

/-- **The form is equivalent to `H¹`**: there is `K₀ ≥ 0` such that for `K ≥ K₀`,
`‖Φ‖²_{H¹}/2 ≤ Q(Φ) ≤ (2 + K + K₀)‖Φ‖²_{H¹}` for `Φ ∈ H¹`. -/
theorem rg_Qf_bounds : ∃ K₀ ≥ 0, ∀ K ≥ K₀, ∀ Φ : Wf N D, MemHsN 1 Φ →
    normHsSqN 1 Φ / 2 ≤ rgQf Vee K Φ ∧ rgQf Vee K Φ ≤ (2 + K + K₀) * normHsSqN 1 Φ := by
  obtain ⟨Cv, hCv, hv⟩ := ne_veeAct_bound (N := N) hVee
  refine ⟨1 + Cv / 2, by positivity, fun K hK Φ hΦ => ?_⟩
  have hΦ2 : MemL2N Φ := Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun p => le_mul_of_one_le_left (sq_nonneg _) (by
      have := kSqN_nonneg p; simp only [pow_one]; linarith)) hΦ
  obtain ⟨hvm, hvle⟩ := hv Φ hΦ
  set n0 := normL2SqN Φ
  set n1 := normHsSqN 1 Φ
  have hn0 : 0 ≤ n0 := ne_normL2SqN_nonneg Φ
  have hK0 : 0 ≤ K := by linarith
  have hks : Summable fun p => kSqN p * ‖Φ p‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun p => mul_nonneg (kSqN_nonneg p) (sq_nonneg _))
      (fun p => by simp only [pow_one]; nlinarith [sq_nonneg ‖Φ p‖]) hΦ
  set kin := ∑' p, kSqN p * ‖Φ p‖ ^ 2
  have hn1 : n1 = n0 + kin := by
    simp only [n1, n0, kin, normHsSqN, normL2SqN, pow_one]
    rw [← hΦ2.tsum_add hks]
    exact tsum_congr fun p => by ring
  have hkin0 : 0 ≤ kin := tsum_nonneg fun p => mul_nonneg (kSqN_nonneg p) (sq_nonneg _)
  have hsum : ∑' p, (kSqN p + K) * ‖Φ p‖ ^ 2 = kin + K * n0 := by
    rw [show (fun p => (kSqN p + K) * ‖Φ p‖ ^ 2)
      = fun p => kSqN p * ‖Φ p‖ ^ 2 + K * ‖Φ p‖ ^ 2 from funext fun p => by ring,
      hks.tsum_add (hΦ2.mul_left K), tsum_mul_left]
    rfl
  -- `|Re ⟨Φ, V_ee Φ⟩| ≤ √n0 √(Cv n1) ≤ n1/2 + Cv n0/2`
  have hre : |(innerN Φ (veeAct Vee Φ)).re| ≤ n1 / 2 + Cv / 2 * n0 := by
    have h1 := (Complex.abs_re_le_norm _).trans (ne_norm_inner_le hΦ2 hvm)
    have h2 : √(normL2SqN (veeAct Vee Φ)) ≤ √(Cv * n1) := Real.sqrt_le_sqrt hvle
    have hn1' : 0 ≤ n1 := ne_normHsSqN_nonneg 1 Φ
    have h3 : √n0 * √(Cv * n1) ≤ n1 / 2 + Cv / 2 * n0 := by
      rw [← Real.sqrt_mul hn0, show n1 / 2 + Cv / 2 * n0 = √((n1 / 2 + Cv / 2 * n0) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (n1 - Cv * n0)])
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)).trans h3)
  have hre' := abs_le.mp hre
  rw [rgQf, hsum]
  have hKK : 0 ≤ K - 1 - Cv / 2 := by linarith
  constructor
  · nlinarith [mul_nonneg hKK hn0]
  · nlinarith [mul_nonneg hK0 hkin0, mul_nonneg hCv hkin0, mul_nonneg hCv hn0]

/-- `⟨Φ, (H₀ + K)Φ⟩` is real on `H²`. -/
theorem rg_im_inner_hamK (K : ℝ) {Φ : Wf N D} (hΦ : MemHsN 2 Φ) :
    (innerN Φ (hamK Vee K Φ)).im = 0 := by
  have h := rg_hamK_sym hVee K hΦ hΦ
  rw [ne_inner_conj (hamK Vee K Φ) Φ] at h
  have := congrArg Complex.im h
  rw [Complex.conj_im] at this
  linarith

/-- **The derivative identity**: if `i Φ' = (H₀ + K)Φ - KΦ + Y` with `Φ ∈ H²`, `Y ∈ L²`, then
`2 Re ⟨Φ', (H₀ + K)Φ⟩ = 2 Im ⟨(H₀ + K)Φ, Y⟩`. -/
theorem rg_re_deriv_eq (K : ℝ) {Φ Φ' Y : Wf N D} (hΦ : MemHsN 2 Φ) (hY : MemL2N Y)
    (h : I • Φ' = hamK Vee K Φ - (K : ℂ) • Φ + Y) :
    2 * (innerN Φ' (hamK Vee K Φ)).re = 2 * (innerN (hamK Vee K Φ) Y).im := by
  obtain ⟨CH, -, hH⟩ := rg_hamK_bound (N := N) hVee K
  set H := hamK Vee K Φ
  have hHm := (hH Φ hΦ).1
  have hΦ2 := hΦ.memL2N
  have hKΦ := rg_memL2N_csmul (K : ℂ) hΦ2
  have hΦ' : Φ' = (-I) • (H - (K : ℂ) • Φ + Y) := by
    rw [← h, smul_smul]; simp
  have e : innerN Φ' H = I * (innerN H H - (K : ℂ) * innerN Φ H + innerN Y H) := by
    rw [hΦ', ne_inner_smul_left, map_neg, Complex.conj_I, neg_neg,
      ne_inner_add_left (ne_summable_inner (hHm.sub hKΦ) hHm) (ne_summable_inner hY hHm),
      ne_inner_sub_left (ne_summable_inner hHm hHm) (ne_summable_inner hKΦ hHm),
      ne_inner_smul_left, Complex.conj_ofReal]
  have hHH : (innerN H H).im = 0 := by rw [ne_inner_self]; exact Complex.ofReal_im _
  have hΦH : (innerN Φ H).im = 0 := rg_im_inner_hamK hVee K hΦ
  have hYH : (innerN Y H).im = -(innerN H Y).im := by
    rw [ne_inner_conj H Y, Complex.conj_im]; ring
  rw [e]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hHH, hΦH, hYH]
  ring

omit hVee [NeZero N] in
/-- `H_V = (H₀ + K) - K + ∑ⱼ V(x_j)`. -/
theorem rg_hamAct_eq (Vee V : Fn D) (K : ℝ) (Φ : Wf N D) :
    hamAct Vee V Φ = hamK Vee K Φ - (K : ℂ) • Φ + potAct V Φ := by
  have h0 : potAct (0 : Fn D) Φ = 0 := by funext p; simp [potAct]
  rw [hamK, hamAct, hamAct, h0]
  abel

/-- The regularized energy `E^M(t) = Re ⟨Ψ, (H₀ + K)Ψ⟩ + Re ⟨bΨ, (H₀ + K)bΨ⟩`. -/
noncomputable def rgEM (Vee : Fn D) (K M : ℝ) (Φ : Wf N D) : ℝ :=
  (innerN Φ (hamK Vee K Φ)).re + (innerN (rgMul (rgB M) Φ) (hamK Vee K (rgMul (rgB M) Φ))).re

omit hVee in
theorem rg_EM_eq (hVee : VeeAssumption Vee) (K M : ℝ) {Φ : Wf N D} (hΦ : MemHsN 2 Φ) :
    rgEM Vee K M Φ = rgQf Vee K Φ + rgQf Vee K (rgMul (rgB M) Φ) := by
  rw [rgEM, rg_Q_eq hVee K hΦ, rg_Q_eq hVee K (rg_memHsN_rgMul_b 2 M hΦ)]

/-- **The derivative of the regularized energy along a solution** (Lemma 3.12, first step):
`E^M` is continuous on `[0,T]` with derivative `rgD` of Lemma 3.8. -/
theorem rg_EM_deriv (hD : D ≤ 3) (K M : ℝ) {W : ℝ → Fn D} {Ψ₀ : Wf N D} {T : ℝ}
    {Ψ : ℝ → Wf N D} (hsol : IsSolution Vee W Ψ₀ T Ψ) (hW : ∀ t ∈ Icc 0 T, MemHs 2 (W t)) :
    ContinuousOn (fun t => rgEM Vee K M (Ψ t)) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => rgEM Vee K M (Ψ t))
        (rgD Vee K M (W t) (Ψ t)) (Icc 0 T) t := by
  obtain ⟨CH, -, hH⟩ := rg_hamK_bound (N := N) hVee K
  obtain ⟨hc, -, Ψ', hd, -, heq⟩ := hsol
  have hlin := fun (a b : Wf N D) (ha : MemHsN 2 a) (hb : MemHsN 2 b) => rg_hamK_sub hVee K ha hb
  have hsym := fun (a b : Wf N D) (ha : MemHsN 2 a) (hb : MemHsN 2 b) => rg_hamK_sym hVee K ha hb
  have hb := rg_rgB_abs_le (D := D) M
  obtain ⟨c1, d1⟩ := ne_quad_deriv hlin hH hsym hc hd
  obtain ⟨c2, d2⟩ := ne_quad_deriv hlin hH hsym (rg_contHsN_rgMul hb hc)
    (rg_hasDerivL2N_rgMul hb (fun t ht => (hc.1 t ht).memL2N) hd)
  refine ⟨c1.add c2, fun t ht => ?_⟩
  have hΨt := hc.1 t ht
  have hpot : MemL2N (potAct (W t) (Ψ t)) := rg_potAct_memL2N hD (hW t ht) hΨt
  have e1 := rg_re_deriv_eq hVee K hΨt hpot (by rw [heq t ht, rg_hamAct_eq _ _ K])
  have e2 := rg_re_deriv_eq hVee K (rg_memHsN_rgMul_b 2 M hΨt) (rg_memL2N_rgMul_b M hpot)
    (Φ' := rgMul (rgB M) (Ψ' t)) (by
      rw [← rgMul_smul, heq t ht, rg_hamAct_eq _ _ K, rg_hamK_rgMul]
      funext p; simp only [rgMul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
  have := (d1 t ht).add (d2 t ht)
  rw [e1, e2] at this
  exact this

omit hVee [NeZero N] in
/-- A curve in `C⁰([0,T]; H²)` is bounded in `H²`. -/
theorem rg_contHsN_bdd {Ψ : ℝ → Wf N D} {T : ℝ} (hΨ : ContHsN 2 Ψ T) :
    ∃ B : ℝ, ∀ t ∈ Icc 0 T, normHsSqN 2 (Ψ t) ≤ B :=
  bdd_of_tendsto_weighted (w := fun p => 1 + kSqN p ^ 2)
    (fun p => by have := kSqN_nonneg p; positivity) hΨ.1 hΨ.2

omit hVee [NeZero N] in
/-- `Ē_M(Ψ) ≤ ‖Ψ‖²_{H¹₂}`. -/
theorem rg_rgEbar_le_H12 (M : ℝ) {Ψ : Wf N D} (hΨ1 : MemHsN 1 Ψ) (hΨ : MemH12 Ψ) :
    rgEbar M Ψ ≤ normH12Sq Ψ := by
  have hle : ∀ p, (1 + kSqN p) * (1 + rgB M (totalMom p) ^ 2) * ‖Ψ p‖ ^ 2
      ≤ (1 + kSq (totalMom p) ^ 2) * (1 + kSqN p) * ‖Ψ p‖ ^ 2 := fun p => by
    have h1 := pow_le_pow_left₀ (rgB_nonneg M _) (rgB_le M (totalMom p)) 2
    have h2 : 0 ≤ (1 + kSqN p) * ‖Ψ p‖ ^ 2 :=
      mul_nonneg (by have := kSqN_nonneg p; linarith) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  rw [rg_rgEbar_eq M hΨ1, normH12Sq]
  exact Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun p => mul_nonneg (mul_nonneg
    (by have := kSqN_nonneg p; linarith) (by positivity)) (sq_nonneg _)) hle hΨ) hΨ

omit hVee [NeZero N] in
/-- **Removing the truncation**: a bound `Ē_M(Ψ) ≤ B` for every `M ≥ 0` gives `Ψ ∈ H¹₂` with
`‖Ψ‖²_{H¹₂} ≤ B` (on a finite set of momenta, `b_M(P) = |P|²` once `M` is large). -/
theorem rg_H12_of_rgEbar {Ψ : Wf N D} (hΨ1 : MemHsN 1 Ψ) {B : ℝ}
    (hB : ∀ M ≥ 0, rgEbar M Ψ ≤ B) : MemH12 Ψ ∧ normH12Sq Ψ ≤ B := by
  have h0 : 0 ≤ fun p : Fin N → Mom D => (1 + kSq (totalMom p) ^ 2) * (1 + kSqN p) * ‖Ψ p‖ ^ 2 :=
    fun p => mul_nonneg (mul_nonneg (by positivity) (by have := kSqN_nonneg p; linarith))
      (sq_nonneg _)
  have hfin : ∀ u : Finset (Fin N → Mom D),
      ∑ p ∈ u, (1 + kSq (totalMom p) ^ 2) * (1 + kSqN p) * ‖Ψ p‖ ^ 2 ≤ B := by
    intro u
    set M := √(∑ p ∈ u, kSq (totalMom p)) with hMdef
    have hM : 0 ≤ M := Real.sqrt_nonneg _
    have hb : ∀ p ∈ u, rgB M (totalMom p) = kSq (totalMom p) := fun p hp => by
      rw [rgB, min_eq_left]
      rw [hMdef, Real.sq_sqrt (Finset.sum_nonneg fun p _ => kSq_nonneg _)]
      exact Finset.single_le_sum (f := fun p => kSq (totalMom p)) (fun p _ => kSq_nonneg _) hp
    have hEs : Summable fun p => (1 + kSqN p) * (1 + rgB M (totalMom p) ^ 2) * ‖Ψ p‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun p => mul_nonneg (mul_nonneg
        (by have := kSqN_nonneg p; linarith) (by positivity)) (sq_nonneg _)) (fun p => ?_)
        (hΨ1.mul_left (1 + M ^ 4))
      have h1 : rgB M (totalMom p) ^ 2 ≤ M ^ 4 := by
        have := pow_le_pow_left₀ (rgB_nonneg M _) (rgB_le_sq M (totalMom p)) 2
        nlinarith [this]
      have h2 : 0 ≤ (1 + kSqN p) * ‖Ψ p‖ ^ 2 :=
        mul_nonneg (by have := kSqN_nonneg p; linarith) (sq_nonneg _)
      simp only [pow_one]
      nlinarith [mul_le_mul_of_nonneg_left h1 h2]
    calc ∑ p ∈ u, (1 + kSq (totalMom p) ^ 2) * (1 + kSqN p) * ‖Ψ p‖ ^ 2
        = ∑ p ∈ u, (1 + kSqN p) * (1 + rgB M (totalMom p) ^ 2) * ‖Ψ p‖ ^ 2 :=
          Finset.sum_congr rfl fun p hp => by rw [hb p hp]; ring
      _ ≤ ∑' p, (1 + kSqN p) * (1 + rgB M (totalMom p) ^ 2) * ‖Ψ p‖ ^ 2 :=
          hEs.sum_le_tsum u (fun p _ => mul_nonneg (mul_nonneg
            (by have := kSqN_nonneg p; linarith) (by positivity)) (sq_nonneg _))
      _ = rgEbar M Ψ := (rg_rgEbar_eq M hΨ1).symm
      _ ≤ B := hB M hM
  exact ⟨summable_of_sum_le h0 hfin, Real.tsum_le_of_sum_le h0 hfin⟩

/-- **The uniform bounds of Lemma 3.12** (`D ≤ 3`): for a solution of `i∂ₜΨ = H_W Ψ` in
`C⁰H² ∩ C¹L²` with `W` real and bounded in `H²`, (anti)symmetric `Ψ₀ ∈ H¹₂` and current
`∇·j_Ψ` bounded in `H²`, there is `K ≥ 0` such that `Ψ` is bounded in `H¹₂` and the regularized
energies `E^M(Ψ(t))` are Lipschitz in `t`, uniformly in `M ≥ 0`. -/
theorem rg_uniform (hD : D ≤ 3) {T : ℝ} (hT : 0 ≤ T) {W : ℝ → Fn D} {Ψ₀ : Wf N D} {Ψ : ℝ → Wf N D}
    {fermionic : Bool} (hsol : IsSolution Vee W Ψ₀ T Ψ) (hWb : BddHs 2 W T)
    (hWr : ∀ t ∈ Icc 0 T, IsReal (W t)) (h0sym : IsSymm fermionic Ψ₀) (hΨ₀ : MemH12 Ψ₀)
    (hdiv : ∃ B, ∀ t ∈ Icc 0 T, MemHs 2 (divCurrent (Ψ t)) ∧ normHsSq 2 (divCurrent (Ψ t)) ≤ B) :
    ∃ K ≥ 0, ∃ B L : ℝ, (∀ t ∈ Icc 0 T, MemH12 (Ψ t) ∧ normH12Sq (Ψ t) ≤ B) ∧
      ∀ M ≥ 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |rgEM Vee K M (Ψ t) - rgEM Vee K M (Ψ s)| ≤ L * |t - s| := by
  obtain ⟨K, hK, hQ⟩ := rg_Qf_bounds (N := N) hVee
  obtain ⟨CD, hCD, hDb⟩ := rg_D_bound (N := N) hD hVee hK
  obtain ⟨BW, hBW⟩ := hWb
  obtain ⟨BΨ, hBΨ⟩ := rg_contHsN_bdd hsol.1
  obtain ⟨Bd, hBd⟩ := hdiv
  have hsym : ∀ t ∈ Icc 0 T, IsSymm fermionic (Ψ t) :=
    IsSolution.isSymm hD hVee (fun t ht => ⟨hWr t ht, memHs_mono (by norm_num) (hBW t ht).1⟩)
      h0sym hsol
  have hH2 : ∀ t ∈ Icc 0 T, MemHsN 2 (Ψ t) := hsol.1.1
  -- `E^M ≥ Ē/2 ≥ 0`
  have hEb : ∀ M ≥ 0, ∀ t ∈ Icc 0 T, rgEbar M (Ψ t) / 2 ≤ rgEM Vee K M (Ψ t) := by
    intro M hM t ht
    have h1 := (hQ K le_rfl (Ψ t) (ne_memHsN_one (hH2 t ht)).1).1
    have h2 := (hQ K le_rfl _ (ne_memHsN_one (rg_memHsN_rgMul_b 2 M (hH2 t ht))).1).1
    rw [rg_EM_eq hVee K M (hH2 t ht), rgEbar]
    linarith
  set c := CD * √BW with hc
  have hBW0 : ∀ t ∈ Icc 0 T, 0 ≤ BW := fun t ht =>
    (tsum_nonneg fun m => mul_nonneg (by have := kSq_nonneg m; positivity) (sq_nonneg _)).trans
      (hBW t ht).2
  -- `|E'| ≤ A + 3c E`
  set A := c * (√Bd + BΨ / 2) with hA
  have hDle : ∀ M ≥ 0, ∀ t ∈ Icc 0 T,
      |rgD Vee K M (W t) (Ψ t)| ≤ A + 3 * c * rgEM Vee K M (Ψ t) := by
    intro M hM t ht
    have h := hDb M (W t) (Ψ t) fermionic hM (hWr t ht) (hBW t ht).1 (hH2 t ht) (hsym t ht)
      (hBd t ht).1
    have hE := hEb M hM t ht
    have hE0 := rg_rgEbar_nonneg M (Ψ t)
    have hn0 := ne_normHsSqN_nonneg 2 (Ψ t)
    have s1 : √(normHsSq 2 (W t)) ≤ √BW := Real.sqrt_le_sqrt (hBW t ht).2
    have s2 : √(normHsSq 2 (divCurrent (Ψ t))) ≤ √Bd := Real.sqrt_le_sqrt (hBd t ht).2
    have s3 : √(normHsSqN 2 (Ψ t)) * √(rgEbar M (Ψ t)) ≤ BΨ / 2 + rgEbar M (Ψ t) / 2 := by
      have := hBΨ t ht
      rw [← Real.sqrt_mul hn0, show BΨ / 2 + rgEbar M (Ψ t) / 2
        = √((BΨ / 2 + rgEbar M (Ψ t) / 2) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (BΨ - rgEbar M (Ψ t))])
    have hX : 0 ≤ √(normHsSq 2 (divCurrent (Ψ t))) + √(normHsSqN 2 (Ψ t)) * √(rgEbar M (Ψ t))
        + rgEbar M (Ψ t) := by positivity
    calc _ ≤ CD * √(normHsSq 2 (W t)) * (√(normHsSq 2 (divCurrent (Ψ t)))
          + √(normHsSqN 2 (Ψ t)) * √(rgEbar M (Ψ t)) + rgEbar M (Ψ t)) := h
      _ ≤ CD * √BW * (√Bd + (BΨ / 2 + rgEbar M (Ψ t) / 2) + rgEbar M (Ψ t)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left s1 hCD) (by linarith) hX (by positivity)
      _ ≤ _ := by
          rw [hA, hc]
          have : 0 ≤ CD * √BW := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hE this]
  -- Grönwall for `E + 1`
  set C' := A + 3 * c with hC'
  have hc0 : 0 ≤ c := mul_nonneg hCD (Real.sqrt_nonneg _)
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hA0 : 0 ≤ A := mul_nonneg hc0 (by
    have := (ne_normHsSqN_nonneg 2 (Ψ 0)).trans (hBΨ 0 hT0)
    positivity)
  have hΨ0 : Ψ 0 = Ψ₀ := hsol.2.1
  set E0 := (2 + K + K) * normH12Sq Ψ₀ with hE0def
  have hE0le : ∀ M ≥ 0, rgEM Vee K M (Ψ 0) ≤ E0 := by
    intro M hM
    have h2 := hH2 0 hT0
    have h1 := (ne_memHsN_one h2).1
    have q1 := (hQ K le_rfl (Ψ 0) h1).2
    have q2 := (hQ K le_rfl _ (ne_memHsN_one (rg_memHsN_rgMul_b 2 M h2)).1).2
    have h1' : MemHsN 1 Ψ₀ := hΨ0 ▸ h1
    have hE : rgEbar M (Ψ 0) ≤ normH12Sq Ψ₀ := by rw [hΨ0]; exact rg_rgEbar_le_H12 M h1' hΨ₀
    rw [rg_EM_eq hVee K M h2]
    have hk : (0 : ℝ) ≤ 2 + K + K := by linarith
    calc _ ≤ (2 + K + K) * normHsSqN 1 (Ψ 0)
          + (2 + K + K) * normHsSqN 1 (rgMul (rgB M) (Ψ 0)) := add_le_add q1 q2
      _ = (2 + K + K) * rgEbar M (Ψ 0) := by rw [rgEbar]; ring
      _ ≤ E0 := mul_le_mul_of_nonneg_left hE hk
  set BE := (E0 + 1) * Real.exp (C' * T) with hBE
  have hgron : ∀ M ≥ 0, ∀ t ∈ Icc 0 T, rgEM Vee K M (Ψ t) ≤ BE := by
    intro M hM
    obtain ⟨hcont, hder⟩ := rg_EM_deriv hVee hD K M hsol (fun t ht => (hBW t ht).1)
    have hEnn : ∀ t ∈ Icc 0 T, 0 ≤ rgEM Vee K M (Ψ t) := fun t ht =>
      le_trans (by have := rg_rgEbar_nonneg M (Ψ t); linarith) (hEb M hM t ht)
    have hg := le_gronwallBound_of_liminf_deriv_right_le (f := fun t => rgEM Vee K M (Ψ t) + 1)
      (f' := fun t => rgD Vee K M (W t) (Ψ t)) (δ := E0 + 1) (K := C') (ε := 0) (a := 0) (b := T)
      (hcont.add continuousOn_const)
      (fun x hx r hr => by
        have hsub : Icc 0 T ∈ 𝓝[≥] x :=
          mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc hx.1 le_rfl)
        exact (((hder x ⟨hx.1, hx.2.le⟩).add_const 1).mono_of_mem_nhdsWithin hsub
          ).liminf_right_slope_le hr)
      (by show rgEM Vee K M (Ψ 0) + 1 ≤ E0 + 1; linarith [hE0le M hM])
      (fun x hx => by
        have hx' : x ∈ Icc 0 T := ⟨hx.1, hx.2.le⟩
        have h1 := (le_abs_self _).trans (hDle M hM x hx')
        have h2 := hEnn x hx'
        simp only [add_zero, hC']
        nlinarith)
    intro t ht
    have := hg t ht
    rw [gronwallBound_ε0, sub_zero] at this
    have hexp : Real.exp (C' * t) ≤ Real.exp (C' * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    have hE01 : 0 ≤ E0 + 1 := by
      have := hEnn 0 hT0
      linarith [hE0le M hM]
    have := this.trans (mul_le_mul_of_nonneg_left hexp hE01)
    linarith
  refine ⟨K, hK, 2 * BE, A + 3 * c * BE, fun t ht => ?_, fun M hM s hs t ht => ?_⟩
  · refine rg_H12_of_rgEbar (ne_memHsN_one (hH2 t ht)).1 fun M hM => ?_
    have := hEb M hM t ht
    have := hgron M hM t ht
    linarith
  · obtain ⟨-, hder⟩ := rg_EM_deriv hVee hD K M hsol (fun t ht => (hBW t ht).1)
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := A + 3 * c * BE) hder
      (fun x hx => by
      rw [Real.norm_eq_abs]
      refine (hDle M hM x hx).trans ?_
      have := hgron M hM x hx
      have h3 : 0 ≤ 3 * c := by positivity
      nlinarith) (convex_Icc 0 T) hs ht
    simpa [Real.norm_eq_abs] using this

end NeZero

end DFT.Continuum.Torus.TimeDependent.Density
