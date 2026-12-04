/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Literal.Section3

/-!
# Essentially bounded potentials in Lemma 3.12

## Main results

* `exists_bounded_potential_representative` uses spatial Rellich compactness to
  extend the Schrödinger equation to every time by modifying the potential on
  an exceptional set.
* `paper_lemma_3_12_ae` proves the printed regularity conclusion for the given state.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open MeasureTheory Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

private theorem good_sequence {T : ℝ} (hT : 0 < T) {p : ℝ → Prop}
    (hp : ∀ᵐ t ∂volume.restrict (Icc 0 T), p t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ Icc 0 T ∧ p (u n)) ∧ Tendsto u atTop (𝓝[Icc 0 T] t) := by
  let S := {r | r ∈ Icc 0 T ∧ p r}
  have : NeZero (volume.restrict (Icc 0 T)) := ⟨by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hT).ne'⟩
  have hm : ∀ᵐ r ∂volume.restrict (Icc 0 T), r ∈ S :=
    (ae_restrict_mem measurableSet_Icc).and hp
  have h0 : (fun r => Metric.infDist r S) =ᵐ[volume.restrict (Icc 0 T)] fun _ => 0 :=
    hm.mono fun _ hr => Metric.infDist_zero_of_mem hr
  have hc := Measure.eqOn_Icc_of_ae_eq volume hT.ne h0
    (Metric.continuous_infDist_pt S).continuousOn continuousOn_const ht
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.mp
    ((Metric.mem_closure_iff_infDist_zero hm.exists).mpr hc)
  exact ⟨u, hu, tendsto_nhdsWithin_iff.mpr ⟨hut, Eventually.of_forall fun n => (hu n).1⟩⟩

private theorem coeff_of_l2_limit {ι : Type*} {x : ℕ → ι → ℂ} {y : ι → ℂ}
    (hs : ∀ n, Summable fun p => ‖x n p - y p‖ ^ 2)
    (h : Tendsto (fun n => √(∑' p, ‖x n p - y p‖ ^ 2)) atTop (𝓝 0)) (p : ι) :
    Tendsto (fun n => x n p) atTop (𝓝 (y p)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (fun n =>
    Real.le_sqrt_of_sq_le ((hs n).le_tsum p fun _ _ => sq_nonneg _)) h

/-- The a.e. strong equation with a C¹L² state admits an everywhere-bounded
real H² potential representative satisfying the equation on the closed interval. -/
theorem exists_bounded_potential_representative {Vee : Fn D} (hVee : VeeAssumption Vee)
    {T B : ℝ} (hT : 0 < T) {V : ℝ → Fn D} {Ψ Ψ' : ℝ → Wf N D} {Ψ₀ : Wf N D}
    (hΨ : ContHsN 2 Ψ T) (hinit : Ψ 0 = Ψ₀) (hd : HasDerivL2N Ψ Ψ' T) (hc : ContL2N Ψ' T)
    (hgood : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      MemHs 2 (V t) ∧ normHsSq 2 (V t) ≤ B ∧ IsReal (V t) ∧
        Complex.I • Ψ' t = hamAct Vee (V t) (Ψ t)) :
    ∃ W : ℝ → Fn D, W =ᵐ[volume.restrict (Icc 0 T)] V ∧
      (∀ t ∈ Icc 0 T, MemHs 2 (W t) ∧ normHsSq 2 (W t) ≤ B ∧ IsReal (W t)) ∧
      IsSolution Vee W Ψ₀ T Ψ
  := by
  classical
  let good (t : ℝ) (w : Fn D) := MemHs 2 w ∧ normHsSq 2 w ≤ B ∧ IsReal w ∧
    Complex.I • Ψ' t = hamAct Vee w (Ψ t)
  obtain ⟨A, hA⟩ := rg_contHsN_bdd hΨ
  have ext (t : ℝ) (ht : t ∈ Icc 0 T) : ∃ w : Fn D, good t w := by
    obtain ⟨u, hu, hut⟩ := good_sequence hT hgood ht
    obtain ⟨φ, w, hφ, hw, hwb, hconv⟩ := rellich_Hs (s := 0) (s' := 2) (by decide)
      (fun n => And.intro (hu n).2.1 (hu n).2.2.1)
    let r (n : ℕ) := u (φ n)
    have hr n := (hu (φ n)).1
    have hG n := (hu (φ n)).2
    have hrt : Tendsto r atTop (𝓝[Icc 0 T] t) := hut.comp hφ.tendsto_atTop
    have hVd : Tendsto (fun n => √(normL2Sq (V (r n) - w))) atTop (𝓝 0) := by
      have hs : Tendsto (fun n => normL2Sq (V (r n) - w)) atTop (𝓝 0) := by
        apply squeeze_zero (fun _ => tsum_nonneg fun _ => sq_nonneg _) _ hconv
        intro n
        rw [vc_normHsSq_zero]
        change normL2Sq (V (r n) - w) ≤ 2 * normL2Sq (V (r n) - w)
        linarith [show 0 ≤ normL2Sq (V (r n) - w) from tsum_nonneg fun _ => sq_nonneg _]
      simpa using hs.sqrt
    have hVr q : Tendsto (fun n => V (r n) q) atTop (𝓝 (w q)) := coeff_of_l2_limit
      (fun n => qb_memL2_sub (hG n).1.memL2 hw.memL2) hVd q
    have hreal : IsReal w := fun q => tendsto_nhds_unique (hVr (-q))
      ((Complex.continuous_conj.continuousAt.tendsto.comp (hVr q)).congr
        fun n => ((hG n).2.2.1 q).symm)
    have hΔ : Tendsto (fun n => √(normL2SqN (Ψ (r n) - Ψ t))) atTop (𝓝 0) := by
      have h := (hΨ.2 t ht).comp hrt
      have h₀ : Tendsto (fun n => normL2SqN (Ψ (r n) - Ψ t)) atTop (𝓝 0) :=
        squeeze_zero (fun _ => ne_normL2SqN_nonneg _)
          (fun n => ne_normL2SqN_le_H2 (ne_memHsN_sub (hΨ.1 _ (hr n)) (hΨ.1 _ ht))) h
      simpa using h₀.sqrt
    have hΔ' : Tendsto (fun n => √(normL2SqN (Ψ' (r n) - Ψ' t))) atTop (𝓝 0) := by
      simpa using ((hc.2 t ht).comp hrt).sqrt
    refine ⟨w, hw, hwb, hreal, funext fun p => ?_⟩
    have hd' := coeff_of_l2_limit
      (fun n => MemL2N.sub (hc.1 _ (hr n)) (hc.1 _ ht)) hΔ' p
    have hlim : Tendsto (fun n => hamAct Vee (V (r n)) (Ψ (r n)) p) atTop
        (𝓝 (hamAct Vee w (Ψ t) p)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      let c := (N : ℝ) * N * √(∑' q, ‖Vee q‖ ^ 2)
      have bound n : normL2SqN (Ψ (r n)) ≤ A :=
        (ne_normL2SqN_le_H2 (hΨ.1 _ (hr n))).trans (hA _ (hr n))
      have hdom n := nx_coeff_ham_le hVee (hG n).1.memL2 hw.memL2
        (memL2N_of_memHsN (hΨ.1 _ (hr n))) (memL2N_of_memHsN (hΨ.1 _ ht)) p
      have htop := (((hΔ.const_mul (kSqN p)).add ((hVd.mul_const (√A)).const_mul (N : ℝ))).add
        ((hΔ.const_mul (√(normL2Sq w))).const_mul (N : ℝ))).add (hΔ.const_mul c)
      apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa using htop)
      intro n
      apply (hdom n).trans
      dsimp only [c, r]
      simp only [mul_assoc]
      gcongr
      exact bound n
    exact tendsto_nhds_unique (hd'.const_mul Complex.I)
      (hlim.congr fun n => (congrFun (hG n).2.2.2 p).symm)
  let W (t : ℝ) := if h : good t (V t) then V t else
    if ht : t ∈ Icc 0 T then (ext t ht).choose else V t
  have hw t (ht : t ∈ Icc 0 T) : good t (W t) := by
    by_cases h : good t (V t)
    · simp only [W, dite_eq_left h]; exact h
    · simp only [W, dite_eq_right h, dite_eq_left ht]; exact (ext t ht).choose_spec
  exact ⟨W, hgood.mono (fun t h => by simp [W, show good t (V t) from h]),
    fun t ht => ⟨(hw t ht).1, (hw t ht).2.1, (hw t ht).2.2.1⟩,
    hΨ, hinit, Ψ', hd, hc, fun t ht => (hw t ht).2.2.2⟩

variable [NeZero N] {Vee : Fn D} {fermionic : Bool} {Ψ₀ : Wf N D}
  {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

/-- Lemma 3.12 with the strong equation and the essential H² bound imposed
only almost everywhere in time. The state is the given C⁰H² ∩ C¹L² representative. -/
theorem paper_lemma_3_12_ae (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {τ B : ℝ} (hτ : τ ∈ Ioc 0 T)
    {V : ℝ → Fn D} {Ψ Ψ' : ℝ → Wf N D}
    (hΨ : ContHsN 2 Ψ τ) (hinit : Ψ 0 = Ψ₀) (hd : HasDerivL2N Ψ Ψ' τ) (hc : ContL2N Ψ' τ)
    (hgood : ∀ᵐ t ∂volume.restrict (Icc 0 τ),
      MemHs 2 (V t) ∧ normHsSq 2 (V t) ≤ B ∧ IsReal (V t) ∧
        Complex.I • Ψ' t = hamAct Vee (V t) (Ψ t))
    (hdens : ∀ t ∈ Icc 0 τ, density (Ψ t) = ρ t) : ContH12 Ψ τ
  := by
  obtain ⟨W, _, hW, hsol⟩ := exists_bounded_potential_representative hVee hτ.1
    hΨ hinit hd hc hgood
  exact paper_lemma_3_12 hD hVee hdata hτ ⟨B, fun t ht => ⟨(hW t ht).1, (hW t ht).2.1⟩⟩
    (fun t ht => (hW t ht).2.2) hsol hdens

end DFT.Continuum.Torus.TimeDependent.Density
