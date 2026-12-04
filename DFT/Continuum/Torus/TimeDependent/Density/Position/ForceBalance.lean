/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Literal.Section3
import DFT.Continuum.Torus.TimeDependent.Density.Position.Force

/-!
# Force balance on every smooth periodic test

For the physical time-dependent marginal, differentiate the scalar test
integral twice. The first spatial distribution is minus the current
divergence. The acceleration has Fourier coefficients −Δ²ρ − 2Kρ W + Q.
Absolute convergence on a fixed smooth test follows from its twice
differentiated Fourier series and uniform bounds for the wavefunction and
its strong velocity. Endpoint derivatives are taken within the interval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter Topology MeasureTheory ForMathlib UnitAddTorus Complex

variable {N D : ℕ} [NeZero N]

private theorem tested_series_deriv {ι : Type*} {a : ι → ℝ → ℂ} {b : ι → ℝ → ℂ}
    {T : ℝ} (hd : ∀ i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (a i) (b i t) (Icc 0 T) t)
    (ha : ∀ t ∈ Icc 0 T, Summable (fun i => a i t)) {M : ι → ℝ} (hM : Summable M)
    (hb : ∀ i, ∀ t ∈ Icc 0 T, ‖b i t‖ ≤ M i) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => ∑' i, a i u) (∑' i, b i t) (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hf : ∀ᶠ s in 𝓝[Icc 0 T \ {t}] t, s ∈ Icc 0 T \ {t} := self_mem_nhdsWithin
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[Icc 0 T \ {t}] t)
    (f := fun s i => slope (a i) t s) (g := fun i => b i t) hM
    (fun i => hasDerivWithinAt_iff_tendsto_slope.mp (hd i t ht)) (hf.mono fun s hs i => by
      have hz : s-t ≠ 0 := sub_ne_zero.mpr hs.2
      have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (hd i) (hb i) (convex_Icc 0 T) ht hs.1
      rw [slope_def_module,norm_smul,norm_inv]
      exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hz)).2 (by simpa [mul_comm] using H))
  apply h.congr'
  filter_upwards [hf] with s hs
  simp only [slope_def_module]
  rw [← (ha s hs.1).tsum_sub (ha t ht)]
  exact (((ha s hs.1).sub (ha t ht)).hasSum.const_smul (s-t)⁻¹).tsum_eq

private theorem smooth_weight (φ : (Fin D → ℝ) → ℂ) (hφ : IsTorusTest φ) :
    Summable fun m : Mom D => ‖boxCoeff φ (-m)‖ * (1+kSq m) := by
  have d (a : Fin D) : Summable fun n : Mom D => kPow (Pi.single a 1) n * ‖boxCoeff φ n‖ := by
    exact (summable_norm_boxCoeff (hφ.pderivList (List.replicate (2*1) a))).congr
      (norm_boxCoeff_pderivList_replicate hφ a 1)
  have k : Summable fun m : Mom D => (1+kSq m) * ‖boxCoeff φ m‖ := by
    apply ((summable_norm_boxCoeff hφ).add (summable_sum (fun a (_ : a ∈ Finset.univ) => d a))).congr
    intro m
    simp only [kPow_single,pow_one,add_mul,one_mul,kSq_eq_sum,Finset.sum_mul]
  exact (k.comp_injective neg_injective).congr fun m => by simp [kSq_neg,mul_comm]

/-- The scalar pairing with the true N-scaled position density; the physical
formula applies on the full L² state domain. -/
noncomputable def marginalTest (φ : (Fin D → ℝ) → ℂ) (a : Wf N D) : ℂ := by
  classical
  exact if h : MemL2N a then ∫ z in torusBox (Fin D),
    (densityFn (wfToL2 a h) (torusProj z) : ℂ) * φ z else 0

private theorem density_test_sum {a : Wf N D} (ha : MemL2N a) {φ : (Fin D → ℝ) → ℂ}
    (hφ : IsTorusTest φ) : HasSum (fun m => boxCoeff φ (-m)*density a m) (marginalTest φ a) := by
  let F (z : UnitAddTorus (Fin D)) := (densityFn (wfToL2 a ha) z : ℂ)
  have hF : Integrable F (torusMeasure _) := (integrable_densityFn (wfToL2 a ha)).ofReal
  rw [marginalTest,dite_eq_left ha,integral_box_mul_eq_tsum_of_integrable hF hφ.1.continuous (summable_norm_boxCoeff hφ)]
  dsimp only [F]
  simp_rw [mFourierCoeff_densityFn]
  apply Summable.hasSum
  refine Summable.of_norm_bounded (((summable_norm_boxCoeff hφ).comp_injective neg_injective).mul_right
    (∫ z, ‖F z‖ ∂torusMeasure _)) (fun m => ?_)
  rw [norm_mul,← mFourierCoeff_densityFn a ha m]
  exact mul_le_mul_of_nonneg_left (norm_mFourierCoeff_le F m) (norm_nonneg _)

/-- The tested continuity and force equations: the integral of the physical
density, its first derivative, and its second derivative at each interval time.
The coefficient action is bilinear (the test coefficient is taken at −m). -/
def TestedForceBalance (v : Fn D) (W : ℝ → Fn D) (Ψ : ℝ → Wf N D) (T : ℝ) : Prop :=
  ∀ φ : (Fin D → ℝ) → ℂ, IsTorusTest φ →
    let J := fun t m => boxCoeff φ (-m) * (-divCurrent (Ψ t) m)
    let A := fun t m => boxCoeff φ (-m) * (-bilap (density (Ψ t)) m -
      2*kAct (density (Ψ t)) (W t) m + qPsi v (Ψ t) m)
    ∀ t ∈ Icc 0 T, Summable (J t) ∧ Summable (A t) ∧
      HasDerivWithinAt (fun u => marginalTest φ (Ψ u)) (∑' m, J t m) (Icc 0 T) t ∧
      HasDerivWithinAt (fun u => ∑' m, J u m) (∑' m, A t m) (Icc 0 T) t

private theorem force_mode_bound {v : Fn D} {W : ℝ → Fn D} {Ψ₀ : Wf N D}
    {Ψ : ℝ → Wf N D} {T : ℝ} (hT : 0 < T) (hsol : IsSolution v W Ψ₀ T Ψ)
    (hd : ∀ m, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun u => -divCurrent (Ψ u) m)
      (-bilap (density (Ψ t)) m - 2*kAct (density (Ψ t)) (W t) m + qPsi v (Ψ t) m)
      (Icc 0 T) t) :
    ∃ C : ℝ, ∀ m, ∀ t ∈ Icc 0 T, ‖-divCurrent (Ψ t) m‖ ≤ (1+kSq m)*C ∧
      ‖-bilap (density (Ψ t)) m - 2*kAct (density (Ψ t)) (W t) m + qPsi v (Ψ t) m‖ ≤
        (1+kSq m)*C := by
  obtain ⟨hΨ, -, velocity, hder, hc, -⟩ := hsol
  obtain ⟨B, hB⟩ := rg_contHsN_bdd hΨ
  obtain ⟨E, hE⟩ := bdd_of_tendsto_weighted (w := fun _ : (Fin N → Mom D) => 1)
    (f := velocity) (fun _ => zero_le_one)
    (fun t ht => by simpa only [one_mul, MemL2N] using hc.1 t ht)
    (fun t ht => by simpa only [one_mul, normL2SqN] using hc.2 t ht)
  let R := max (Real.sqrt B) (Real.sqrt E)
  have hr : 0 ≤ R := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  refine ⟨(N : ℝ)*10*R^2, fun m t ht => ?_⟩
  have hk := kSq_nonneg m
  have hf : 0 ≤ fbConst m := by unfold fbConst; positivity
  have hs : √(fbConst m) ≤ 5*(1+kSq m) := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by unfold fbConst; nlinarith [sq_nonneg (kSq m)]⟩
  have h2 := hΨ.1 t ht
  have hx : √(normHsSqN 2 (Ψ t)) ≤ R := (Real.sqrt_le_sqrt (hB t ht)).trans (le_max_left _ _)
  have hl := (Real.sqrt_le_sqrt (ne_normL2SqN_le_H2 h2)).trans hx
  have he : √(normL2SqN (velocity t)) ≤ R := (Real.sqrt_le_sqrt (by
    simpa only [one_mul, normL2SqN] using hE t ht)).trans (le_max_right _ _)
  have hw : √(fbConst m * normHsSqN 2 (Ψ t)) ≤ 5*(1+kSq m)*R := by
    rw [Real.sqrt_mul hf]
    gcongr
  have hR : 0 ≤ 5*(1+kSq m)*R := by positivity
  have hcur := (norm_pairG_le_left m h2.memL2N h2).trans (mul_le_mul hl hw (Real.sqrt_nonneg _) hr)
  have hlv := (norm_pairG_le_left m (hder.1 t ht) h2).trans (mul_le_mul he hw (Real.sqrt_nonneg _) hr)
  have hrv := (norm_pairG_le_right m h2 (hder.1 t ht)).trans (mul_le_mul hw he (Real.sqrt_nonneg _) hR)
  have hp := (hasDerivWithinAt_pairG m hΨ.1 ht (hder.1 t ht) (hΨ.2 t ht) (hder.2 t ht)).const_mul (I*N)
  have hcur' := hp.congr (fun s hs => neg_divCurrent_eq_pairG m (hΨ.1 s hs))
    (neg_divCurrent_eq_pairG m h2)
  have hforce := ((uniqueDiffOn_Icc hT) t ht).eq_deriv _ (hd m t ht) hcur'
  constructor
  · rw [neg_divCurrent_eq_pairG m h2, norm_mul]
    simp only [norm_mul, Complex.norm_I, Complex.norm_natCast, one_mul]
    calc
      _ ≤ (N:ℝ) * (R * (5 * (1+kSq m) * R)) := mul_le_mul_of_nonneg_left hcur (Nat.cast_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (by linarith : 0 ≤ 1+kSq m)) (sq_nonneg R)]
  · rw [hforce, norm_mul]
    simp only [norm_mul, Complex.norm_I, Complex.norm_natCast, one_mul]
    calc
      _ ≤ (N:ℝ) * (R * (5*(1+kSq m)*R) + 5*(1+kSq m)*R*R) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hlv hrv)) (Nat.cast_nonneg _)
      _ = _ := by ring

/-- Force balance at every smooth periodic spatial test of the physical marginal, including
one-sided time derivatives at the two endpoints. -/
theorem force_balance_distribution (hD : D ≤ 3) {v : Fn D} (hv : VeeAssumption v)
    {W : ℝ → Fn D} {Ψ₀ : Wf N D} {Ψ : ℝ → Wf N D} {T : ℝ} (hT : 0 < T)
    {fermionic : Bool} (h0 : IsSymm fermionic Ψ₀)
    (hW : ∀ t ∈ Icc 0 T, IsReal (W t) ∧ MemHs 0 (W t))
    (hsol : IsSolution v W Ψ₀ T Ψ) : TestedForceBalance v W Ψ T := by
  have hd := force_balance_eq hD hv h0 hW hsol
  have hc := continuity_equation hD hv hW hsol
  obtain ⟨C, hC⟩ := force_mode_bound hT hsol hd
  intro φ hφ J A t ht
  let M := fun m => ‖boxCoeff φ (-m)‖ * (1+kSq m) * C
  have hM : Summable M := (smooth_weight φ hφ).mul_right C
  have hJ (m) (s) (hs : s ∈ Icc 0 T) : ‖J s m‖ ≤ M m := by
    dsimp only [J, M]
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC m s hs).1 (norm_nonneg _)
  have hA (m) (s) (hs : s ∈ Icc 0 T) : ‖A s m‖ ≤ M m := by
    dsimp only [A, M]
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC m s hs).2 (norm_nonneg _)
  have sj (s) (hs : s ∈ Icc 0 T) : Summable (J s) := Summable.of_norm_bounded hM (fun m => hJ m s hs)
  have hr (s) (hs : s ∈ Icc 0 T) := density_test_sum (hsol.1.1 s hs).memL2N hφ
  refine ⟨sj t ht, Summable.of_norm_bounded hM (fun m => hA m t ht), ?_, ?_⟩
  · have h := tested_series_deriv (fun m s hs => (hc m s hs).const_mul (boxCoeff φ (-m)))
      (fun s hs => (hr s hs).summable) hM hJ ht
    exact h.congr (fun s hs => (hr s hs).tsum_eq.symm) (hr t ht).tsum_eq.symm
  · exact tested_series_deriv (fun m s hs => (hd m s hs).const_mul (boxCoeff φ (-m))) sj hM hA ht

/-- The distribution identity used in Lemma 3.10, with its actual nonlinear field and
the hypotheses preceding the proof of density reproduction. -/
theorem paper_force_balance_distribution (hD : D ≤ 3) {v : Fn D} (hv : VeeAssumption v)
    {fermionic : Bool} {Ψ₀ : Wf N D} {ρ ρ' ρ'' : ℝ → Fn D} {T c τ : ℝ}
    (data : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) (hτ : τ ∈ Ioc 0 T)
    {Ψ : ℝ → Wf N D} {V : ℝ → Fn D} (hΨ : InClass Ψ τ)
    (hV : ∀ t ∈ Icc 0 τ, IsVPsi v ρ ρ'' t (Ψ t) (V t))
    (hsol : IsSolution v (nlsPot V ρ' Ψ) Ψ₀ τ Ψ) : TestedForceBalance v (nlsPot V ρ' Ψ) Ψ τ :=
  force_balance_distribution hD hv hτ.1 data.symm
    (nlsPot_real_memHs hD data hτ (paper_aux_isNLS hD hv data hτ hΨ hV hsol)) hsol

end DFT.Continuum.Torus.TimeDependent.Density
