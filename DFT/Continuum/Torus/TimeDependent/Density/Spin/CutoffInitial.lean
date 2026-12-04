/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spin.GalerkinField
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.Uniform

/-!
# Normalized finite-spin initial data on the exhaustive plane-wave cutoffs

Truncation commutes with simultaneous exchange. The common Hilbert norm tends
to one and division by it converges in both Sobolev spaces of the initial datum.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Filter Topology
variable {N D : ℕ} {σ : Type*} [Fintype σ]

/-- The spatial Fourier restriction in all spin configurations. -/
noncomputable def spinCutoffRes (n : ℕ) (f : (Fin N → σ) → Wf N D) :
    SpinCutoffSpace (Fin N → σ) (nxS (N := N) (D := D) n) := WithLp.toLp 2 fun i => nxRes (nxS n) (f i)

/-- One normalization by the total norm of the spinor. -/
noncomputable def spinCutoffInitial (n : ℕ) (f : (Fin N → σ) → Wf N D) :
    SpinCutoffSpace (Fin N → σ) (nxS (N := N) (D := D) n) :=
  ((‖spinCutoffRes n f‖⁻¹ : ℝ) : ℂ) • spinCutoffRes n f

private theorem eventually_in (p : Fin N → Mom D) : ∀ᶠ n : ℕ in atTop, p ∈ nxS n := by
  obtain ⟨m,hm⟩ := exists_nat_ge (kSqN p)
  exact (eventually_ge_atTop m).mono fun n hn => nx_mem_nxS.mpr (hm.trans (by exact_mod_cast hn))

private theorem norm_res_limit {f : (Fin N → σ) → Wf N D} (hf : ∀ i, MemL2N (f i))
    (h1 : ∑ i, normL2SqN (f i) = 1) : Tendsto (fun n => ‖spinCutoffRes n f‖) atTop (𝓝 1) := by
  have h i : Tendsto (fun n => ‖nxRes (nxS n) (f i)‖^2) atTop (𝓝 (normL2SqN (f i))) := by
    simp_rw [nx_norm_sq_res]
    apply tendsto_tsum_of_dominated_convergence (bound := fun p => ‖f i p‖^2) (hf i)
    · intro p
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [eventually_in p] with n hn
      simp [nxProj,hn]
    · apply Eventually.of_forall
      intro n p
      by_cases hp : p ∈ nxS n <;> simp [nxProj,hp]
  have H := (tendsto_finsetSum Finset.univ (fun i _ => h i)).sqrt
  simp only [h1,Real.sqrt_one] at H
  convert H using 1
  funext n
  rw [← Real.sqrt_sq (norm_nonneg (spinCutoffRes n f)),PiLp.norm_sq_eq_of_L2]
  rfl

private theorem coeff_formula (n : ℕ) (f : (Fin N → σ) → Wf N D) (i : Fin N → σ) (p : Fin N → Mom D) :
    spinCutoffExt (nxS n) (spinCutoffInitial n f) i p =
      (‖spinCutoffRes n f‖⁻¹ : ℝ) * nxProj (nxS n) (f i) p := by
  change nxExt (nxS n) (((‖spinCutoffRes n f‖⁻¹ : ℝ) : ℂ) • nxRes (nxS n) (f i)) p = _
  rw [nxExt_smul,nxExt_res]
  rfl

private theorem initial_coeff_bound {n : ℕ} (f : (Fin N → σ) → Wf N D)
    (h : 1/2 ≤ ‖spinCutoffRes n f‖) (i : Fin N → σ) (p : Fin N → Mom D) :
    ‖spinCutoffExt (nxS n) (spinCutoffInitial n f) i p‖ ≤ 2 * ‖f i p‖ := by
  rw [coeff_formula,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have ha : ‖spinCutoffRes n f‖⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) (by norm_num)).2 (by linarith)
  have hp : ‖nxProj (nxS n) (f i) p‖ ≤ ‖f i p‖ := by by_cases hp : p ∈ nxS n <;> simp [nxProj,hp]
  exact mul_le_mul ha hp (norm_nonneg _) (by norm_num)

private theorem mixedBound {w : (Fin N → Mom D) → ℝ} (hw : ∀ p, 0 ≤ w p)
    {f : (Fin N → σ) → Wf N D} {i : Fin N → σ} (hf : Summable fun p => w p * ‖f i p‖ ^ 2)
    {n : ℕ} (hn : 1/2 ≤ ‖spinCutoffRes n f‖) :
    (∑' p, w p * ‖spinCutoffExt (nxS n) (spinCutoffInitial n f) i p‖ ^ 2) ≤ 4 * ∑' p, w p * ‖f i p‖ ^ 2 := by
  rw [← tsum_mul_left]
  apply Summable.tsum_le_tsum _ ((nx_supp_ext _).summable w) (hf.mul_left 4)
  intro p
  have hp := sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr (initial_coeff_bound f hn i p)
  exact (mul_le_mul_of_nonneg_left hp (hw p)).trans_eq (by ring)

private theorem initial_modes {f : (Fin N → σ) → Wf N D} (hn : Tendsto (fun n => ‖spinCutoffRes n f‖) atTop (𝓝 1))
    (i : Fin N → σ) (p : Fin N → Mom D) :
    Tendsto (fun n => spinCutoffExt (nxS n) (spinCutoffInitial n f) i p) atTop (𝓝 (f i p)) := by
  have h : Tendsto (fun n => ((‖spinCutoffRes n f‖⁻¹ : ℝ) : ℂ) * f i p) atTop (𝓝 (1 * f i p)) := by
    apply Tendsto.mul _ tendsto_const_nhds
    simpa only [Function.comp_def,inv_one,Complex.ofReal_one] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (hn.inv₀ one_ne_zero))
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_in p] with n hp
  simp [coeff_formula,nxProj,hp]

private theorem weighted_limit {w : (Fin N → Mom D) → ℝ} (hw : ∀ p, 0 ≤ w p)
    {f : (Fin N → σ) → Wf N D} {i : Fin N → σ} (hf : Summable fun p => w p * ‖f i p‖ ^ 2)
    (hn : Tendsto (fun n => ‖spinCutoffRes n f‖) atTop (𝓝 1)) :
    Tendsto (fun n => ∑' p, w p * ‖spinCutoffExt (nxS n) (spinCutoffInitial n f) i p - f i p‖ ^ 2)
      atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (g := fun _ => (0 : ℝ))
    (f := fun n p => w p * ‖spinCutoffExt (nxS n) (spinCutoffInitial n f) i p - f i p‖^2)
    (bound := fun p => 9 * (w p * ‖f i p‖ ^ 2)) (hf.mul_left 9) (fun p => ?_) ?_
  · simpa using h
  · simpa using ((((initial_modes hn i p).sub_const (f i p)).norm.pow 2).const_mul (w p))
  · filter_upwards [hn.eventually_const_lt (show (1/2 : ℝ) < 1 by norm_num)] with n hhalf
    intro p
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hw p) (sq_nonneg _))]
    have h1 := (norm_sub_le _ _).trans (add_le_add_left (initial_coeff_bound f hhalf.le i p) (‖f i p‖))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [mul_le_mul_of_nonneg_left h2 (hw p)]

/-- On a cofinal tail, the denominator is at least one half. The normalized
extension has exactly unit spin norm, preserves joint exchange and satisfies
the uniform H² and H¹₂ bounds for every spin configuration. -/
theorem spinCutoffInitial_bounds {f : (Fin N → σ) → Wf N D} {fermi : Bool}
    (hs : SpinExchange fermi f) (h2 : ∀ i, MemHsN 2 (f i)) (hm : ∀ i, MemH12 (f i))
    (h1 : ∑ i, normL2SqN (f i) = 1) :
    ∀ᶠ n : ℕ in atTop, 1/2 ≤ ‖spinCutoffRes n f‖ ∧ ‖spinCutoffInitial n f‖ = 1 ∧
      SpinExchange fermi (spinCutoffExt (nxS n) (spinCutoffInitial n f)) ∧
      ∀ i, normHsSqN 2 (spinCutoffExt (nxS n) (spinCutoffInitial n f) i) ≤ 4 * normHsSqN 2 (f i) ∧
        normH12Sq (spinCutoffExt (nxS n) (spinCutoffInitial n f) i) ≤ 4 * normH12Sq (f i) := by
  have hh := (norm_res_limit (fun i => (h2 i).memL2N) h1).eventually_const_lt (show (1/2 : ℝ) < 1 by norm_num)
  filter_upwards [hh] with n hn
  refine ⟨hn.le, ?_, ?_, fun i => ⟨mixedBound (fun p => by positivity) (h2 i) hn.le, mixedBound
    (fun p => mul_nonneg (by positivity) (by linarith [kSqN_nonneg p])) (hm i) hn.le⟩⟩
  · simp [spinCutoffInitial,norm_smul,
      ne_of_gt (show 0 < ‖spinCutoffRes n f‖ by linarith)]
  · intro π ξ p
    rw [coeff_formula, coeff_formula]
    have he := nx_permInv_nxS (N := N) (D := D) n π p
    by_cases hp : p ∈ nxS n
    · simp only [nxProj, he.mp hp, hp, ite_true, hs π ξ p]
      ring
    · have hn : p ∘ π ∉ nxS n := fun h => hp (he.mpr h)
      simp [nxProj,hp,hn]

/-- The actual normalized cutoff data converge strongly in both H² and H¹₂, and
at every spin and Fourier index. The common normalization denominator tends to one. -/
theorem spinCutoffInitial_converges {f : (Fin N → σ) → Wf N D} (h2 : ∀ i, MemHsN 2 (f i))
    (hm : ∀ i, MemH12 (f i)) (h1 : ∑ i, normL2SqN (f i) = 1) :
    Tendsto (fun n => ‖spinCutoffRes n f‖) atTop (𝓝 1) ∧ ∀ i,
      Tendsto (fun n => normHsSqN 2 (spinCutoffExt (nxS n) (spinCutoffInitial n f) i - f i)) atTop (𝓝 0) ∧
      Tendsto (fun n => normH12Sq (spinCutoffExt (nxS n) (spinCutoffInitial n f) i - f i)) atTop (𝓝 0) ∧
      ∀ p, Tendsto (fun n => spinCutoffExt (nxS n) (spinCutoffInitial n f) i p) atTop (𝓝 (f i p)) := by
  have hn := norm_res_limit (fun i => (h2 i).memL2N) h1
  exact ⟨hn,fun i => ⟨weighted_limit (fun p => by positivity) (h2 i) hn,
    weighted_limit (fun p => mul_nonneg (by positivity) (by linarith [kSqN_nonneg p])) (hm i) hn,initial_modes hn i⟩⟩

end DFT.Continuum.Torus.TimeDependent.Density
