/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.EnsembleCompactness
import DFT.Continuum.Coulomb.CountableEnsemble
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Recovery of countable molecular ensembles

## Main results

A sequence of finite ensembles with converging L¹ densities and bounded mean
internal energies has a countable ensemble of the limit density with energy
at most the liminf. Bounded Fourier and Coulomb multipliers test the energy
of the limiting density operator.
-/

noncomputable section

open QuantumMechanics SpaceDHilbertSpace QM.Schrodinger QM.Schrodinger.Kato QM.Schrodinger.HVZ
open MeasureTheory Filter Topology PhyslibAlpha.ProbabilisticTheory QM.ManyBody

namespace DFT.Continuum.Coulomb

variable {N : ℕ}

private abbrev H (N : ℕ) := SpaceDHilbertSpace (N * 3)

private def shift := (2 * Real.pi) ^ 2 / 2

private lemma shift_pos : 0 < shift := by unfold shift; positivity

private lemma source_meas : Measurable (fun ξ : Space (N * 3) => (besselInv ξ)⁻¹) :=
  besselInv_temperate.1.continuous.measurable.inv

private def sourceCut (N n : ℕ) : H N →L[ℂ] H N :=
  cutoffMultiplier source_meas n ∘L
    (fourierUnitary (N * 3)).toContinuousLinearEquiv.toContinuousLinearMap

private def pairSymbol (x : Space (N * 3)) : ℂ := Real.sqrt (MolecularTrial.repulsion x)

private lemma pair_meas : Measurable (pairSymbol (N := N)) := by
  unfold pairSymbol MolecularTrial.repulsion
  apply Complex.continuous_ofReal.measurable.comp
  apply Real.continuous_sqrt.measurable.comp
  apply Finset.measurable_sum
  intro p _
  exact measurable_const.div (((contDiff_pos p.val.1).continuous.sub
    (contDiff_pos p.val.2).continuous).norm.measurable)

private def pairCut (N n : ℕ) : H N →L[ℂ] H N := cutoffMultiplier pair_meas n

private def energyTest (N n : ℕ) : TraceClass (H N) →L[ℝ] ℝ :=
  shift • squareExpectation (sourceCut N n) + squareExpectation (pairCut N n)

private lemma energyTest_vector (v : H N) (n : ℕ) :
    energyTest N n (vectorDensity v) = shift * ‖sourceCut N n v‖ ^ 2 + ‖pairCut N n v‖ ^ 2 := by
  simp [energyTest, squareExpectation_vectorDensity]

private lemma energyTest_nonneg (v : H N) (n : ℕ) : 0 ≤ energyTest N n (vectorDensity v) := by
  rw [energyTest_vector]; positivity [shift_pos]

private lemma trial_energyTest (u : MolecularFormTrial N) :
    (∀ n, energyTest N n (vectorDensity u.state.val) ≤ shift + u.internalEnergy) ∧
    Tendsto (fun n => energyTest N n (vectorDensity u.state.val)) atTop
      (𝓝 (shift + u.internalEnergy)) := by
  obtain ⟨hi, he⟩ := formSource_integral u.memH1
  obtain ⟨hS, hlimS⟩ := cutoffMultiplier_norm_sq source_meas (fourierUnitary _ u.state.val) hi
  let W x := MolecularTrial.repulsion x * ‖u.state.val x‖ ^ 2
  have hw : Integrable W := by
    simpa [W, molecule, molecularPotential, MolecularTrial.repulsion] using
      molecularPotential_integrable (K := 0) Fin.elim0 Fin.elim0 u.memH1
  have hp (x : Space (N * 3)) : ‖pairSymbol x * u.state.val x‖ ^ 2 = W x := by
    have h : 0 ≤ MolecularTrial.repulsion x := by unfold MolecularTrial.repulsion; positivity
    simp [pairSymbol, mul_pow, W, Real.sq_sqrt h]
  have hP := cutoffMultiplier_norm_sq pair_meas u.state.val (by simpa only [hp] using hw)
  simp only [hp] at hP
  rw [he, show ‖u.state.val‖ = 1 from u.normalized, one_pow] at hS hlimS
  have hval : shift * (1 + ((2 * Real.pi) ^ 2)⁻¹ * (2 * formKinetic u.memH1)) +
      (∫ x, W x) = shift + u.internalEnergy := by
    unfold shift MolecularFormTrial.internalEnergy
    dsimp only [W]
    field_simp [Real.pi_ne_zero]
    ring
  simp only [energyTest_vector, ← hval]
  exact ⟨fun n => add_le_add (mul_le_mul_of_nonneg_left (hS n) shift_pos.le) (hP.1 n),
    (hlimS.const_mul shift).add hP.2⟩

private def regionCount (N : ℕ) {B : Set R3} (hB : MeasurableSet B) : TraceClass (H N) →L[ℝ] ℝ :=
  ∑ i : Fin N, squareExpectation (regionCut (hB.preimage (contDiff_pos i).continuous.measurable))

private lemma regionCount_vector (u : MolecularFormTrial N) {B : Set R3} (hB : MeasurableSet B) :
    regionCount N hB (vectorDensity u.state.val) = ∫ r in B, u.density r := by
  simp only [regionCount, sum_apply, squareExpectation_vectorDensity,
    norm_regionCut_sq, MolecularFormTrial.density, marginal_mass B hB]

private lemma density_of_series {D : TraceClass (H N)} (u : ℕ → MolecularFormTrial N)
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : HasSum w 1)
    (hs : HasSum (fun i => w i • vectorDensity (u i).state.val) D)
    {ρ : R3 →₁[volume] ℝ} (hρ : ∀ B (hB : MeasurableSet B), regionCount N hB D = ∫ r in B, ρ r) :
    HasSum (fun i => w i • (u i).densityL1) ρ := by
  have h := (hasSum_norm_weighted_density u hw h1).summable.of_norm.hasSum
  convert h using 1
  apply Lp.ext
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (L1.integrable_coeFn _) (L1.integrable_coeFn _)
  intro B hB _
  have hD := (hs.mapL (regionCount N hB)).tendsto_sum_nat
  simp only [map_smul, regionCount_vector, smul_eq_mul, hρ] at hD
  apply tendsto_nhds_unique hD
  apply (((continuous_setIntegral B).tendsto _).comp h.tendsto_sum_nat).congr
  exact fun n => integral_mixture _ w u B

private def outsideSector (N : ℕ) : H N →L[ℂ] H N :=
  1 - (fermionicSector N).toSubmodule.starProjection

private lemma outsideSector_zero (v : H N) : outsideSector N v = 0 ↔ v ∈ fermionicSector N := by
  change v - _ = 0 ↔ _
  rw [sub_eq_zero, eq_comm]
  exact Submodule.starProjection_eq_self_iff

private lemma normalize_column (u₀ : MolecularFormTrial N) (v : H N)
    (hf : v ∈ fermionicSector N) (hs : v ∈ SobolevSubmodule (N * 3) 1) :
    ∃ u : MolecularFormTrial N, v = (‖v‖ : ℂ) • u.state.val := by
  by_cases hv : v = 0
  · exact ⟨u₀, by simp [hv]⟩
  let c := (‖v‖ : ℂ)⁻¹
  let t : MolecularFormTrial N :=
    ⟨⟨c • v, (fermionicSector N).smul_mem c hf⟩, (SobolevSubmodule _ _).smul_mem c hs,
      by change ‖c • v‖ = 1; simp [c, norm_smul, norm_ne_zero_iff.mpr hv]⟩
  refine ⟨t, ?_⟩
  change v = (‖v‖ : ℂ) • (‖v‖ : ℂ)⁻¹ • v
  rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hv), one_smul]

private lemma recover_of_operator (u₀ : MolecularFormTrial N) (D : TraceClass (H N))
    (hD : 0 ≤ D.val) (hm : squareExpectation 1 D = 1)
    (hf : squareExpectation (outsideSector N) D = 0)
    {ρ : R3 →₁[volume] ℝ} (hρ : ∀ B (hB : MeasurableSet B), regionCount N hB D = ∫ r in B, ρ r)
    {E : ℝ} (hE : ∀ k, energyTest N k D ≤ shift + E) :
    ∃ (u : ℕ → MolecularFormTrial N) (w : ℕ → ℝ) (e : ℝ), (∀ i, 0 ≤ w i) ∧ HasSum w 1 ∧
      HasSum (fun i => w i • (u i).densityL1) ρ ∧
      HasSum (fun i => w i * (u i).internalEnergy) e ∧ e ≤ E := by
  obtain ⟨v, hseries⟩ := exists_vectorDensity_series D hD
  have masses := hseries.mapL (squareExpectation (1 : H N →L[ℂ] H N))
  simp only [squareExpectation_vectorDensity, one_apply_eq_self, hm] at masses
  have hzero := hseries.mapL (squareExpectation (outsideSector N))
  simp only [squareExpectation_vectorDensity, hf] at hzero
  have hvf i : v i ∈ fermionicSector N := by
    apply (outsideSector_zero _).mp
    have h := sum_le_hasSum ({i} : Finset ℕ) (fun j _ => sq_nonneg _) hzero
    simp only [Finset.sum_singleton] at h
    simpa using (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
  have hvs i : v i ∈ SobolevSubmodule (N * 3) 1 := by
    apply mem_form_of_memLp_source
    apply memLp_of_cutoffMultiplier_bound source_meas _ (C := Real.sqrt ((shift + E) / shift))
    intro k
    have h := (sum_le_hasSum ({i} : Finset ℕ) (fun j _ => energyTest_nonneg (v j) k)
      (hseries.mapL (energyTest N k))).trans (hE k)
    rw [Finset.sum_singleton, energyTest_vector] at h
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ shift_pos).mpr
    change ‖sourceCut N k (v i)‖ ^ 2 * shift ≤ _
    linarith [sq_nonneg ‖pairCut N k (v i)‖]
  choose u hu using fun i => normalize_column u₀ (v i) (hvf i) (hvs i)
  let w i := ‖v i‖ ^ 2
  have hw i : 0 ≤ w i := sq_nonneg _
  have hx : HasSum (fun i => w i • vectorDensity (u i).state.val) D := by
    apply hseries.congr_fun
    intro i
    exact (vectorDensity_real_smul ‖v i‖ (u i).state.val).symm.trans
      (congrArg vectorDensity (hu i).symm)
  let f i := w i * (shift + (u i).internalEnergy)
  have fpos i : 0 ≤ f i := mul_nonneg (hw i) ((energyTest_nonneg (u i).state.val 0).trans
    ((trial_energyTest (u i)).1 0))
  have hbound (t : Finset ℕ) : t.sum f ≤ shift + E := by
    apply le_of_tendsto' (tendsto_finsetSum t fun i _ =>
      ((trial_energyTest (u i)).2.const_mul (w i)))
    intro k
    have hk := hx.mapL (energyTest N k)
    simp only [map_smul, smul_eq_mul] at hk
    exact (sum_le_hasSum t (fun j _ => mul_nonneg (hw j) (energyTest_nonneg (u j).state.val k))
      hk).trans (hE k)
  have hsum := summable_of_sum_le fpos hbound
  have htot := hsum.tsum_le_of_sum_le hbound
  refine ⟨u, w, (∑' i, f i) - shift, hw, masses, density_of_series u w hw masses hx hρ, ?_, ?_⟩
  · have hshift : HasSum (fun i => w i * shift) shift := by simpa using masses.mul_right shift
    apply (hsum.hasSum.sub hshift).congr_fun
    intro i
    dsimp [f]
    ring
  · linarith

/-- Finite ensembles with strongly convergent one-body densities and bounded mean
internal energies admit a countable ensemble at the limiting density with mean
internal energy at most the liminf. -/
theorem exists_countableEnsemble_of_tendsto {N : ℕ} (s : ℕ → Finset (MolecularFormTrial N))
    (w : ℕ → MolecularFormTrial N → ℝ) (hw : ∀ n, ∀ u ∈ s n, 0 ≤ w n u)
    (h1 : ∀ n, (s n).sum (w n) = 1) {ρ : R3 →₁[volume] ℝ}
    (hρ : Tendsto (fun n => ∑ u ∈ s n, w n u • u.densityL1) atTop (𝓝 ρ))
    {K : ℝ} (hE : ∀ n, ∑ u ∈ s n, w n u * u.internalEnergy ≤ K) :
    ∃ (u : ℕ → MolecularFormTrial N) (p : ℕ → ℝ) (e : ℝ), (∀ i, 0 ≤ p i) ∧ HasSum p 1 ∧
      HasSum (fun i => p i • (u i).densityL1) ρ ∧ HasSum (fun i => p i * (u i).internalEnergy) e ∧
      e ≤ liminf (fun n => ∑ u ∈ s n, w n u * u.internalEnergy) atTop := by
  classical
  let E n := ∑ u ∈ s n, w n u * u.internalEnergy
  have hpos (u : MolecularFormTrial N) : 0 ≤ u.internalEnergy := by
    apply add_nonneg
    · unfold formKinetic; positivity
    · apply integral_nonneg
      intro x
      unfold MolecularTrial.repulsion
      positivity
  have hb : atTop.IsBoundedUnder (· ≥ ·) E := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n in atTop, 0 ≤ E n
    exact Eventually.of_forall fun n => Finset.sum_nonneg fun u hu =>
      mul_nonneg (hw n u hu) (hpos u)
  obtain ⟨η, hηE, hη⟩ := exists_seq_tendsto_liminf (isCoboundedUnder_ge_of_le atTop hE) hb
  obtain ⟨D, φ, hφ, hD⟩ := exists_subseq_mixtureOperator (fun n => s (η n)) (fun n => w (η n))
    (fun n => hw _) (fun n => h1 _) (hρ.comp hη) (fun n => hE _)
  let j n := η (φ n)
  have hj : Tendsto j atTop atTop := hη.comp hφ.tendsto_atTop
  have hElim : Tendsto (fun n => E (j n)) atTop (𝓝 (liminf E atTop)) :=
    hηE.comp hφ.tendsto_atTop
  have hobs (A : TraceClass (H N) →L[ℝ] ℝ) :
      Tendsto (fun n => ∑ u ∈ s (j n), w (j n) u * A (vectorDensity u.state.val))
        atTop (𝓝 (A D)) := by
    simpa only [Function.comp_def, map_mixtureOperator] using
      (A.continuous.tendsto D).comp hD
  have hn : (s 0).Nonempty := by
    by_contra! h
    simpa [h] using h1 0
  obtain ⟨u₀, _⟩ := hn
  apply recover_of_operator u₀ D
  · exact ge_of_tendsto' ((densityInclusion.continuous.tendsto D).comp hD)
      (fun n => mixtureOperator_nonneg _ _ (hw (j n)))
  · apply tendsto_nhds_unique (hobs (squareExpectation 1))
    have he (n : ℕ) : ∀ u ∈ s (j n), w (j n) u *
        squareExpectation (1 : H N →L[ℂ] H N) (vectorDensity u.state.val) = w (j n) u := by
      intro u _
      rw [squareExpectation_vectorDensity, one_apply_eq_self,
        show ‖u.state.val‖ = 1 from u.normalized, one_pow, mul_one]
    simpa only [Finset.sum_congr rfl (he _), h1] using (tendsto_const_nhds (x := (1 : ℝ)))
  · apply tendsto_nhds_unique (hobs (squareExpectation (outsideSector N)))
    simpa only [squareExpectation_vectorDensity, fun u : MolecularFormTrial N =>
      (outsideSector_zero u.state.val).mpr u.state.property, norm_zero,
      zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero] using
      (tendsto_const_nhds (x := (0 : ℝ)))
  · intro B hB
    apply tendsto_nhds_unique (hobs (regionCount N hB))
    apply (((continuous_setIntegral B).tendsto ρ).comp (hρ.comp hj)).congr
    intro n
    simpa only [Function.comp_apply, id_eq, regionCount_vector] using
      integral_mixture (s (j n)) (w (j n)) id B
  · intro k
    apply le_of_tendsto_of_tendsto' (hobs (energyTest N k)) (hElim.const_add shift)
    intro n
    calc
      _ ≤ ∑ u ∈ s (j n), w (j n) u * (shift + u.internalEnergy) :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ((trial_energyTest u).1 k)
          (hw (j n) u hu)
      _ = shift + E (j n) := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1,
          one_mul, E]

end DFT.Continuum.Coulomb
