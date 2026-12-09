/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.FixedDensityCompact

/-!
# Attainment and lower semicontinuity of the molecular pure-state constrained search

## Main results

Every density represented by a normalized antisymmetric H¹ state has a
representative minimizing the kinetic plus electron–electron Coulomb energy.
The extended pure-state functional is lower semicontinuous in the L¹ norm.
-/

noncomputable section

open QuantumMechanics SpaceDHilbertSpace QM.Schrodinger QM.Schrodinger.HVZ
open QM.Schrodinger.Kato MeasureTheory Filter Topology

namespace DFT.Continuum.Coulomb

variable {N : ℕ}

private def pairIntegrand (u : MolecularFormTrial N) (x : Space (N * 3)) : ℝ :=
  MolecularTrial.repulsion x * ‖u.state.val x‖ ^ 2

private lemma pair_nonneg (u : MolecularFormTrial N) (x : Space (N * 3)) :
    0 ≤ pairIntegrand u x := by
  unfold pairIntegrand MolecularTrial.repulsion
  positivity

private lemma pair_integrable (u : MolecularFormTrial N) : Integrable (pairIntegrand u) := by
  change Integrable (fun x => MolecularTrial.repulsion x * ‖u.state.val x‖ ^ 2)
  simpa [molecule, molecularPotential, MolecularTrial.repulsion] using
    molecularPotential_integrable (K := 0) Fin.elim0 Fin.elim0 u.memH1

/-- Fatou's lemma for the pair energy along a strongly convergent sequence whose
pair energies converge. -/
private lemma pair_le_of_tendsto {u : ℕ → MolecularFormTrial N} {v : MolecularFormTrial N}
    (hu : Tendsto (fun n => (u n).state.val) atTop (𝓝 v.state.val)) {b : ℝ}
    (hb : Tendsto (fun n => ∫ x, pairIntegrand (u n) x) atTop (𝓝 b)) :
    (∫ x, pairIntegrand v x) ≤ b := by
  obtain ⟨φ, hφ, hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have he (w : MolecularFormTrial N) := ofReal_integral_eq_lintegral_ofReal
    (pair_integrable w) (ae_of_all _ (pair_nonneg w))
  apply (ENNReal.ofReal_le_ofReal_iff (ge_of_tendsto' hb fun n =>
    integral_nonneg (pair_nonneg (u n)))).mp
  rw [he v]
  let f n x := ENNReal.ofReal (pairIntegrand (u (φ n)) x)
  calc
    _ = ∫⁻ x, liminf (fun n => f n x) atTop := by
      apply lintegral_congr_ae
      filter_upwards [hpoint] with x hx
      exact ((ENNReal.continuous_ofReal.tendsto _).comp
        ((hx.norm.pow 2).const_mul (MolecularTrial.repulsion x))).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, f n x) atTop := lintegral_liminf_le' fun n =>
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable (pair_integrable _).aemeasurable
    _ = _ := by
      simp only [f, ← he]
      exact ((ENNReal.continuous_ofReal.tendsto _).comp (hb.comp hφ.tendsto_atTop)).liminf_eq

/-- Closed fixed-density kinetic sublevels preserve an asymptotic kinetic bound. -/
private lemma kinetic_le_of_tendsto {u : ℕ → MolecularFormTrial N} {v : MolecularFormTrial N}
    {ρ : R3 → ℝ} (hρ : ∀ n, (u n).density =ᵐ[volume] ρ)
    (hu : Tendsto (fun n => (u n).state.val) atTop (𝓝 v.state.val)) {t : ℝ}
    (ht : Tendsto (fun n => formKinetic (u n).memH1) atTop (𝓝 t)) :
    formKinetic v.memH1 ≤ t := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  obtain ⟨w, hw, _, hK⟩ := (isCompact_fixedDensity_kineticSublevel N ρ b).isClosed.mem_of_tendsto
    hu ((ht.eventually (gt_mem_nhds hb)).mono fun n hn => ⟨u n, rfl, hρ n, hn.le⟩)
  cases w with | mk w hw₁ hw₂ =>
    cases v with | mk v hv₁ hv₂ =>
      have heq : w = v := Subtype.ext hw
      cases heq
      exact hK

/-- At every density represented by a normalized antisymmetric H¹ trial, some such
trial attains the least kinetic plus pair-repulsion energy at that density. -/
theorem exists_fixedDensity_minimizer {ρ : R3 → ℝ}
    (hρ : ∃ w : MolecularFormTrial N, w.density =ᵐ[volume] ρ) :
    ∃ v : MolecularFormTrial N, v.density =ᵐ[volume] ρ ∧
      IsLeast {e | ∃ w : MolecularFormTrial N, w.density =ᵐ[volume] ρ ∧ e = w.internalEnergy}
        v.internalEnergy := by
  let S := {e | ∃ w : MolecularFormTrial N, w.density =ᵐ[volume] ρ ∧ e = w.internalEnergy}
  have hkin (w : MolecularFormTrial N) : 0 ≤ formKinetic w.memH1 := by
    unfold formKinetic
    positivity
  have hle (w : MolecularFormTrial N) : formKinetic w.memH1 ≤ w.internalEnergy :=
    le_add_of_nonneg_right (integral_nonneg (pair_nonneg w))
  obtain ⟨w, hw⟩ := hρ
  have hS : S.Nonempty := ⟨_, w, hw, rfl⟩
  have hB : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact (hkin z).trans (hle z)
  obtain ⟨e, he, hlim, hmem⟩ := exists_seq_tendsto_sInf hS hB
  choose u hu heq using hmem
  have hK n : formKinetic (u n).memH1 ≤ e 0 :=
    (hle _).trans ((heq n).symm.le.trans (he (Nat.zero_le n)))
  obtain ⟨φ, v, hφ, hv, hρv, _⟩ := exists_subseq_fixedDensity hu hK
  obtain ⟨t, _, ψ, hψ, ht⟩ := isCompact_Icc.tendsto_subseq
    (fun n => show formKinetic (u (φ n)).memH1 ∈ Set.Icc 0 (e 0) from ⟨hkin _, hK _⟩)
  let z n := u (φ (ψ n))
  have hz : Tendsto (fun n => (z n).state.val) atTop (𝓝 v.state.val) := hv.comp hψ.tendsto_atTop
  have hT := kinetic_le_of_tendsto (u := z) (fun n => hu _) hz ht
  have hE := (hlim.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop
  have hW : Tendsto (fun n => ∫ x, pairIntegrand (z n) x) atTop (𝓝 (sInf S - t)) := by
    apply (hE.sub ht).congr
    intro n
    change e (φ (ψ n)) - formKinetic (z n).memH1 = _
    rw [heq]
    exact add_sub_cancel_left _ _
  have hpair := pair_le_of_tendsto hz hW
  refine ⟨v, hρv, ⟨⟨v, hρv, rfl⟩, fun a ha => le_trans ?_ (csInf_le hB ha)⟩⟩
  change formKinetic v.memH1 + (∫ x, pairIntegrand v x) ≤ sInf S
  linarith

/-- The molecular pure-state Levy–Lieb functional on L¹ densities, with value
`⊤` when the prescribed density has no normalized antisymmetric H¹ representative. -/
def pureStateLevyLieb (N : ℕ) (ρ : R3 →₁[volume] ℝ) : EReal :=
  ⨅ w : {u : MolecularFormTrial N // u.density =ᵐ[volume] ⇑ρ}, (w.val.internalEnergy : EReal)

/-- The infinite-energy densities are exactly those with an empty pure-state search. -/
theorem pureStateLevyLieb_eq_top_iff (N : ℕ) (ρ : R3 →₁[volume] ℝ) :
    pureStateLevyLieb N ρ = ⊤ ↔ ¬ ∃ u : MolecularFormTrial N, u.density =ᵐ[volume] ⇑ρ := by
  simp [pureStateLevyLieb, iInf_eq_top]

/-- For a convergent sequence of densities with trial energies bounded by K,
the limit admits a trial below any strictly larger energy threshold. -/
private lemma exists_limit_trial {ρn : ℕ → R3 →₁[volume] ℝ} {ρ : R3 →₁[volume] ℝ}
    (hlim : Tendsto ρn atTop (𝓝 ρ)) {u : ℕ → MolecularFormTrial N}
    (hu : ∀ n, (u n).density =ᵐ[volume] ⇑(ρn n)) {K b : ℝ}
    (hE : ∀ n, (u n).internalEnergy ≤ K) (hb : K < b) :
    ∃ v : MolecularFormTrial N, v.density =ᵐ[volume] ⇑ρ ∧ v.internalEnergy ≤ b := by
  let W n := ∫ x, pairIntegrand (u n) x
  have hsum n : formKinetic (u n).memH1 + W n ≤ K := hE n
  have hW n : W n ∈ Set.Icc 0 K := by
    have hT : 0 ≤ formKinetic (u n).memH1 := by unfold formKinetic; positivity
    exact ⟨integral_nonneg (pair_nonneg _), by linarith [hsum n]⟩
  obtain ⟨p, _, φ, hφ, hp⟩ := isCompact_Icc.tendsto_subseq hW
  -- Eventually W exceeds p − (b − K), so the kinetic energy is bounded by b − p.
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hp.eventually (lt_mem_nhds
    (show p - (b - K) < p by linarith)))
  let idx n := φ (n + m)
  have hidx : Tendsto idx atTop atTop := hφ.tendsto_atTop.comp (tendsto_add_atTop_nat m)
  have hk n : formKinetic (u (idx n)).memH1 ≤ b - p := by
    have h := hm (n + m) (Nat.le_add_left _ _)
    change p - (b - K) < W (idx n) at h
    linarith [hsum (idx n)]
  have hmass (s : Set R3) :
      Tendsto (fun n => ∫ r in s, (u (idx n)).density r) atTop (𝓝 (∫ r in s, ρ r)) := by
    apply (((continuous_setIntegral s).tendsto ρ).comp (hlim.comp hidx)).congr
    exact fun n => integral_congr_ae (ae_restrict_of_ae (hu (idx n)).symm)
  obtain ⟨ψ, v, hψ, hv, hρv, hTv⟩ := exists_subseq_of_density_mass_tendsto
    (L1.integrable_coeFn ρ) (fun s _ => hmass s) hk
  have hWv := pair_le_of_tendsto hv ((hp.comp (tendsto_add_atTop_nat m)).comp hψ.tendsto_atTop)
  refine ⟨v, hρv, ?_⟩
  change formKinetic v.memH1 + (∫ x, pairIntegrand v x) ≤ b
  linarith

/-- At fixed electron number the extended molecular pure-state Levy–Lieb functional
is lower semicontinuous for strong L¹ convergence of the one-body density. -/
theorem lowerSemicontinuous_pureStateLevyLieb (N : ℕ) :
    LowerSemicontinuous (pureStateLevyLieb N) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro a
  apply isSeqClosed_iff_isClosed.mp
  intro ρn ρ hsub hlim
  change pureStateLevyLieb N ρ ≤ a
  by_contra! h
  obtain ⟨b, hab, hb⟩ := EReal.exists_between_coe_real h
  obtain ⟨K, haK, hKb⟩ := EReal.exists_between_coe_real hab
  have htrial n : ∃ w : {u : MolecularFormTrial N // u.density =ᵐ[volume] ⇑(ρn n)},
      (w.val.internalEnergy : EReal) < K := by
    apply iInf_lt_iff.mp
    exact lt_of_le_of_lt (hsub n) haK
  choose w hw using htrial
  obtain ⟨v, hρv, hv⟩ := exists_limit_trial hlim (fun n => (w n).property)
    (fun n => (EReal.coe_lt_coe_iff.mp (hw n)).le) (EReal.coe_lt_coe_iff.mp hKb)
  exact hb.not_ge ((iInf_le (fun z : {u : MolecularFormTrial N // u.density =ᵐ[volume] ⇑ρ} =>
    (z.val.internalEnergy : EReal)) ⟨v, hρv⟩).trans (EReal.coe_le_coe_iff.mpr hv))

/-- The constrained energy of an L¹ limit is bounded by the liminf of the energies. -/
theorem pureStateLevyLieb_le_liminf (N : ℕ) {ρn : ℕ → R3 →₁[volume] ℝ} {ρ : R3 →₁[volume] ℝ}
    (hρ : Tendsto ρn atTop (𝓝 ρ)) :
    pureStateLevyLieb N ρ ≤ liminf (fun n => pureStateLevyLieb N (ρn n)) atTop :=
  ((lowerSemicontinuous_pureStateLevyLieb N).le_liminf ρ).trans hρ.liminf_le_liminf_comp

end DFT.Continuum.Coulomb
