/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.FormGroundDensity
import QM.Schrodinger.HVZ.FormRellich

/-!
# Compactness for molecular pure states with a prescribed density

## Main results

The mass of configurations with any electron in a region is bounded by the
one-body density mass of that region. A common density therefore supplies
uniform tails for a kinetic-energy bounded sequence.
-/

noncomputable section

open QuantumMechanics SpaceDHilbertSpace QM.Schrodinger QM.Schrodinger.HVZ
open QM.Schrodinger.Kato MeasureTheory Filter Topology

namespace DFT.Continuum.Coulomb

variable {N : ℕ}

private lemma sq_int {d : ℕ} (u : SpaceDHilbertSpace d) :
    Integrable fun x => ‖u x‖ ^ 2 := (Lp.memLp u).norm.integrable_sq

private lemma density_int (u : SpaceDHilbertSpace (N * 3)) : Integrable (oneDensity ⇑u) := by
  simpa only [one_mul] using (oneDensity_pairing_of_integrable (ψt := ⇑u)
    (g := fun _ => 1) (fun _ => by simpa only [one_mul] using sq_int u)).1

/-- The one-body number density of a molecular form trial as an L¹ equivalence class. -/
noncomputable def MolecularFormTrial.densityL1 (u : MolecularFormTrial N) : R3 →₁[volume] ℝ :=
  (density_int u.state.val).toL1 u.density

lemma MolecularFormTrial.coe_densityL1 (u : MolecularFormTrial N) :
    ⇑u.densityL1 =ᵐ[volume] u.density := (density_int u.state.val).coeFn_toL1

lemma marginal_mass (s : Set R3) (hs : MeasurableSet s) (u : SpaceDHilbertSpace (N * 3)) :
    ∫ r in s, oneDensity ⇑u r =
      ∑ i : Fin N, ∫ x in pos i ⁻¹' s, ‖u x‖ ^ 2 := by
  classical
  let w := s.indicator fun _ => (1 : ℝ)
  have he := integral_mul_oneDensity (sq_int u) (g := w) (measurable_const.indicator hs)
    (M := 1) (fun r => by by_cases h : r ∈ s <;> simp [w, h])
  have hleft : (fun r => w r * oneDensity ⇑u r) = s.indicator (oneDensity ⇑u) := by
    funext r; by_cases h : r ∈ s <;> simp [w, h]
  rw [hleft, integral_indicator hs] at he
  refine he.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [← integral_indicator (hs.preimage (contDiff_pos i).continuous.measurable)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  by_cases h : pos i x ∈ s <;> simp [w, Set.indicator, h]

/-- Probability of finding at least one electron in a measurable set is bounded
by the expected number of electrons there. -/
theorem configuration_mass_le_density (s : Set R3) (hs : MeasurableSet s)
    (u : SpaceDHilbertSpace (N * 3)) :
    (∫ x in ⋃ i : Fin N, pos i ⁻¹' s, ‖u x‖ ^ 2) ≤ ∫ r in s, oneDensity ⇑u r := by
  classical
  have hm i := hs.preimage (contDiff_pos (N := N) i).continuous.measurable
  rw [marginal_mass s hs u, ← integral_indicator (MeasurableSet.iUnion hm)]
  simp_rw [← integral_indicator (hm _)]
  rw [← integral_finsetSum _ (fun i _ => (sq_int u).indicator (hm i))]
  apply integral_mono ((sq_int u).indicator (MeasurableSet.iUnion hm))
    (integrable_finsetSum _ fun i _ => (sq_int u).indicator (hm i))
  intro x
  have hpos i : 0 ≤ (pos i ⁻¹' s).indicator (fun z => ‖u z‖ ^ 2) x :=
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  by_cases h : x ∈ ⋃ i : Fin N, pos i ⁻¹' s
  · rw [Set.indicator_of_mem h]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact (Set.indicator_of_mem hi _).symm.le.trans
      (Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i))
  · rw [Set.indicator_of_notMem h]
    exact Finset.sum_nonneg fun i _ => hpos i

private lemma oneDensity_eq_of_mass_tendsto {u : ℕ → SpaceDHilbertSpace (N * 3)}
    {v : SpaceDHilbertSpace (N * 3)} (hv : Tendsto u atTop (𝓝 v)) {ρ : R3 → ℝ}
    (hi : Integrable ρ) (hm : ∀ s, MeasurableSet s →
      Tendsto (fun n => ∫ r in s, oneDensity ⇑(u n) r) atTop (𝓝 (∫ r in s, ρ r))) :
    oneDensity ⇑v =ᵐ[volume] ρ := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (density_int v) hi
  intro s hs _
  have h (w : SpaceDHilbertSpace (N * 3)) :
      ∫ r in s, oneDensity ⇑w r = ∑ i : Fin N,
        ‖regionCut (hs.preimage (contDiff_pos i).continuous.measurable) w‖ ^ 2 := by
    simp only [marginal_mass s hs, norm_regionCut_sq]
  rw [h]
  apply tendsto_nhds_unique (tendsto_finsetSum _ fun i _ =>
    (((regionCut (hs.preimage (contDiff_pos i).continuous.measurable)).continuous.tendsto v).comp
      hv).norm.pow 2)
  exact (hm s hs).congr fun n => h (u n)

/-- Equality of one-body densities is closed under strong L² convergence. -/
theorem oneDensity_eq_of_tendsto {u : ℕ → SpaceDHilbertSpace (N * 3)}
    {v : SpaceDHilbertSpace (N * 3)} (hv : Tendsto u atTop (𝓝 v)) {ρ : R3 → ℝ}
    (hρ : ∀ n, oneDensity ⇑(u n) =ᵐ[volume] ρ) : oneDensity ⇑v =ᵐ[volume] ρ := by
  apply oneDensity_eq_of_mass_tendsto hv ((density_int _).congr (hρ 0))
  intro s _
  exact tendsto_const_nhds.congr fun n => (integral_congr_ae (ae_restrict_of_ae (hρ n))).symm

private def outside (R : ℕ) : Set R3 := (Metric.closedBall 0 (R : ℝ))ᶜ

private lemma outside_meas (R : ℕ) : MeasurableSet (outside R) :=
  Metric.isClosed_closedBall.measurableSet.compl

private lemma density_tail {ρ : R3 → ℝ} (hρ : Integrable ρ) :
    Tendsto (fun R => ∫ r in outside R, ρ r) atTop (𝓝 0) := by
  have ht := tendsto_integral_of_dominated_convergence (μ := volume) (fun r => ‖ρ r‖)
    (F := fun n => (outside n).indicator ρ) (f := fun _ => 0)
    (fun n => hρ.aestronglyMeasurable.indicator (outside_meas n)) hρ.norm
    (fun n => ae_of_all _ fun r => by by_cases h : r ∈ outside n <;> simp [h])
    (ae_of_all _ fun r => by
      obtain ⟨M, hM⟩ := exists_nat_ge ‖r‖
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop M] with n hn
      have hr : r ∈ Metric.closedBall (0 : R3) (n : ℝ) := by
        simpa using hM.trans (Nat.cast_le.mpr hn)
      simp [outside, hr])
  simpa only [integral_indicator (outside_meas _), integral_zero] using ht

private def escape (N R : ℕ) := ⋃ i : Fin N, pos i ⁻¹' outside R

private lemma escape_meas (N R : ℕ) : MeasurableSet (escape N R) :=
  MeasurableSet.iUnion fun i => (outside_meas R).preimage (contDiff_pos i).continuous.measurable

private lemma inside_finite (N R : ℕ) : volume (escape N R)ᶜ ≠ ⊤ := by
  apply ne_of_lt
  refine (measure_mono (t := Metric.closedBall 0 (Real.sqrt (N * (R : ℝ) ^ 2))) ?_).trans_lt
    measure_closedBall_lt_top
  intro x hx
  apply Metric.mem_closedBall.mpr
  rw [dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  rw [norm_sq_eq_sum_pos]
  calc
    _ ≤ ∑ _ : Fin N, (R : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have h : pos i x ∉ outside R := fun h => hx (Set.mem_iUnion.mpr ⟨i, h⟩)
      simpa [outside] using h
    _ = _ := by simp

private lemma cut_split {d : ℕ} {s : Set (Space d)} (hs : MeasurableSet s)
    (u : SpaceDHilbertSpace d) : regionCut hs.compl u + regionCut hs u = u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (regionCut hs.compl u) (regionCut hs u), regionCut_ae hs.compl u,
    regionCut_ae hs u] with x hx h1 h2
  rw [hx, Pi.add_apply, h1, h2]
  by_cases h : x ∈ s <;> simp [h]

/-- The expected particle count of a finite mixture is the weighted sum of the counts. -/
lemma integral_mixture {ι : Type*} (s : Finset ι) (w : ι → ℝ) (u : ι → MolecularFormTrial N)
    (B : Set R3) :
    (∫ r in B, (∑ i ∈ s, w i • (u i).densityL1 : R3 →₁[volume] ℝ) r) =
      ∑ i ∈ s, w i * ∫ r in B, (u i).density r := by
  rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_fun_finsetSum s _)),
    integral_finsetSum _ (fun i _ => (L1.integrable_coeFn (w i • (u i).densityL1)).integrableOn)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [Lp.coeFn_smul (w i) (u i).densityL1, (u i).coe_densityL1] with r h1 h2
  simp [h1, h2]

/-- Strong convergence of the mean densities controls the average configuration-space
mass outside a finite-volume region, uniformly on a tail of the ensemble sequence. -/
theorem exists_region_mean_tail (s : ℕ → Finset (MolecularFormTrial N))
    (w : ℕ → MolecularFormTrial N → ℝ) (hw : ∀ n, ∀ u ∈ s n, 0 ≤ w n u)
    {ρ : R3 →₁[volume] ℝ} (hρ : Tendsto (fun n => ∑ u ∈ s n, w n u • u.densityL1) atTop (𝓝 ρ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : Set (Space (N * 3))) (hB : MeasurableSet B), volume B ≠ ⊤ ∧
      ∀ᶠ n in atTop, ∑ u ∈ s n, w n u * ‖u.state.val - regionCut hB u.state.val‖ ^ 2 < ε := by
  obtain ⟨R, hR⟩ := ((density_tail (L1.integrable_coeFn ρ)).eventually (gt_mem_nhds hε)).exists
  have hs := escape_meas N R
  refine ⟨_, hs.compl, inside_finite N R, ?_⟩
  have h := ((continuous_setIntegral (outside R)).tendsto ρ).comp hρ
  filter_upwards [h.eventually (gt_mem_nhds hR)] with n hn
  change (∫ r in outside R, (∑ u ∈ s n, w n u • u.densityL1 : R3 →₁[volume] ℝ) r) < ε at hn
  have he := integral_mixture (s n) (w n) id (outside R)
  simp only [id_eq] at he
  rw [he] at hn
  apply lt_of_le_of_lt (Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (hw n u hu)) hn
  rw [show u.state.val - regionCut hs.compl u.state.val = regionCut hs u.state.val by
    exact sub_eq_of_eq_add ((cut_split hs u.state.val).symm.trans (add_comm _ _)),
    norm_regionCut_sq]
  exact configuration_mass_le_density _ (outside_meas R) _

/-- Tightness and identification of the density limit follow from convergence of the
one-body mass on each measurable set to the mass of an integrable density. -/
theorem exists_subseq_of_density_mass_tendsto {u : ℕ → MolecularFormTrial N} {ρ : R3 → ℝ} {K : ℝ}
    (hi : Integrable ρ) (hm : ∀ s, MeasurableSet s →
      Tendsto (fun n => ∫ r in s, (u n).density r) atTop (𝓝 (∫ r in s, ρ r)))
    (hK : ∀ n, formKinetic (u n).memH1 ≤ K) :
    ∃ (φ : ℕ → ℕ) (v : MolecularFormTrial N), StrictMono φ ∧
      Tendsto (fun n => (u (φ n)).state.val) atTop (𝓝 v.state.val) ∧ v.density =ᵐ[volume] ρ ∧
      formKinetic v.memH1 ≤ K := by
  let w n := (u n).state.val
  obtain ⟨φ, v, hφ, hH, hbound, hloc⟩ := exists_subseq_form_local (u := w) (fun n => (u n).memH1)
    (C := 1) (fun n => (u n).normalized.le) hK
  have htail := density_tail hi
  have hlim : Tendsto (fun n => w (φ n)) atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    let δ := ε / 3
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨R, hR, hV⟩ := (htail.eventually (gt_mem_nhds (sq_pos_of_pos hδ)) |>.and
      ((density_tail (density_int v)).eventually (gt_mem_nhds (sq_pos_of_pos hδ)))).exists
    let s := escape N R
    have hs := escape_meas N R
    have hcut (a : SpaceDHilbertSpace (N * 3)) (ha : (∫ r in outside R, oneDensity ⇑a r) < δ ^ 2) :
        ‖regionCut hs a‖ < δ := by
      apply lt_of_pow_lt_pow_left₀ 2 hδ.le
      exact (norm_regionCut_sq hs a).le.trans_lt
        ((configuration_mass_le_density _ (outside_meas R) a).trans_lt ha)
    have hv := hcut v hV
    have hmR := (hm (outside R) (outside_meas R)).comp hφ.tendsto_atTop
    filter_upwards [(hloc sᶜ hs.compl (inside_finite N R)).eventually (gt_mem_nhds hδ),
      hmR.eventually (gt_mem_nhds hR)] with n hlocal htailn
    have hn := hcut (w (φ n)) htailn
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
    have he := norm_add_le (regionCut hs.compl (w (φ n) - v)) (regionCut hs (w (φ n) - v))
    rw [cut_split hs, map_sub (regionCut hs)] at he
    have ht := norm_sub_le (regionCut hs (w (φ n))) (regionCut hs v)
    change ‖regionCut hs.compl (w (φ n) - v)‖ < δ at hlocal
    dsimp only [δ] at hlocal hv hn
    linarith
  have ha := (fermionicSector N).isClosed.mem_of_tendsto hlim
    (Eventually.of_forall fun n => (u (φ n)).state.property)
  have hn : ‖v‖ = 1 := tendsto_nhds_unique hlim.norm
    (tendsto_const_nhds.congr fun n => (u (φ n)).normalized.symm)
  refine ⟨φ, ⟨⟨v, ha⟩, hH, hn⟩, hφ, hlim,
    oneDensity_eq_of_mass_tendsto hlim hi (fun s hs => (hm s hs).comp hφ.tendsto_atTop), ?_⟩
  rw [hn, add_le_add_iff_left, mul_le_mul_iff_right₀ (by positivity),
    mul_le_mul_iff_right₀ (by positivity)] at hbound
  exact hbound

/-- At fixed density and bounded kinetic energy, normalized antisymmetric molecular states
have an L²-convergent subsequence with a normalized antisymmetric H¹ limit of the same density. -/
theorem exists_subseq_fixedDensity {u : ℕ → MolecularFormTrial N} {ρ : R3 → ℝ} {K : ℝ}
    (hρ : ∀ n, (u n).density =ᵐ[volume] ρ) (hK : ∀ n, formKinetic (u n).memH1 ≤ K) :
    ∃ (φ : ℕ → ℕ) (v : MolecularFormTrial N), StrictMono φ ∧
      Tendsto (fun n => (u (φ n)).state.val) atTop (𝓝 v.state.val) ∧ v.density =ᵐ[volume] ρ ∧
      formKinetic v.memH1 ≤ K := by
  apply exists_subseq_of_density_mass_tendsto ((density_int _).congr (hρ 0)) _ hK
  intro s _
  exact tendsto_const_nhds.congr fun n => (integral_congr_ae (ae_restrict_of_ae (hρ n))).symm

/-- The fixed-density kinetic sublevel is compact in the ambient L² norm. -/
theorem isCompact_fixedDensity_kineticSublevel (N : ℕ) (ρ : R3 → ℝ) (K : ℝ) :
    IsCompact {ψ : SpaceDHilbertSpace (N * 3) | ∃ u : MolecularFormTrial N,
      u.state.val = ψ ∧ u.density =ᵐ[volume] ρ ∧ formKinetic u.memH1 ≤ K} := by
  apply isCompact_iff_isSeqCompact.mpr
  intro x hx
  choose u he hρ hK using hx
  obtain ⟨φ, v, hφ, hv, hρv, hKv⟩ := exists_subseq_fixedDensity hρ hK
  exact ⟨v.state.val, ⟨v, rfl, hρv, hKv⟩, φ, hφ, hv.congr fun n => he (φ n)⟩

end DFT.Continuum.Coulomb
