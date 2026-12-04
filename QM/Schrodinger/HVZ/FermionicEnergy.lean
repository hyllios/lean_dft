/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.FermionicCore

/-!
# Variational energy in the spinless fermionic sector

## Main results

* `fermionicEnergy_eq_sInf_schwartz` identifies the infimum on the closed operator domain
  with the infimum on normalized antisymmetric Schwartz functions.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem QM.Schrodinger.Kato
open SpaceDHilbertSpace MeasureTheory SchwartzMap Filter Topology

namespace QM.Schrodinger.HVZ

variable {N K : ℕ} (R : Fin K → R3) (Z : Fin K → ℝ)

/-- The Rayleigh values on normalized antisymmetric vectors in the closed operator domain. -/
def fermionicFormValues (N : ℕ) : Set ℝ :=
  {e | ∃ u : (fermionicHamiltonian R Z N).domain, ‖(u : FermionicSpace N)‖ = 1 ∧
    e = (inner ℂ (u : FermionicSpace N) (fermionicHamiltonian R Z N u)).re}

/-- Ground energy in the spinless fermionic sector. -/
noncomputable def fermionicEnergy (N : ℕ) := sInf (fermionicFormValues R Z N)

private noncomputable def trialVector (f : 𝓢(Space (N * 3), ℂ))
    (hf : schwartzIncl volume f ∈ fermionicSector N) :
    (fermionicHamiltonian R Z N).domain :=
  ⟨⟨schwartzIncl volume f, hf⟩, (LinearPMap.le_closure _).1
    ((molecule N R Z).mem_hamiltonian_domain_schwartz _ (molecule_potential R Z N) f)⟩

private theorem trial_form (f : 𝓢(Space (N * 3), ℂ))
    (hf : schwartzIncl volume f ∈ fermionicSector N) :
    (inner ℂ (trialVector R Z f hf : FermionicSpace N)
      (fermionicHamiltonian R Z N (trialVector R Z f hf))).re =
      kinForm f + potForm (molecule N R Z).potential f := by
  let Q := molecule N R Z
  let v := Q.schwartzDom _ (molecule_potential R Z N) f
  change (inner ℂ (schwartzIncl volume f) (Q.hamiltonianOperator.closure _)).re = _
  rw [← Q.form_schwartz _ (molecule_m R Z N) (molecule_potential R Z N)]
  congr 2
  exact ((LinearPMap.le_closure Q.hamiltonianOperator).2 (x := v) rfl).symm

theorem fermionicFormValues_nonempty (N : ℕ) : (fermionicFormValues R Z N).Nonempty := by
  obtain ⟨f, hf, hn⟩ := exists_nonzero_fermionic_schwartz N
  let u := trialVector R Z f hf
  let r := ‖schwartzIncl volume f‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hn
  refine ⟨_, ((r⁻¹ : ℝ) : ℂ) • u, ?_, rfl⟩
  rw [Submodule.coe_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ hr

theorem fermionicFormValues_subset (N : ℕ) :
    fermionicFormValues R Z N ⊆ (molecule N R Z).formValues := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨⟨u.val.val, u.property⟩, hu, rfl⟩

theorem fermionicFormValues_bddBelow (N : ℕ) : BddBelow (fermionicFormValues R Z N) :=
  (molecule_formValues_bddBelow R Z N).mono (fermionicFormValues_subset R Z N)

theorem molEnergy_le_fermionicEnergy (N : ℕ) : molEnergy N R Z ≤ fermionicEnergy R Z N :=
  csInf_le_csInf (molecule_formValues_bddBelow R Z N) (fermionicFormValues_nonempty R Z N)
    (fermionicFormValues_subset R Z N)

/-- The fermionic ground energy bounds the quadratic form on the whole operator domain. -/
theorem fermionicEnergy_mul_le (u : (fermionicHamiltonian R Z N).domain) :
    fermionicEnergy R Z N * ‖(u : FermionicSpace N)‖ ^ 2 ≤
      (inner ℂ (u : FermionicSpace N) (fermionicHamiltonian R Z N u)).re := by
  by_cases hu : (u : FermionicSpace N) = 0
  · have : u = 0 := Subtype.ext hu
    simp [this]
  let r := ‖(u : FermionicSpace N)‖
  have hr : 0 < r := norm_pos_iff.mpr hu
  let c : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have hc : ‖c‖ = r⁻¹ := by simp [c, Real.norm_eq_abs, abs_of_pos hr]
  have hn : ‖((c • u : (fermionicHamiltonian R Z N).domain) : FermionicSpace N)‖ = 1 := by
    rw [Submodule.coe_smul, norm_smul, hc]
    exact inv_mul_cancel₀ hr.ne'
  have h := csInf_le (fermionicFormValues_bddBelow R Z N) ⟨c • u, hn, rfl⟩
  rw [LinearPMap.map_smul, Submodule.coe_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc, mul_comm ((starRingEnd ℂ) c) c, Complex.mul_conj, Complex.re_ofReal_mul,
    Complex.normSq_eq_norm_sq, hc] at h
  have h' := mul_le_mul_of_nonneg_right h (sq_nonneg r)
  calc
    _ ≤ _ := h'
    _ = _ := by field_simp

/-- Variational bound on an antisymmetric Schwartz function of arbitrary norm. -/
theorem form_ge_fermionicEnergy (f : 𝓢(Space (N * 3), ℂ))
    (hf : schwartzIncl volume f ∈ fermionicSector N) :
    fermionicEnergy R Z N * (∫ x, ‖f x‖ ^ 2) ≤
      kinForm f + potForm (molecule N R Z).potential f := by
  rw [← trial_form R Z f hf, ← norm_schwartzIncl_sq]
  exact fermionicEnergy_mul_le R Z (trialVector R Z f hf)

/-- There are normalized antisymmetric Schwartz trials arbitrarily close to the sector energy. -/
theorem exists_fermionic_schwartz_lt (N : ℕ) {b : ℝ} (hb : fermionicEnergy R Z N < b) :
    ∃ f : 𝓢(Space (N * 3), ℂ), schwartzIncl volume f ∈ fermionicSector N ∧
      (∫ x, ‖f x‖ ^ 2) = 1 ∧ kinForm f + potForm (molecule N R Z).potential f < b := by
  let Q := molecule N R Z
  let hQ := molecule_potential R Z N
  obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := exists_lt_of_csInf_lt (fermionicFormValues_nonempty R Z N) hb
  obtain ⟨g, hg, hv, hT⟩ := exists_fermionic_schwartz_graph_approx R Z u
  let r j := ‖schwartzIncl volume (g j)‖
  have hn : Tendsto r atTop (𝓝 1) := by
    change ‖u.val.val‖ = 1 at hu
    simpa only [hu] using hv.norm
  let c (j : ℕ) : ℂ := ((r j)⁻¹ : ℝ)
  have hc : Tendsto c atTop (𝓝 1) := by
    simpa [c, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto _).comp (hn.inv₀ one_ne_zero)
  have hv' := hc.smul hv
  have hT' := hc.smul hT
  simp only [one_smul] at hv' hT'
  have hform := (Complex.continuous_re.tendsto _).comp (hv'.inner hT')
  obtain ⟨j, hj, hjb⟩ := ((hn.eventually (lt_mem_nhds zero_lt_one)).and
    (hform.eventually (gt_mem_nhds he))).exists
  let f := c j • g j
  have hf : schwartzIncl volume f = c j • schwartzIncl volume (g j) := map_smul _ _ _
  have hdom : Q.schwartzDom _ hQ f = c j • Q.schwartzDom _ hQ (g j) := Subtype.ext hf
  refine ⟨f, hf ▸ (fermionicSector N).smul_mem _ (hg j), ?_, ?_⟩
  · rw [← norm_schwartzIncl_sq, hf, norm_smul]
    change (‖(((r j)⁻¹ : ℝ) : ℂ)‖ * r j) ^ 2 = 1
    rw [Complex.norm_real]
    simp [Real.norm_eq_abs, abs_of_pos hj, ne_of_gt hj]
  · rw [← Q.form_schwartz _ (molecule_m R Z N) hQ, hdom, LinearPMap.map_smul, hf]
    exact hjb

/-- H1 on the fermionic domain, including the normalization of graph approximants. -/
theorem fermionicEnergy_eq_sInf_schwartz (N : ℕ) : fermionicEnergy R Z N =
    sInf {e : ℝ | ∃ f : 𝓢(Space (N * 3), ℂ), schwartzIncl volume f ∈ fermionicSector N ∧
      (∫ x, ‖f x‖ ^ 2) = 1 ∧ e = kinForm f + potForm (molecule N R Z).potential f} := by
  symm
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨f, hf, hn, -⟩ := exists_fermionic_schwartz_lt R Z N (lt_add_one (fermionicEnergy R Z N))
    exact ⟨_, f, hf, hn, rfl⟩
  · rintro _ ⟨f, hf, hn, rfl⟩
    rw [← trial_form R Z f hf]
    apply csInf_le (fermionicFormValues_bddBelow R Z N)
    refine ⟨trialVector R Z f hf, ?_, rfl⟩
    change ‖schwartzIncl volume f‖ = 1
    rw [← norm_schwartzIncl_sq] at hn
    nlinarith [norm_nonneg (schwartzIncl volume f)]
  · intro b hb
    obtain ⟨f, hf, hn, he⟩ := exists_fermionic_schwartz_lt R Z N hb
    exact ⟨_, ⟨f, hf, hn, rfl⟩, he⟩

end QM.Schrodinger.HVZ
