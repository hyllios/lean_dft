/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.FermionicFormDomain

/-!
# The fermionic variational bound on the molecular form domain

## Main results

The Dirichlet integral gives the closed kinetic expectation on H².
On normalized antisymmetric H¹ states the kinetic and potential forms bound
the molecular fermionic energy from above.
-/

noncomputable section

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem QM.Schrodinger.Kato
open SpaceDHilbertSpace MeasureTheory SchwartzMap Filter Topology Constants

namespace QM.Schrodinger.HVZ

variable {N K d : ℕ}

/-- The atomic-unit kinetic energy on H¹, one half the squared L² norm of the weak gradient. -/
def formKinetic {u : SpaceDHilbertSpace d} (hu : u ∈ SobolevSubmodule d 1) : ℝ :=
  (1 / 2) * ∑ i, ‖formDerivative hu i‖ ^ 2

private lemma tendsto_kinForm {u : SpaceDHilbertSpace d} (hu : u ∈ SobolevSubmodule d 1)
    {f : ℕ → 𝓢(Space d, ℂ)} (hd : ∀ i, Tendsto (fun n => schwartzIncl volume (dB i (f n)))
      atTop (𝓝 (formDerivative hu i))) :
    Tendsto (fun n => kinForm (f n)) atTop (𝓝 (formKinetic hu)) := by
  simp only [kinForm, ← norm_schwartzIncl_sq]
  exact (tendsto_finsetSum _ fun i _ => (hd i).norm.pow 2).const_mul _

/-- On H² the weak-gradient energy equals the closed kinetic expectation in atomic units. -/
theorem formKinetic_eq_expectation (Q : SpaceDQuantumSystem d) (hm : Q.m = (ℏ : ℝ) ^ 2)
    {u : SpaceDHilbertSpace d} (hu : u ∈ SobolevSubmodule d 1)
    (h₂ : u ∈ Q.kineticOperator.closure.domain) :
    formKinetic hu = (inner ℂ u (Q.kineticOperator.closure ⟨u, h₂⟩)).re := by
  obtain ⟨g, b, hg, hx⟩ := exists_formSmooth_tendsto hu
  let f n := formSmooth (g n)
  have hd i : Tendsto (fun n => schwartzIncl volume (dB i (f n))) atTop
      (𝓝 (formDerivative hu i)) := by
    obtain ⟨v, hv, hl⟩ := smooth_derivatives hg hx i
    have he : v = formDerivative hu i := hv.unique (exists_formDerivative hu i).choose_spec
    rw [← he]; exact hl
  let Tu := Q.kineticOperator.closure ⟨u, h₂⟩
  have mixed (θ : 𝓢(Space d, ℂ)) :
      inner ℂ (schwartzIncl volume θ) Tu = (1 / 2 : ℂ) *
        ∑ i, inner ℂ (schwartzIncl volume (dB i θ)) (formDerivative hu i) := by
    let x := (⟨schwartzIncl volume θ, Q.schwartzIncl_mem_kineticOperator_domain θ⟩ :
      Q.kineticOperator.domain)
    have h := (LinearPMap.IsSelfAdjoint.isSymmetric Q.kineticOperator_isEssentiallySelfAdjoint)
      ⟨x.val, Q.kineticOperator.le_closure.1 x.property⟩ ⟨u, h₂⟩
    rw [← Q.kineticOperator.le_closure.2 (x := x) rfl, Q.kineticOperator_schwartz] at h
    change inner ℂ (schwartzIncl volume (Q.kineticCLM θ)) u =
      inner ℂ (schwartzIncl volume θ) Tu at h
    have hl : Q.kineticCLM θ = (-(1 / 2) : ℂ) • ∑ i, dB i (dB i θ) := by
      ext z
      rw [Q.kineticCLM_apply_eq_laplacian hm, laplacian_schwartz_eq_sum]
      simp
    rw [← h, hl, _root_.map_smul, map_sum, inner_smul_left, sum_inner]
    simp_rw [fun i => (exists_formDerivative hu i).choose_spec (dB i θ)]
    norm_num [formDerivative, map_ofNat]
  have hl := tendsto_finsetSum Finset.univ fun i _ =>
    (hd i).inner (𝕜 := ℂ) (tendsto_const_nhds (x := formDerivative hu i))
  have he := tendsto_nhds_unique (hx.inner (𝕜 := ℂ) (tendsto_const_nhds (x := Tu)))
    ((hl.const_mul (1 / 2 : ℂ)).congr (fun n => (mixed (f n)).symm))
  change formKinetic hu = (inner ℂ u Tu).re
  rw [he]
  simp [formKinetic, inner_self_eq_norm_sq_to_K, Complex.mul_re, ← Complex.ofReal_pow]

variable (R : Fin K → R3) (Z : Fin K → ℝ)

lemma mem_molecularPotential_domain {u : SpaceDHilbertSpace (N * 3)}
    (hu : u ∈ SobolevSubmodule (N * 3) 1) : u ∈ (molecule N R Z).potentialOperator.domain := by
  rw [potentialOperator_eq, mem_mulOperator_domain_iff, molecule_potential R Z N,
    coulombSum_smul_eq]
  exact memLp_finsetSum' _ fun t _ => CoulombTerm.memHS_smul_of_memH1 _ hu

lemma molecularPotential_integrable {u : SpaceDHilbertSpace (N * 3)}
    (hu : u ∈ SobolevSubmodule (N * 3) 1) :
    Integrable fun x => (molecule N R Z).potential x * ‖u x‖ ^ 2 := by
  have h := mem_molecularPotential_domain R Z hu
  rw [potentialOperator_eq, mem_mulOperator_domain_iff] at h
  have hm := measurable_coulombSum (molecularTerms R (fun (_ : Fin N) k => -Z k)
      (fun _ _ => (1 : ℝ)))
  rw [← molecule_potential R Z N] at hm
  apply (integrable_norm_iff (hm.aestronglyMeasurable.mul
    ((Lp.aestronglyMeasurable u).norm.pow _))).mp
  exact (h.norm.integrable_mul (Lp.memLp u).norm).congr
    (Eventually.of_forall fun x => by simp [Function.comp_apply, norm_mul, pow_two, mul_assoc])

lemma molecularPotential_expectation {u : SpaceDHilbertSpace (N * 3)}
    (hu : u ∈ (molecule N R Z).potentialOperator.domain) :
    (inner ℂ u ((molecule N R Z).potentialOperator ⟨u, hu⟩)).re =
      ∫ x, (molecule N R Z).potential x * ‖u x‖ ^ 2 := by
  let Q := molecule N R Z
  let v := Q.potentialOperator ⟨u, hu⟩
  have he : (fun x => inner ℂ (u x) (v x)) =ᵐ[volume]
      fun x => ((Q.potential x * ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [mulOperator_apply_ae (μ := volume) (f := Complex.ofReal ∘ Q.potential)
      ⟨u, hu⟩] with x hx
    change v x = (Q.potential x : ℂ) * u x at hx
    rw [RCLike.inner_apply, hx, mul_assoc, Complex.mul_conj']
    push_cast
    rfl
  change (inner ℂ u v).re = _
  rw [MeasureTheory.L2.inner_def, integral_congr_ae he, integral_complex_ofReal]
  rfl

/-- The fermionic Rayleigh bound extends to all normalized antisymmetric H¹ states. -/
theorem fermionicEnergy_le_form {u : SpaceDHilbertSpace (N * 3)}
    (hu : u ∈ SobolevSubmodule (N * 3) 1) (ha : u ∈ fermionicSector N) (hn : ‖u‖ = 1) :
    fermionicEnergy R Z N ≤ formKinetic hu + ∫ x, (molecule N R Z).potential x * ‖u x‖ ^ 2 := by
  obtain ⟨f, hf, hx, hd⟩ := exists_fermionic_form_approx hu ha hn
  let Q := molecule N R Z
  let T := molecularTerms R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ))
  have hQ : Q.potential = coulombSum T := molecule_potential R Z N
  let x n := schwartzIncl volume (f n)
  change Tendsto x atTop (𝓝 u) at hx
  let y n := Q.potentialOperator ⟨x n, (Q.mem_hamiltonian_domain_schwartz T hQ (f n)).2⟩
  let v := Q.potentialOperator ⟨u, mem_molecularPotential_domain R Z hu⟩
  have hsym : Q.potentialOperator.IsSymmetric := Q.potentialOperator_isSymmetric_sum T hQ
  have hk := tendsto_kinForm hu hd
  have hb (n) : ‖y n‖ ≤ sumKappa T Q * Real.sqrt (kinForm (f n)) := by
    change ‖Q.potentialOperator _‖ ≤ _
    rw [Q.potentialOperator_schwartz_sum T hQ]
    have h := Q.norm_coulombSum_le T (f n)
    rw [Q.re_inner_kineticOperator, molecule_m R Z N] at h
    simp only [kinForm, ← norm_schwartzIncl_sq, dB]
    convert h using 3
    field_simp [ℏ_ne_zero]
  let B := sumKappa T Q * Real.sqrt (formKinetic hu) + 1
  have hB : ∀ᶠ n in atTop, ‖y n‖ ≤ B := by
    filter_upwards [(hk.sqrt.const_mul (sumKappa T Q)).eventually
      (gt_mem_nhds (show sumKappa T Q * Real.sqrt (formKinetic hu) < B by dsimp [B]; linarith))]
      with n h using (hb n).trans h.le
  have hz : Tendsto (fun n => inner ℂ (x n - u) (y n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hB.mono fun n h => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left h (norm_nonneg _)))
    simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.mp hx).mul_const B
  have hp : Tendsto (fun n => inner ℂ (x n) (y n)) atTop (𝓝 (inner ℂ u v)) := by
    have hs n : inner ℂ v (x n) = inner ℂ u (y n) :=
      hsym ⟨u, mem_molecularPotential_domain R Z hu⟩
        ⟨x n, (Q.mem_hamiltonian_domain_schwartz T hQ (f n)).2⟩
    have hs0 : inner ℂ v u = inner ℂ u v :=
      hsym ⟨u, mem_molecularPotential_domain R Z hu⟩ ⟨u, mem_molecularPotential_domain R Z hu⟩
    simpa only [inner_sub_left, hs, sub_add_cancel, zero_add, hs0] using
      hz.add (tendsto_const_nhds (x := v) |>.inner hx)
  rw [← molecularPotential_expectation R Z (mem_molecularPotential_domain R Z hu)]
  apply ge_of_tendsto' (hk.add ((Complex.continuous_re.tendsto _).comp hp))
  intro n
  have h := form_ge_fermionicEnergy R Z (f n) (hf n).1
  rw [← norm_schwartzIncl_sq, (hf n).2, one_pow, mul_one] at h
  have hpot : (inner ℂ (x n) (y n)).re = potForm Q.potential (f n) :=
    (molecularPotential_expectation R Z _).trans (integral_congr_ae
      ((schwartzIncl_coe_ae (f n)).mono fun z he => by simp [Q, x, he]))
  change _ ≤ kinForm (f n) + (inner ℂ (x n) (y n)).re
  rw [hpot]; exact h

end QM.Schrodinger.HVZ
