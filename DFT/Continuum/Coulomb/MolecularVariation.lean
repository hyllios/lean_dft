/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.GroundDensity
import DFT.Continuum.Coulomb.CoulombField

/-!
# Form bounds for moving molecular nuclei

## Main results

* `coulombMoment_oneDensity` controls the inverse-square moment uniformly in the centre.
* `molecular_variation_bound` bounds the difference of two molecular expectations by the
  displacement times the shifted form at the original geometry.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger QM.Schrodinger.Kato QM.Schrodinger.HVZ MeasureTheory
open SchwartzMap Filter Topology Constants
open scoped ENNReal

namespace DFT.Continuum.Coulomb

variable {N K : ℕ}

private lemma nucleus_hardy {u : SpaceDHilbertSpace (N * 3)}
    (hu : u ∈ SobolevSubmodule (N * 3) 1) (i : Fin N) (a : R3) :
    ‖SpaceDHilbertSpace.mk ((nucleusTerm i a 1).memHS_smul_of_memH1 hu)‖ ^ 2 ≤
      8 * formKinetic hu := by
  let t := nucleusTerm i a 1
  let Q := molecule N (K := 0) Fin.elim0 Fin.elim0
  have hk : t.kappa Q = 8 := by
    simp only [CoulombTerm.kappa, t, nucleusTerm,
      Finset.card_image_of_injective _ (idx_injective i),
      Q, molecule_m, Finset.card_univ, Fintype.card_fin]
    field_simp [ℏ_ne_zero]
    norm_num
  obtain ⟨g, _, hg, hx⟩ := exists_formSmooth_tendsto hu
  let f n := formSmooth (g n)
  have hd j : Tendsto (fun n => schwartzIncl volume (dB j (f n))) atTop
      (𝓝 (formDerivative hu j)) := by
    obtain ⟨v, hv, hl⟩ := smooth_derivatives hg hx j
    rwa [hv.unique (exists_formDerivative hu j).choose_spec] at hl
  have lim : Tendsto (fun n => kinForm (f n)) atTop (𝓝 (formKinetic hu)) := by
    simp only [kinForm, ← norm_schwartzIncl_sq]
    exact (tendsto_finsetSum _ fun j _ => (hd j).norm.pow 2).const_mul _
  have bound (n) : ‖SpaceDHilbertSpace.mk (t.memHS_smul (f n))‖ ^ 2 ≤ 8 * kinForm (f n) := by
    have h := t.norm_sq_le Q (f n)
    rw [hk, Q.re_inner_kineticOperator, show Q.m = _ from molecule_m ..] at h
    simp only [kinForm, ← norm_schwartzIncl_sq, dB]
    convert h using 3
    field_simp [ℏ_ne_zero]
  have hnn : 0 ≤ 8 * formKinetic hu := by unfold formKinetic; positivity
  apply (Real.le_sqrt (norm_nonneg _) hnn).mp
  apply le_of_forall_pos_le_add
  intro ε hε
  let C := Real.sqrt (8 * formKinetic hu) + ε
  have hC : 0 ≤ C := by unfold C; positivity
  have ev := ((lim.const_mul (8 : ℝ)).sqrt).eventually
    (gt_mem_nhds (show Real.sqrt (8 * formKinetic hu) < C from lt_add_of_pos_right _ hε))
  obtain ⟨s, hs, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  let m := Complex.ofReal ∘ t.toFun
  have hm : AEStronglyMeasurable m volume :=
    (Complex.measurable_ofReal.comp t.measurable_toFun).aestronglyMeasurable
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  erw [ofReal_norm, Lp.eNorm_toLp (t.memHS_smul_of_memH1 hu)]
  apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop (α := ℕ))
    (f := fun n => m • ⇑(schwartzIncl volume (f (s n)))) _
    (fun n => (t.memHS_smul _).aestronglyMeasurable) (hm.smul (Lp.aestronglyMeasurable u))
  · filter_upwards [hlim] with x hx'
    exact hx'.const_mul (m x)
  · filter_upwards [hs.tendsto_atTop.eventually ev] with n hn
    rw [← Lp.eNorm_toLp (t.memHS_smul (f (s n))), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((Real.le_sqrt_of_sq_le (bound _)).trans hn.le)

/-- The density of every form-domain state has a uniform inverse-square moment.
In atomic units the bound is eight times the kinetic energy per summand. -/
theorem coulombMoment_oneDensity {u : SpaceDHilbertSpace (N * 3)}
    (hu : u ∈ SobolevSubmodule (N * 3) 1) :
    CoulombMoment (oneDensity u) (N * (8 * formKinetic hu)) := by
  have pair (a : R3) := oneDensity_pairing_of_integrable (ψt := u)
    (g := fun r => (‖r - a‖⁻¹) ^ 2) (fun i => by
      have hh := (memHS_iff.mp ((nucleusTerm i a 1).memHS_smul_of_memH1 hu)).2
      simpa [nucleusTerm_toFun, norm_mul, mul_pow] using hh)
  refine ⟨fun r => Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _, ?_,
    fun a => (pair a).1, fun a => ?_⟩
  · have hh := oneDensity_pairing_of_integrable (ψt := u) (g := fun _ => 1)
      (fun _ => by simpa using (memHS_iff.mp (Lp.memLp u)).2)
    simpa using hh.1
  · unfold squareWeight
    rw [(pair a).2]
    calc
      _ ≤ ∑ _i : Fin N, 8 * formKinetic hu := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hh := nucleus_hardy hu i a
        rw [norm_mk_sq] at hh
        simpa [nucleusTerm_toFun, norm_mul, mul_pow] using hh
      _ = _ := by simp

variable (R S : Fin K → R3) (Z : Fin K → ℝ)

/-- The electron–nucleus energy as a sum of single-centre density integrals. -/
noncomputable def attraction (ρ : R3 → ℝ) (Z : Fin K → ℝ) (R : Fin K → R3) : ℝ :=
  ∑ k, -Z k * ∫ r, ‖r - R k‖⁻¹ * ρ r

/-- The uniform inverse-square moment controls changes of the attraction. -/
lemma attraction_bound {ρ : R3 → ℝ} {B : ℝ} (h : CoulombMoment ρ B) (hB : 0 ≤ B) :
    |attraction ρ Z S - attraction ρ Z R| ≤ (∑ k, |Z k|) * ‖S - R‖ * (B + B) := by
  unfold attraction
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub, abs_mul, abs_neg, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (h.variation (R k) (S k)).trans
    (mul_le_mul_of_nonneg_right (norm_le_pi_norm (S - R) k) (by positivity))

/-- Split the potential form into nuclear attraction and pair repulsion on H¹. -/
lemma potential_split {u : SpaceDHilbertSpace (N * 3)}
    (hu : u ∈ SobolevSubmodule (N * 3) 1) :
    (∫ x, (molecule N R Z).potential x * ‖u x‖ ^ 2) =
      attraction (oneDensity u) Z R + ∫ x, MolecularTrial.repulsion x * ‖u x‖ ^ 2 := by
  obtain ⟨hn, _, he⟩ := nuclear_density_pairing R Z hu Filter.EventuallyEq.rfl
  have hr : Integrable fun x => MolecularTrial.repulsion x * ‖u x‖ ^ 2 := by
    simpa [molecule, molecularPotential, MolecularTrial.repulsion] using
      molecularPotential_integrable (K := 0) Fin.elim0 Fin.elim0 hu
  change (∫ x, ((∑ i, nuclearPotential R Z (pos i x)) + MolecularTrial.repulsion x) * _) = _
  simp_rw [add_mul]
  rw [integral_add hn hr, he]
  congr 1
  unfold nuclearPotential attraction
  simp_rw [Finset.sum_mul, div_eq_mul_inv, mul_assoc]
  rw [integral_finsetSum _ (fun k _ =>
    ((coulombMoment_oneDensity hu).kernel (R k)).const_mul (-Z k))]
  simp_rw [integral_const_mul]

-- The variational bound at doubled charges controls the kinetic
-- energy because the remaining pair interaction is nonnegative.
private lemma kinetic_bound {u : SpaceDHilbertSpace (N * 3)}
    (hu : u ∈ SobolevSubmodule (N * 3) 1) :
    formKinetic hu ≤
      2 * (formKinetic hu + ∫ x, (molecule N R Z).potential x * ‖u x‖ ^ 2) -
      molEnergy N R (fun k => 2 * Z k) * ‖u‖ ^ 2 := by
  have low := molEnergy_mul_norm_sq_le_form R (fun k => 2 * Z k) hu
  have eqn : attraction (oneDensity u) (fun k => 2 * Z k) R =
      2 * attraction (oneDensity u) Z R := by
    unfold attraction
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [potential_split _ _ hu, eqn] at low
  rw [potential_split _ _ hu]
  have hr : 0 ≤ ∫ x, MolecularTrial.repulsion x * ‖u x‖ ^ 2 := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (sq_nonneg _)
  linarith

private lemma mem_two (x : (fermionicHamiltonian R Z N).domain) :
    x.val.val ∈ SobolevSubmodule (N * 3) 2 := by
  have hx : x.val.val ∈ (molecule N R Z).hamiltonianOperator.closure.domain := x.property
  rwa [molecularHamiltonian_closure_domain _ (molecule_potential_eq R Z N)] at hx

/-- Identify the operator domains at different nuclear geometries by the identity on H². -/
noncomputable def changeGeometry :
    (fermionicHamiltonian R Z N).domain →ₗ[ℂ] (fermionicHamiltonian S Z N).domain :=
  Submodule.inclusion (by
    intro x hx
    change x.val ∈ (molecule N S Z).hamiltonianOperator.closure.domain
    rw [molecularHamiltonian_closure_domain _ (molecule_potential_eq S Z N)]
    exact mem_two R Z ⟨x, hx⟩)

/-- Difference of the Hamiltonians on the fixed operator domain at R. -/
noncomputable def molecularVariation :
    (fermionicHamiltonian R Z N).domain →ₗ[ℂ] FermionicSpace N :=
  (fermionicHamiltonian S Z N).toFun.comp (changeGeometry R S Z) -
    (fermionicHamiltonian R Z N).toFun

private lemma expectation_form (x : (fermionicHamiltonian R Z N).domain)
    (hu : x.val.val ∈ SobolevSubmodule (N * 3) 1) :
    (inner ℂ x.val (fermionicHamiltonian R Z N x)).re =
      formKinetic hu + ∫ y, (molecule N R Z).potential y * ‖x.val.val y‖ ^ 2 :=
  (molecular_form_eq_expectation R Z ⟨x.val.val, x.property⟩ hu).symm

theorem changeGeometry_val (x : (fermionicHamiltonian R Z N).domain) :
    (changeGeometry R S Z x).val = x.val :=
  Submodule.coe_inclusion _ x

theorem molecularVariation_apply (x : (fermionicHamiltonian R Z N).domain) :
    molecularVariation R S Z x = fermionicHamiltonian S Z N (changeGeometry R S Z x) -
      fermionicHamiltonian R Z N x := by
  rw [molecularVariation, LinearMap.sub_apply, LinearMap.comp_apply]
  rfl

private lemma expectation_change (x : (fermionicHamiltonian R Z N).domain)
    (y : (fermionicHamiltonian S Z N).domain) (h : y.val = x.val)
    (hu : x.val.val ∈ SobolevSubmodule (N * 3) 1) :
    (inner ℂ x.val (fermionicHamiltonian S Z N y)).re =
      formKinetic hu + ∫ z, (molecule N S Z).potential z * ‖x.val.val z‖ ^ 2 := by
  cases x with
  | mk x hx =>
    cases y with
    | mk y hy =>
      change y = x at h
      subst y
      exact expectation_form S Z ⟨x, hy⟩ hu

/-- Moving nuclei changes only the density pairing, including for unnormalized states. -/
theorem molecularVariation_eq (x : (fermionicHamiltonian R Z N).domain) :
    (inner ℂ x.val (molecularVariation R S Z x)).re =
      attraction (oneDensity x.val.val) Z S - attraction (oneDensity x.val.val) Z R := by
  have hu := SobolevSubmodule.antitone _ (by norm_num : (1 : ℝ) ≤ 2) (mem_two R Z x)
  rw [molecularVariation_apply, inner_sub_right, Complex.sub_re,
    expectation_change R S Z x _ (changeGeometry_val R S Z x) hu,
    expectation_form R Z x hu, potential_split S Z hu, potential_split R Z hu,
    add_sub_add_left_eq_sub, add_sub_add_right_eq_sub]

/-- The uniform Hardy bound for any state on the common operator domain. -/
theorem operatorDensity_moment (x : (fermionicHamiltonian R Z N).domain) :
    ∃ B, CoulombMoment (oneDensity x.val.val) B :=
  ⟨_, coulombMoment_oneDensity
    (SobolevSubmodule.antitone _ (by norm_num : (1 : ℝ) ≤ 2) (mem_two R Z x))⟩

/-- The change of the electronic form is relatively bounded with constant
proportional to the largest displacement of any nucleus. -/
theorem molecular_variation_bound (N : ℕ) :
    ∃ C > 0, ∀ S (x : (fermionicHamiltonian R Z N).domain),
      |(inner ℂ x.val (molecularVariation R S Z x)).re| ≤ C * ‖S - R‖ *
        ((inner ℂ x.val (fermionicHamiltonian R Z N x)).re -
          fermionicEnergy R Z N * ‖x.val‖ ^ 2 + ‖x.val‖ ^ 2) := by
  let e := fermionicEnergy R Z N
  let m := molEnergy N R (fun k => 2 * Z k)
  let L := 2 + |2 * e - m|
  let M := (∑ k, |Z k|) * (16 * N)
  have hM : 0 ≤ M := by unfold M; positivity
  have hL : 0 < L := by unfold L; positivity
  refine ⟨M * L + 1, by positivity, fun S x => ?_⟩
  have hu := SobolevSubmodule.antitone _ (by norm_num : (1 : ℝ) ≤ 2) (mem_two R Z x)
  let E := (inner ℂ x.val (fermionicHamiltonian R Z N x)).re
  let q := E - e * ‖x.val‖ ^ 2
  have hq : 0 ≤ q := sub_nonneg.mpr (fermionicEnergy_mul_le R Z x)
  have hk : formKinetic hu ≤ L * (q + ‖x.val‖ ^ 2) := by
    have hh := kinetic_bound R Z hu
    rw [← expectation_form R Z x hu] at hh
    change formKinetic hu ≤ 2 * E - m * ‖x.val‖ ^ 2 at hh
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self (2 * e - m)) (sq_nonneg ‖x.val‖)
    have h2 := mul_nonneg (abs_nonneg (2 * e - m)) hq
    unfold L
    unfold q at *
    linarith [sq_nonneg ‖x.val‖]
  rw [molecularVariation_eq]
  refine (attraction_bound R S Z (coulombMoment_oneDensity hu)
    (by unfold formKinetic; positivity)).trans ?_
  calc
    _ = M * ‖S - R‖ * formKinetic hu := by unfold M; ring
    _ ≤ M * ‖S - R‖ * (L * (q + ‖x.val‖ ^ 2)) := by gcongr
    _ ≤ (M * L + 1) * ‖S - R‖ * (q + ‖x.val‖ ^ 2) := by
      linarith [mul_nonneg (norm_nonneg (S - R)) (add_nonneg hq (sq_nonneg ‖x.val‖))]

end DFT.Continuum.Coulomb
