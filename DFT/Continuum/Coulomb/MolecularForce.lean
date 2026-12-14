/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.MolecularVariation
import QM.Schrodinger.Perturbation.Ground

/-!
# Hellmann–Feynman forces for bound fermionic molecules

## Main results

* `fermionicEnergy_derivative` differentiates the electronic ground energy at a simple
  bound level without choosing an eigenvector branch.
* `molecular_force` gives the force on each nucleus, including the other nuclei.
-/

open Filter Topology MeasureTheory QM.Schrodinger.Kato QM.Schrodinger.HVZ
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.Essential

namespace DFT.Continuum.Coulomb

variable {K : ℕ} (R : Fin K → R3) (Z : Fin K → ℝ)

private lemma repulsion_pair (hR : Function.Injective R) (k j : Fin K) :
    ∃ D : (Fin K → R3) →L[ℝ] ℝ, HasFDerivAt
      (fun S : Fin K → R3 => if k < j then Z k * Z j / ‖S k - S j‖ else 0) D R ∧
      ∀ h, D h = if k < j then
        -inner ℝ ((Z k * Z j / ‖R k - R j‖ ^ 3) • (R k - R j)) (h k - h j) else 0 := by
  by_cases hk : k < j
  · have hn := (sub_ne_zero.mpr (hR.ne hk.ne)).symm
    have hd := (hasFDerivAt_coulombKernel hn (Z k * Z j)).comp R
      ((hasFDerivAt_apply (𝕜 := ℝ) k R).sub (hasFDerivAt_apply j R))
    simp only [Function.comp_def, Pi.sub_apply, zero_sub, norm_neg, mul_comm _ (Z k * Z j)] at hd
    simp only [hk, ite_true, div_eq_mul_inv]
    exact ⟨_, hd, fun h => by
      simp [div_eq_mul_inv, real_inner_smul_left, inner_sub_left, inner_sub_right]
      ring⟩
  · exact ⟨0, by simpa [hk] using (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) R), by simp [hk]⟩

/-- Derivative of the nuclear repulsion with each pair counted once. -/
lemma repulsion_derivative (hR : Function.Injective R) :
    ∃ D : (Fin K → R3) →L[ℝ] ℝ, HasFDerivAt
      (fun S : Fin K → R3 => ∑ k, ∑ j, if k < j then Z k * Z j / ‖S k - S j‖ else 0) D R ∧
      ∀ h, D h = -∑ k, inner ℝ
        (∑ j, if k ≠ j then (Z k * Z j / ‖R k - R j‖ ^ 3) • (R k - R j) else 0) (h k) := by
  choose D hd he using repulsion_pair R Z hR
  refine ⟨_, HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun j _ => hd k j, fun h => ?_⟩
  let f (k j : Fin K) := inner ℝ ((Z k * Z j / ‖R k - R j‖ ^ 3) • (R k - R j)) (h k)
  have pair (k j : Fin K) : D k j h =
      (if k < j then -f k j else 0) + (if k < j then -f j k else 0) := by
    rw [he]
    split
    · unfold f
      rw [inner_sub_right, norm_sub_rev (R j), mul_comm (Z j),
        ← neg_sub (R k) (R j), smul_neg, inner_neg_left]
      ring
    · simp
  simp only [sum_apply, pair, Finset.sum_add_distrib, sum_inner]
  rw [Finset.sum_comm (f := fun k j => if k < j then -f j k else 0), ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · simp [hlt, hlt.ne, hlt.not_gt, f]
  · simp
  · simp [hgt, hgt.ne', hgt.not_gt, f]

/-- The derivative of the attraction at fixed density is the negative electronic force. -/
lemma attraction_derivative {ρ : R3 → ℝ} {B : ℝ} (h : CoulombMoment ρ B) :
    ∃ D : (Fin K → R3) →L[ℝ] ℝ, HasFDerivAt (attraction ρ Z) D R ∧
      ∀ v, D v = -∑ k, inner ℝ
        (Z k • (∫ r, (ρ r / ‖r - R k‖ ^ 3) • (r - R k))) (v k) := by
  have hd (k) := ((hasFDerivAt_coulombIntegral h (R k)).comp R
    (hasFDerivAt_apply (𝕜 := ℝ) k R)).const_mul (-Z k)
  refine ⟨_, HasFDerivAt.fun_sum fun k _ => hd k, fun v => ?_⟩
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul,
    neg_mul, Finset.sum_neg_distrib]

private lemma derivative_of_quadratic {E V : (Fin K → R3) → ℝ}
    {D : (Fin K → R3) →L[ℝ] ℝ} (hV : HasFDerivAt V D R) (M : ℝ)
    (h : ∀ᶠ S in 𝓝 R, |E S - E R - (V S - V R)| ≤ M * ‖S - R‖ ^ 2) :
    HasFDerivAt E D R := by
  have lim : Tendsto (fun S => M * ‖S - R‖) (𝓝 R) (𝓝 0) := by
    simpa using ((continuous_id.tendsto R).sub_const R).norm.const_mul M
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [h, lim.eventually (gt_mem_nhds (half_pos hε)),
    (hasFDerivAt_iff_isLittleO.mp hV).def (half_pos hε)] with S hS hM hd
  calc
    _ = ‖(E S - E R - (V S - V R)) + (V S - V R - D (S - R))‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ ε * ‖S - R‖ := by
      rw [Real.norm_eq_abs]
      linarith only [hS, hd, mul_le_mul_of_nonneg_right hM.le (norm_nonneg (S - R))]

private lemma eigen_expectation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y : H} {e : ℝ} (hx : ‖x‖ = 1) (he : y = (e : ℂ) • x) :
    (inner ℂ x y).re = e := by
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
  norm_num

variable (n : ℕ) (u : (fermionicHamiltonian R Z (n + 1)).domain)
  (hZ : (n : ℝ) < ∑ k, Z k) (hu : ‖u.val‖ = 1)
  (he : fermionicHamiltonian R Z (n + 1) u = (fermionicEnergy R Z (n + 1) : ℂ) • u.val)
  (hs : ∀ v : (fermionicHamiltonian R Z (n + 1)).domain,
    fermionicHamiltonian R Z (n + 1) v = (fermionicEnergy R Z (n + 1) : ℂ) • v.val →
      ∃ c : ℂ, v.val = c • u.val)

include hZ hu he hs

private lemma relaxation_estimate :
    ∃ M : ℝ, ∀ᶠ S in 𝓝 R, |fermionicEnergy S Z (n + 1) - fermionicEnergy R Z (n + 1) -
      (attraction (oneDensity u.val.val) Z S - attraction (oneDensity u.val.val) Z R)| ≤
        M * ‖S - R‖ ^ 2 := by
  have hA := isSelfAdjoint_fermionicHamiltonian R Z (n + 1)
  have out : fermionicEnergy R Z (n + 1) ∉ essSpectrum hA :=
    fun h => (fermionic_zhislin R Z n hZ).not_ge (fermionic_essSpectrum_subset_Ici R Z n h)
  obtain ⟨δ, hδ, hg⟩ := LinearPMap.exists_ground_form_gap hA u hu
    (fermionicEnergy_mul_le R Z) out hs
  obtain ⟨C, hC, hform⟩ := molecular_variation_bound R Z (n + 1)
  let L := 4 * (1 + δ⁻¹)
  have lim : Tendsto (fun S => L * (C * ‖S - R‖)) (𝓝 R) (𝓝 0) := by
    simpa using (((continuous_id.tendsto R).sub_const R).norm.const_mul C).const_mul L
  refine ⟨2 * L * C ^ 2, ?_⟩
  filter_upwards [lim.eventually (gt_mem_nhds one_pos)] with S hS
  by_cases h : S = R
  · simp [h]
  let D := molecularVariation R S Z (N := n + 1)
  rw [← molecularVariation_eq R S Z u]
  have low := fermionicEnergy_mul_le S Z (changeGeometry R S Z u)
  have up : fermionicEnergy S Z (n + 1) ≤ fermionicEnergy R Z (n + 1) +
      (inner ℂ u.val (D u)).re := by
    rw [changeGeometry_val, hu, one_pow, mul_one] at low
    unfold D
    rw [molecularVariation_apply, inner_sub_right, Complex.sub_re, eigen_expectation hu he]
    linarith
  obtain ⟨w, hw, hwe⟩ := fermionic_molecule_ground_state S Z n hZ
  let v := changeGeometry S R Z w
  have hvn : ‖v.val‖ = 1 := (congrArg norm (changeGeometry_val S R Z w)).trans hw
  have lo := LinearPMap.ground_form_perturbation (LinearPMap.IsSelfAdjoint.isSymmetric hA)
    u hu he hδ hg D (mul_pos hC (norm_sub_pos_iff.mpr h)) hS.le (hform S) v hvn
  have hv : (inner ℂ v.val (D v)).re = fermionicEnergy S Z (n + 1) -
      (inner ℂ v.val (fermionicHamiltonian R Z (n + 1) v)).re := by
    have back : changeGeometry R S Z v = w := Subtype.ext
      ((changeGeometry_val R S Z v).trans (changeGeometry_val S R Z w))
    unfold D
    rw [molecularVariation_apply, back, inner_sub_right, Complex.sub_re, show v.val = w.val from
      changeGeometry_val S R Z w, eigen_expectation hw hwe]
  rw [hv] at lo
  change |_ - (inner ℂ u.val (D u)).re| ≤ _
  rw [abs_le]
  have hL : 0 < L := by unfold L; positivity
  constructor
  · unfold L
    linarith only [lo]
  · linarith only [up, show 0 ≤ 2 * L * C ^ 2 * ‖S - R‖ ^ 2 by positivity]

/-- The derivative of the electronic energy is obtained by holding the
ground-state density fixed in the nuclear attraction term. -/
theorem fermionicEnergy_derivative :
    ∃ D : (Fin K → R3) →L[ℝ] ℝ, HasFDerivAt (fun S => fermionicEnergy S Z (n + 1)) D R ∧
      ∀ h, D h = -∑ k, inner ℝ
        (Z k • (∫ r, (oneDensity u.val.val r / ‖r - R k‖ ^ 3) • (r - R k))) (h k) := by
  obtain ⟨B, hB⟩ := operatorDensity_moment R Z u
  obtain ⟨D, hd, heq⟩ := attraction_derivative R Z hB
  obtain ⟨M, hM⟩ := relaxation_estimate R Z n u hZ hu he hs
  exact ⟨D, derivative_of_quadratic R hd M hM, heq⟩

/-- At a simple bound ground energy and distinct nuclei, the total energy
is Fréchet differentiable. Its negative gradient is the sum of the forces
from the electronic number density and the other nuclei. -/
theorem molecular_force (hR : Function.Injective R) :
    ∃ D : (Fin K → R3) →L[ℝ] ℝ,
      HasFDerivAt (fun S : Fin K → R3 => fermionicEnergy S Z (n + 1) +
        ∑ k, ∑ j, if k < j then Z k * Z j / ‖S k - S j‖ else 0) D R ∧
      ∀ h, D h = -∑ k, inner ℝ
        (Z k • (∫ r, (oneDensity u.val.val r / ‖r - R k‖ ^ 3) • (r - R k)) +
          ∑ j, if k ≠ j then (Z k * Z j / ‖R k - R j‖ ^ 3) • (R k - R j) else 0)
        (h k) := by
  obtain ⟨D, hd, hD⟩ := fermionicEnergy_derivative R Z n u hZ hu he hs
  obtain ⟨P, hp, hP⟩ := repulsion_derivative R Z hR
  refine ⟨D + P, hd.add hp, fun h => ?_⟩
  simp only [add_apply, hD, hP, inner_add_left, Finset.sum_add_distrib,
    neg_add]

end DFT.Continuum.Coulomb
