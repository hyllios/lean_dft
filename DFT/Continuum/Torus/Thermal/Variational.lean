/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.FormEnsemble

/-!
# Thermal variational energy and dual attainment on the ring

## Main results

* `ensemble_free_energy_bdd` bounds the Helmholtz functional below on all
  orthonormal ensembles of finite mean kinetic energy.
* `thermal_dual_attainment` gives a maximizing potential for the variational
  free energy at every strictly positive periodic H¹ density of mass N.
* `potential_scalar_iff` characterizes the additive gauge by its action on pure states.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal

open Set Real ForMathlib SturmLiouville
open DFT.Continuum.Line.GroundState DFT.Continuum.Torus.GroundState

variable {n : ℕ}

def ensembleFreeEnergy (W : RingInteraction n) (β : ℝ) (Γ : FormEnsemble n) : ℝ :=
  Γ.internal W - Γ.entropy / β

/-- Infimum of energy minus temperature times entropy over all finite-kinetic ensembles. -/
def variationalFreeEnergy (W : RingInteraction n) (β : ℝ) (v : RingDual) : ℝ :=
  ⨅ Γ : FormEnsemble n, ensembleFreeEnergy W β Γ + v Γ.density

theorem ensemble_free_energy_bdd (W : RingInteraction n) (v : RingDual) {β : ℝ} (hβ : 0 < β) :
    BddBelow (range fun Γ : FormEnsemble n => ensembleFreeEnergy W β Γ + v Γ.density) := by
  obtain ⟨C, _, bound⟩ := canonical_family_heat_summable W v (η := 1/2) (by norm_num) (by norm_num)
  let B := exp (β * C) * (2 * QM.ManyBody.Torus.Ring.freeHeatTrace (β * (1/2))) ^ (n + 1)
  refine ⟨-log B / β, ?_⟩
  rintro _ ⟨Γ, rfl⟩
  have H := (Γ.entropy_bound W v hβ).2.1
  obtain ⟨hs, hle⟩ := bound β hβ Γ.u Γ.orthogonal
  have hi : Nonempty Γ.Index := by
    by_contra! h
    have := Γ.mass.tsum_eq
    simp at this
  have hpos := (exp_pos _).trans_le (hs.le_tsum (Classical.arbitrary Γ.Index)
    (fun _ _ => exp_nonneg _))
  have hl := log_le_log hpos hle
  unfold ensembleFreeEnergy
  apply (div_le_iff₀ hβ).mpr
  field_simp [hβ.ne'] at ⊢
  dsimp [B]
  nlinarith

theorem thermal_local_trials (W : RingInteraction n) (β : ℝ)
    (ρ : periodicSpace) (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t)
    (hm : ringIntegral ρ = (n + 1 : ℕ)) :
    ∃ r > 0, ∃ M : ℝ, ∀ h : periodicSpace, ringIntegral h = 0 → ‖h‖ ≤ r →
      ∃ Γ : FormEnsemble n, Γ.density = ρ + h ∧ ensembleFreeEnergy W β Γ ≤ M := by
  obtain ⟨r, hr, K, hK⟩ := local_fermion_trials n ρ hpos hm 1
  obtain ⟨a, b, ha, _, _, hW⟩ := W.bound
  refine ⟨r, hr, (1 + a) * K + b, fun x hx hb => ?_⟩
  obtain ⟨u, hd, hk⟩ := hK x hx hb
  refine ⟨FormEnsemble.pure u, by simpa using hd, ?_⟩
  simp only [ensembleFreeEnergy, FormEnsemble.pure_internal, FormEnsemble.pure_entropy,
    zero_div, sub_zero, internalEnergy]
  have h := hW u.val
  rw [u.prop, mul_one] at h
  change _ ≤ a * stateKinetic u + b at h
  linarith [mul_le_mul_of_nonneg_left hk ha]

theorem thermal_dual_attainment (W : RingInteraction n) {β : ℝ} (hβ : 0 < β)
    (ρ : periodicSpace) (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t)
    (hm : ringIntegral ρ = (n + 1 : ℕ)) :
    ∃ v : RingDual, v ringOne = 0 ∧ IsGreatest
      (range fun w : RingDual => variationalFreeEnergy W β w - w ρ)
      (variationalFreeEnergy W β v - v ρ) := by
  obtain ⟨r, hr, M, trial⟩ := thermal_local_trials W β ρ hpos hm
  obtain ⟨v, h0, hv⟩ := ring_dual_of_local_trials ρ (ensembleFreeEnergy W β)
    FormEnsemble.density (fun Γ => Γ.density_mass.trans hm.symm)
    (fun w => ensemble_free_energy_bdd W w hβ) (M := M) hr (fun x => trial x.val x.prop)
  refine ⟨v, h0, mem_range_self v, ?_⟩
  rintro _ ⟨w, rfl⟩
  have h := hv w
  change variationalFreeEnergy W β w ≤ variationalFreeEnergy W β v + (w ρ - v ρ) at h
  linarith

/-- A potential is scalar on the normalized form domain precisely when it is a
constant distribution. Local density realization detects even singular potentials. -/
theorem potential_scalar_iff (n : ℕ) (D : RingDual) :
    (∃ k : ℝ, ∀ u : UnitFermion n, D (stateDensity u) = k) ↔
      ∃ c : ℝ, D = c • ringIntegral := by
  constructor
  · rintro ⟨k, hk⟩
    let N : ℝ := (n + 1 : ℕ)
    let ρ := N • ringOne
    have hm : ringIntegral ρ = N := by simp [ρ, ringIntegral_one]
    obtain ⟨r, hr, _, trial⟩ := local_fermion_trials n ρ (by
      intro t ht
      change 0 < fnE (N • ringOne.val) t
      rw [fnE_smul' _ _ ht, show fnE ringOne.val t = 1 from periodicRep_eval _ _ ht]
      dsimp [N]
      positivity) hm 1
    obtain ⟨u, hu, _⟩ := trial 0 (by simp) (by simpa using hr.le)
    have hρ := hk u
    rw [hu, add_zero] at hρ
    have ann (h : periodicSpace) (hh : ringIntegral h = 0) : D h = 0 := by
      let t := r / (‖h‖ + 1)
      have ht : 0 < t := div_pos hr (by positivity)
      obtain ⟨z, hz, _⟩ := trial (t • h) (by simp [hh]) (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        have eq : t * (‖h‖ + 1) = r := div_mul_cancel₀ _ (by positivity)
        linarith)
      have H := hk z
      rw [hz, map_add, hρ, map_smul, smul_eq_mul] at H
      exact (mul_eq_zero.mp (show t * D h = 0 by linarith)).resolve_left ht.ne'
    refine ⟨D ringOne, ?_⟩
    ext x
    have H := ann (x - ringIntegral x • ringOne) (by simp [ringIntegral_one])
    simp only [map_sub, map_smul, smul_eq_mul] at H
    change D x = D ringOne * ringIntegral x
    linarith [mul_comm (ringIntegral x) (D ringOne)]
  · rintro ⟨c, rfl⟩
    exact ⟨c * (n + 1 : ℕ), fun u => by simp [state_mass]⟩

end DFT.Continuum.Torus.Thermal
