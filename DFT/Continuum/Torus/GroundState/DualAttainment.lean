/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.LocalTrials
import ForMathlib.Analysis.Convex.DualAttainment

/-!
# Dual attainment for the many-particle ground-state energy on the ring

## Main results

* `ring_dual_attainment` gives a mean-zero maximizing potential at each strictly positive
  periodic H¹ density of the correct mass, for a kinetically bounded positive interaction.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState

/-- A nonnegative Hermitian interaction on the full antisymmetric periodic form domain,
with relative kinetic form bound strictly less than one. -/
structure RingInteraction (n : ℕ) (spin : ℕ := 1) where
  form : fermionDomain (n + 1) spin →ₛₗ[starRingEnd ℂ] fermionDomain (n + 1) spin →ₗ[ℂ] ℂ
  hermitian : form.IsSymm
  nonnegative : ∀ u, 0 ≤ (form u u).re
  bound : ∃ a b : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 ≤ b ∧ ∀ u : fermionDomain (n + 1) spin,
    (form u u).re ≤ a * spinorKinetic u.val u.prop.1 + b * ∑ s, ‖u.val s‖ ^ 2

variable {n spin : ℕ}

/-- The internal energy of a normalized state, with kinetic convention `-∑ⱼ ∂ⱼ²`. -/
def internalEnergy (W : RingInteraction n spin) (u : UnitFermion n spin) : ℝ :=
  stateKinetic u + (W.form u.val u.val).re

/-- Variational energy in an external periodic distributional potential. -/
def ringGroundEnergy (W : RingInteraction n spin) (v : RingDual) : ℝ :=
  ⨅ u : UnitFermion n spin, internalEnergy W u + v (stateDensity u)

private lemma energy_bdd (W : RingInteraction n spin) (v : RingDual) :
    BddBelow (range fun u : UnitFermion n spin => internalEnergy W u + v (stateDensity u)) := by
  obtain ⟨C, _, hC⟩ := many_particle_form_bound v (ε := 1) one_pos
  refine ⟨-(C * (n + 1 : ℕ)), ?_⟩
  rintro _ ⟨u, rfl⟩
  have hh := hC n _ u.val.val u.val.prop.1
  rw [u.prop, mul_one, one_mul] at hh
  change |v (stateDensity u)| ≤ stateKinetic u + _ at hh
  unfold internalEnergy
  linarith [(abs_le.mp hh).1, W.nonnegative u.val]

lemma ringGroundEnergy_le (W : RingInteraction n spin) (v : RingDual) (u : UnitFermion n spin) :
    ringGroundEnergy W v ≤ internalEnergy W u + v (stateDensity u) :=
  ciInf_le (energy_bdd W v) u

/-- Subtracting the integral times the constant one projects onto the mass-zero variations. -/
private def massProjection : periodicSpace →L[ℝ] ringIntegral.ker :=
  (ContinuousLinearMap.id ℝ periodicSpace - ringIntegral.smulRight ringOne).codRestrict
    ringIntegral.ker (fun x => by
      change ringIntegral (x - ringIntegral x • ringOne) = 0
      simp [ringIntegral_one])

private lemma projection_zero_mass (x : ringIntegral.ker) : massProjection x.val = x := by
  apply Subtype.ext
  change x.val - ringIntegral x.val • ringOne = x.val
  simp [show ringIntegral x.val = 0 from x.prop]

private lemma projection_one : massProjection ringOne = 0 := by
  apply Subtype.ext
  change ringOne - ringIntegral ringOne • ringOne = 0
  simp [ringIntegral_one]

/-- Dual attainment for an ensemble search of fixed mass with bounded-cost local trials. -/
theorem ring_dual_of_local_trials {ι : Type*} (ρ : periodicSpace)
    (cost : ι → ℝ) (density : ι → periodicSpace)
    (mass : ∀ u, ringIntegral (density u) = ringIntegral ρ)
    (bdd : ∀ w : RingDual, BddBelow (range fun u => cost u + w (density u)))
    {r M : ℝ} (hr : 0 < r) (trial : ∀ x : ringIntegral.ker, ‖x‖ ≤ r →
      ∃ u, density u = ρ + x.val ∧ cost u ≤ M) :
    ∃ v : RingDual, v ringOne = 0 ∧ ∀ w : RingDual,
      (⨅ u, cost u + w (density u)) ≤ (⨅ u, cost u + v (density u)) + (w - v) ρ := by
  let d (u : ι) : ringIntegral.ker :=
    ⟨density u - ρ, by change ringIntegral (_ - _) = 0; rw [map_sub, mass, sub_self]⟩
  have localCost (x : ringIntegral.ker) (hx : ‖x‖ ≤ r) : ∃ u, d u = x ∧ cost u ≤ M := by
    obtain ⟨u, h, hM⟩ := trial x hx
    exact ⟨u, Subtype.ext (by change density u - ρ = x.val; rw [h]; abel), hM⟩
  obtain ⟨u₀, _, _⟩ := localCost 0 (by simpa using hr.le)
  let : Nonempty ι := ⟨u₀⟩
  have eval (w : RingDual) (u : ι) :
      w ((d u).val) = w (density u) - w ρ := w.map_sub _ _
  have extEval (p : StrongDual ℝ ringIntegral.ker) (u : ι) :
      p (d u) = (p.comp massProjection) (density u) - (p.comp massProjection) ρ := by
    rw [← eval, ContinuousLinearMap.comp_apply, projection_zero_mass]
  have bounded (p : StrongDual ℝ ringIntegral.ker) :
      BddBelow (range fun u => cost u + p (d u)) := by
    obtain ⟨k, hk⟩ := bdd (p.comp massProjection)
    refine ⟨k - (p.comp massProjection) ρ, ?_⟩
    rintro _ ⟨u, rfl⟩
    change _ ≤ cost u + p (d u)
    rw [extEval p u]
    have he : k ≤ cost u + (p.comp massProjection) (density u) :=
      hk (mem_range_self u)
    linarith
  obtain ⟨p, hp⟩ := @exists_max_dual_iInf ringIntegral.ker ι
    inferInstance (Submodule.normedSpace ringIntegral.ker) ⟨u₀⟩
    cost d bounded r M hr localCost
  have shift (q : StrongDual ℝ ringIntegral.ker) (w : RingDual)
      (hq : ∀ u, q (d u) = w (density u) - w ρ) :
      (⨅ u, cost u + q (d u)) = (⨅ u, cost u + w (density u)) - w ρ := by
    apply le_antisymm
    · apply le_sub_iff_add_le.mpr
      apply le_ciInf
      intro u
      have h := ciInf_le (bounded q) u
      rw [hq] at h
      linarith
    · apply le_ciInf
      intro u
      have h : (⨅ u, cost u + w (density u)) ≤ _ := ciInf_le (bdd w) u
      rw [hq]
      linarith
  let v := p.comp massProjection
  refine ⟨v, by simp [v, projection_one], fun w => ?_⟩
  have hh := hp (w.comp ringIntegral.ker.subtypeL)
  rw [shift _ w (eval w), shift _ v (extEval p)] at hh
  change _ ≤ _ + (w ρ - v ρ)
  linarith

/-- The supergradient inequality for the actual variational energy. The maximizing
potential has zero pairing with one, fixing its additive constant. -/
theorem ring_dual_attainment (W : RingInteraction n spin) (ρ : periodicSpace)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t) (hm : ringIntegral ρ = (n + 1 : ℕ)) :
    ∃ v : RingDual, v ringOne = 0 ∧ ∀ w : RingDual,
      ringGroundEnergy W w ≤ ringGroundEnergy W v + (w - v) ρ := by
  obtain ⟨r, hr, K, hK⟩ := local_fermion_trials n ρ hpos hm spin
  obtain ⟨a, b, ha, _, _, hW⟩ := W.bound
  apply ring_dual_of_local_trials ρ (internalEnergy W) stateDensity
    (fun u => (state_mass u).trans hm.symm) (energy_bdd W) (M := (1 + a) * K + b) hr
  intro x hx
  obtain ⟨u, hd, hk⟩ := hK x.val x.prop hx
  refine ⟨u, hd, ?_⟩
  have h := hW u.val
  rw [u.prop, mul_one] at h
  change _ ≤ a * stateKinetic u + b at h
  unfold internalEnergy
  linarith [mul_le_mul_of_nonneg_left hk ha]

/-- The Lieb dual objective has a greatest value on the entire periodic dual. -/
theorem ring_lieb_maximum (W : RingInteraction n spin) (ρ : periodicSpace)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t) (hm : ringIntegral ρ = (n + 1 : ℕ)) :
    ∃ v : RingDual, v ringOne = 0 ∧ IsGreatest
      (range fun w : RingDual => ringGroundEnergy W w - w ρ) (ringGroundEnergy W v - v ρ) := by
  obtain ⟨v, h0, h⟩ := ring_dual_attainment W ρ hpos hm
  refine ⟨v, h0, mem_range_self v, ?_⟩
  rintro _ ⟨w, rfl⟩
  have hw := h w
  change _ ≤ _ + (w ρ - v ρ) at hw
  linarith

end DFT.Continuum.Torus.GroundState
