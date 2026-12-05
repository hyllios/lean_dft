/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.DifferenceQuotient
import QM.ManyBody.Torus.Ring.DensityIncrements

/-!
# Many-particle distributional potential energy on the unit ring

The spin index is any finite set. For spin one half take the functions from
the particle labels to `Fin 2`. Each particle coordinate contributes its own
marginal, including for states without exchange symmetry.

## Main results

* `periodic_hoffmann_ostenhof` bounds the kinetic energy of the square-root density.
* `many_particle_form_bound` bounds the dual pairing uniformly in particle number.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open MeasureTheory ForMathlib SturmLiouville Filter DFT.Continuum.Line.GroundState
open QM.ManyBody.Torus.Ring

variable {n : ℕ} {S : Type*} [Fintype S] (ψ : S → TorusL2 (Fin (n + 1)))
    (hψ : ∀ s, MemWs 1 (ψ s))

/-- The kinetic energy for the convention `-∑ⱼ ∂ⱼ²`, summed over spin configurations. -/
def spinorKinetic : ℝ :=
  ∑ j : Fin (n + 1), ∑ s, ‖((hψ s) (Pi.single j 1) (by simp)).choose‖ ^ 2

/-- The square root of the total physical density has a periodic Sobolev representative
with kinetic energy at most that of the many-body state. -/
theorem periodic_hoffmann_ostenhof :
    ∃ g : ℝ → ℝ, H1N g ∧ g 1 = g 0 ∧
      g =ᵐ[vol01] (fun t => √(totalDensity ψ (t : UnitAddCircle))) ∧
      kinM g ≤ spinorKinetic ψ hψ := by
  let v (j : Fin (n + 1)) (s : S) := ((hψ s) (Pi.single j 1) (by simp)).choose
  have hv (j : Fin (n + 1)) (s : S) : HasWeakDeriv j (ψ s) (v j s) :=
    (hasWeakDerivMulti_single _ _ _).mp (((hψ s) (Pi.single j 1) (by simp)).choose_spec)
  exact periodic_rep_of_increments (sqrt_totalDensity_mem ψ)
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun s _ => sq_nonneg ‖v j s‖)
    (sqrt_density_increments ψ v hv)

/-- The physical spin-summed density as a real periodic Sobolev test function. -/
def totalDensityRep : periodicSpace :=
  let h := periodic_hoffmann_ostenhof ψ hψ
  orbitalDensity (ofRealH1 h.choose_spec.1 h.choose_spec.2.1)

/-- The Sobolev test function agrees almost everywhere with the sum of the marginals. -/
theorem totalDensityRep_ae :
    fnE (totalDensityRep ψ hψ).val =ᵐ[vol01] fun t => totalDensity ψ (t : UnitAddCircle) := by
  let h := periodic_hoffmann_ostenhof ψ hψ
  filter_upwards [h.choose_spec.2.2.1, ae_restrict_mem measurableSet_Ioo] with t he ht
  rw [totalDensityRep, orbitalDensity_eval _ (Set.Ioo_subset_Icc_self ht)]
  change ‖(h.choose t : ℂ)‖ ^ 2 = _
  simp [he, Real.sq_sqrt (totalDensity_nonneg ψ _)]

/-- Infinitesimal form bound for the total spin-summed marginal. One constant works for
all particle numbers, all finite spin index sets and all states in the periodic form domain. -/
theorem many_particle_form_bound (V : RingDual) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (S : Type*) [Fintype S] (ψ : S → TorusL2 (Fin (n + 1)))
      (hψ : ∀ s, MemWs 1 (ψ s)), |V (totalDensityRep ψ hψ)| ≤
        ε * spinorKinetic ψ hψ + C * ((n + 1 : ℕ) * ∑ s, ‖ψ s‖ ^ 2) := by
  obtain ⟨C, hC, bound⟩ := periodic_dual_form_bound V hε
  refine ⟨C, hC, fun n S _ ψ hψ => ?_⟩
  let h := periodic_hoffmann_ostenhof ψ hψ
  let hf := ofRealH1 h.choose_spec.1 h.choose_spec.2.1
  have hk : (∫ x in (0 : ℝ)..1, ‖deriv (fun t => (h.choose t : ℂ)) x‖ ^ 2) ≤
      spinorKinetic ψ hψ := by
    rw [← integral_vol01, integral_congr_ae (ofReal_kinetic h.choose_spec.1)]
    exact h.choose_spec.2.2.2
  have hm : ringMass (fun t => (h.choose t : ℂ)) = (n + 1 : ℕ) * ∑ s, ‖ψ s‖ ^ 2 := by
    rw [← integral_totalDensity ψ, integral_period_cover, ringMass, ← integral_vol01]
    apply integral_congr_ae
    filter_upwards [h.choose_spec.2.2.1] with x hx
    simp [hx, Real.sq_sqrt (totalDensity_nonneg ψ _)]
  have hb := bound _ hf
  rw [hm] at hb
  exact hb.trans (add_le_add_left (mul_le_mul_of_nonneg_left hk hε.le) _)

end DFT.Continuum.Torus.GroundState
