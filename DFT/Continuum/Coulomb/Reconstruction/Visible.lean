/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.Reconstruction.Recovery
import DFT.Continuum.Coulomb.Wilson
import QM.Schrodinger.Kato.DensityZero

/-!
# Which nuclei can be detected by the first derivative?

## Main results

* `singular_set` identifies the singular set of a continuous eigenstate density.
* `Ground.visible` compares it with the variational reconstruction at a
  fermionic ground density and evaluates the cusp charge at every nucleus.
-/

noncomputable section

namespace DFT.Continuum.Coulomb.Reconstruction

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato
open MeasureTheory Set Filter Topology

variable {N K J : ℕ} {R : Fin K → Kato.R3} {Z : Fin K → ℝ}
  {S : Fin J → Kato.R3} {W : Fin J → ℝ} {u : MolecularTrial N} {ρ : Kato.R3 → ℝ}

open ForMathlib

private lemma marginal_congr {f g : Space (N * 3) → ℂ} (h : f =ᵐ[volume] g) :
    oneDensity f =ᵐ[volume] oneDensity g := by
  have hh (i : Fin N) : ∀ᵐ r : Kato.R3, ∀ᵐ y : OtherSpace i,
      f (embedPos i r y) = g (embedPos i r y) := by
    have he := (measurePreserving_embedPos i).quasiMeasurePreserving.ae h
    rw [Measure.volume_eq_prod] at he
    exact Measure.ae_ae_of_ae_prod he
  filter_upwards [ae_all_iff.mpr hh] with r hr
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
  filter_upwards [hr i] with y hy
  rw [hy]

theorem singular_set (hN : 1 ≤ N) (hr : Function.Injective R) (hz : ∀ k, 0 < Z k)
    (p : (molecule N R Z).hamiltonianOperator.closure.domain) {E : ℝ}
    (hp : (molecule N R Z).hamiltonianOperator.closure p = (E : ℂ) • p.val)
    {v : Space (N * 3) → ℂ} (hv : Continuous v) (he : p.val =ᵐ[volume] v) :
    singularSet (oneDensity v) = range R ∩ Function.support (oneDensity v) := by
  obtain ⟨w, hw, hae, hc, hd, _, hcu⟩ :=
    (molecule N R Z).steiner_density R Z hN rfl rfl hr p.property hp
  have h := Measure.eq_of_ae_eq (he.symm.trans hae) hv hw
  subst w
  ext x
  constructor
  · intro hn
    refine ⟨of_not_not fun h ↦ hn (hd x fun k he ↦ h ⟨k, he.symm⟩), fun h ↦ ?_⟩
    have hzero := hasFDerivAt_oneDensity_zero (molecule N R Z) hN rfl rfl hr p hp hv he h
    exact hn hzero.differentiableAt
  · rintro ⟨⟨k, rfl⟩, hne⟩ hdiff
    have h₀ := hasDerivWithinAt_sphericalAvg_zero hdiff
      (Eventually.of_forall fun _ ↦ hc.continuousAt)
    have h₁ := IsCoulombicDensity.uniqueDiffWithinAt_Ici.eq_deriv _ h₀ (hcu k)
    exact (mul_ne_zero (mul_ne_zero (by norm_num) (hz k).ne') hne) h₁.symm

theorem Ground.visible (h : Ground u R Z) (hN : 1 ≤ N) (hr : Function.Injective R)
    (hz : ∀ k, 0 < Z k) :
    ∃ ρ : Kato.R3 → ℝ, Continuous ρ ∧ u.density =ᵐ[volume] ρ ∧
      Recovery ρ N R Z ∧ singularSet ρ = centres ρ ∩ Function.support ρ ∧
      ∀ k, cuspCharge ρ (R k) = if ρ (R k) = 0 then 0 else recoveredCharge ρ (R k) := by
  obtain ⟨v, hv, he, hc, _, _, hcu⟩ := (molecule N R Z).steiner_density R Z hN rfl rfl
    hr (u.operatorVector R Z).property h.full
  have hae : u.density =ᵐ[volume] oneDensity v := marginal_congr he
  have hg := h.recovery hN hr hae
  refine ⟨_, hc, hae, hg, ?_, fun k ↦ ?_⟩
  · rw [hg.positions hr hz]
    exact singular_set hN hr hz ⟨_, (u.operatorVector R Z).property⟩ h.full hv he
  · rw [cuspCharge, (hcu k).derivWithin IsCoulombicDensity.uniqueDiffWithinAt_Ici,
      hg.charge, chargeAt_position hr]
    split
    next hzero => simp [hzero]
    next hne => field_simp

end DFT.Continuum.Coulomb.Reconstruction
