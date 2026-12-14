/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.Wilson
import QM.Schrodinger.Kato.Steiner
import QM.Schrodinger.HVZ.WavePackets

/-!
# Positivity of the density at a nucleus

## Main results

* `oneDensity_pos_iff` characterizes a positive one-electron density by a single
  nonzero configuration with an electron at the specified point.
* `isCoulombicDensity_iff` reduces Wilson's hypotheses for normalized molecular
  eigenstates to the existence of such a configuration at each nucleus.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato
open MeasureTheory

namespace DFT.Continuum.Coulomb

variable {N K : ℕ} {u : Space (N * 3) → ℂ}

/-- For continuous wavefunctions with square-integrable slices at `r`, the density at
`r` is positive precisely when some configuration with an electron there has nonzero amplitude. -/
theorem oneDensity_pos_iff (hu : Continuous u) (r : R3)
    (hs : ∀ i : Fin N, Integrable fun y : OtherSpace i => ‖u (embedPos i r y)‖ ^ 2) :
    0 < oneDensity u r ↔ ∃ (i : Fin N) (x : Space (N * 3)), pos i x = r ∧ u x ≠ 0 := by
  constructor
  · intro h
    by_contra! hz
    have hzero : oneDensity u r = 0 := by
      unfold oneDensity
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [hz i _ (pos_embedPos_self i r _)]
    exact h.ne' hzero
  · rintro ⟨i, x, rfl, hx⟩
    refine Finset.sum_pos' (fun j _ => integral_nonneg fun _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, ?_⟩
    have hc : Continuous (fun y : OtherSpace i => u (embedPos i (pos i x) y)) :=
      hu.comp (show Continuous (embedPos i (pos i x)) from
        (continuous_const (y := posAdj i (pos i x))).add (continuous_otherAdj i))
    refine integral_pos_of_integrable_nonneg_ne_zero (x := otherProj i x)
      (hc.norm.pow 2) (hs i) (fun _ => sq_nonneg _) ?_
    simpa [embedPos_pos_otherProj] using hx

/-- For a normalized molecular eigenstate, Wilson reconstruction applies exactly when
each nucleus occurs as an electron position in some nonzero configuration of the
continuous representative. The electron and configuration may depend on the nucleus. -/
theorem isCoulombicDensity_iff (R : Fin K → R3) (Z : Fin K → ℝ)
    (hN : 1 ≤ N) (hR : Function.Injective R) (hZ : ∀ k, 0 < Z k)
    (p : (molecule N R Z).hamiltonianOperator.closure.domain) {E : ℝ}
    (hp : (molecule N R Z).hamiltonianOperator.closure p = (E : ℂ) • p.val)
    (hn : ‖p.val‖ = 1) (hu : Continuous u) (hae : (p.val : Space (N * 3) → ℂ) =ᵐ[volume] u) :
    IsCoulombicDensity (oneDensity u) N R Z ↔
      ∀ k, ∃ (i : Fin N) (x : Space (N * 3)), pos i x = R k ∧ u x ≠ 0 := by
  obtain ⟨v, hv, hav, _, hslice, _⟩ :=
    (molecule N R Z).steiner_cusp R Z hN rfl rfl hR p.property hp
  have huv := Measure.eq_of_ae_eq (hae.symm.trans hav) hu hv
  subst v
  have criterion := fun k => oneDensity_pos_iff hu (R k) (fun i => hslice i (R k))
  refine ⟨fun h k => (criterion k).mp (h.pos k), fun h => ?_⟩
  obtain ⟨v, hv, hav, _, hdiff, hmass, hcusp⟩ :=
    (molecule N R Z).steiner_density R Z hN rfl rfl hR p.property hp
  have huv := Measure.eq_of_ae_eq (hae.symm.trans hav) hu hv
  subst v
  have hunit : ∫ r, oneDensity u r = N := by
    simpa [← norm_sq_eq_integral, hn] using hmass
  refine ⟨hR, hZ, fun r => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _,
    ?_, hunit, fun r hr => hdiff r fun k hk => hr ⟨k, hk.symm⟩,
    fun k => (criterion k).mpr (h k), hcusp⟩
  apply Integrable.of_integral_ne_zero
  rw [hunit]
  exact_mod_cast (Nat.one_le_iff_ne_zero.mp hN)

end DFT.Continuum.Coulomb
