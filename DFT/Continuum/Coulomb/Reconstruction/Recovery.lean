/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.Reconstruction.Charges

/-!
# Variational reconstruction from an almost-everywhere density

## Main results

* `Ground.recovery` proves that every maximizing nuclear field has
  the same total charge at every point.
* `Recovery.charge` reads each charge using only the supplied density.
  Neither an electron count nor a nuclear configuration is an input.
-/

noncomputable section

namespace DFT.Continuum.Coulomb.Reconstruction

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato
open MeasureTheory Set Filter Topology

variable {N K J : ℕ} {R : Fin K → Kato.R3} {Z : Fin K → ℝ}
  {S : Fin J → Kato.R3} {W : Fin J → ℝ} {u : MolecularTrial N} {ρ : Kato.R3 → ℝ}

/-- Particle number inferred from a density of integer mass. -/
def particles (ρ : Kato.R3 → ℝ) : ℕ := ⌊∫ x, ρ x⌋₊

/-- All charges at y among the finite nuclear maximizers. Competitors may
have different numbers of labels and need not have distinct centres. -/
def candidates (ρ : Kato.R3 → ℝ) (y : Kato.R3) : Set ℝ :=
  {z | ∃ (J : ℕ) (S : Fin J → Kato.R3) (W : Fin J → ℝ),
    Saturates (particles ρ) ρ S W ∧ chargeAt S W y = z}

def recoveredCharge (ρ : Kato.R3 → ℝ) (y : Kato.R3) := sSup (candidates ρ y)

def centres (ρ : Kato.R3 → ℝ) := Function.support (recoveredCharge ρ)

def recoveredPotential (ρ : Kato.R3 → ℝ) (x : Kato.R3) :=
  ∑ᶠ y ∈ centres ρ, -recoveredCharge ρ y / ‖x - y‖

/-- The measured density has the right mass, and its dual maximizers
identify exactly one charge at every position. -/
structure Recovery (ρ : Kato.R3 → ℝ) (N : ℕ) (R : Fin K → Kato.R3) (Z : Fin K → ℝ) : Prop where
  mass : ∫ x, ρ x = N
  singleton : ∀ y, candidates ρ y = {chargeAt R Z y}

lemma trial_mass (u : MolecularTrial N) : ∫ x, u.density x = N := by
  have hn : ‖u.state.val‖ = 1 := u.normalized
  rw [MolecularTrial.density, integral_oneDensity
    ((Lp.memLp u.state.val).integrable_norm_pow (by norm_num)), ← norm_sq_eq_integral, hn]
  simp

lemma recovery_of_transfer (hN : 1 ≤ N) (hr : Function.Injective R)
    (hm : ∫ x, ρ x = N) (h : Ground u R Z) (hs : Saturates N ρ R Z)
    (ht : ∀ {J : ℕ} {S : Fin J → Kato.R3} {W : Fin J → ℝ},
      Saturates N ρ S W → Ground u S W) : Recovery ρ N R Z := by
  have hn : particles ρ = N := by rw [particles, hm, Nat.floor_natCast]
  refine ⟨hm, fun y ↦ Set.ext fun z ↦ ?_⟩
  rw [candidates, hn]
  constructor
  · rintro ⟨J, S, W, hg, rfl⟩
    exact (congrFun (h.charges hN hr (ht hg)) y).symm
  · intro hz
    exact ⟨K, R, Z, hs, (mem_singleton_iff.mp hz).symm⟩

theorem Ground.recovery (h : Ground u R Z) (hN : 1 ≤ N) (hr : Function.Injective R)
    (he : u.density =ᵐ[volume] ρ) : Recovery ρ N R Z :=
  recovery_of_transfer hN hr ((integral_congr_ae he.symm).trans (trial_mass u)) h
    (h.attains.congr he) (fun hg ↦ h.transfer (hg.congr he.symm))

namespace Recovery

variable (h : Recovery ρ N R Z)
include h

lemma count : particles ρ = N := by rw [particles, h.mass, Nat.floor_natCast]

theorem charge (y : Kato.R3) : recoveredCharge ρ y = chargeAt R Z y := by
  rw [recoveredCharge, h.singleton, csSup_singleton]

theorem positions (hr : Function.Injective R) (hz : ∀ k, 0 < Z k) :
    centres ρ = range R := by
  ext y
  rw [centres, Function.mem_support, h.charge]
  constructor
  · exact fun hn ↦ of_not_not fun hy ↦ hn (chargeAt_outside Z hy)
  · rintro ⟨k, rfl⟩
    rw [chargeAt_position hr]
    exact (hz k).ne'

theorem potential (hr : Function.Injective R) (hz : ∀ k, 0 < Z k) :
    recoveredPotential ρ = nuclearPotential R Z := by
  funext x
  rw [recoveredPotential, h.positions hr hz, finsum_mem_range hr, finsum_eq_sum_of_fintype]
  simp only [nuclearPotential, h.charge, chargeAt_position hr]

end Recovery

end DFT.Continuum.Coulomb.Reconstruction
