/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.Reconstruction.Ensemble

/-!
# Strict comparison between competing molecular fields

## Main results

* `Recovery.score_lt` excludes every competitor with a wrong total charge
  at any point, without requiring the competitor to bind.
* `Recovery.maximizes_iff` allows the search to compare finite nuclear
  fields alone, without separately evaluating the Lieb functional.
-/

noncomputable section

namespace DFT.Continuum.Coulomb.Reconstruction

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato
open MeasureTheory Set Filter Topology

variable {N K J : ℕ} {R : Fin K → Kato.R3} {Z : Fin K → ℝ}
  {S : Fin J → Kato.R3} {W : Fin J → ℝ} {u : MolecularTrial N} {ρ : Kato.R3 → ℝ}

/-- Only the measured density and the proposed molecule enter the score. -/
def score (ρ : Kato.R3 → ℝ) (S : Fin J → Kato.R3) (W : Fin J → ℝ) :=
  fermionicEnergy S W (particles ρ) - ∫ r, nuclearPotential S W r * ρ r

def Maximizes (ρ : Kato.R3 → ℝ) (S : Fin J → Kato.R3) (W : Fin J → ℝ) :=
  ∀ (L : ℕ) (T : Fin L → Kato.R3) (Y : Fin L → ℝ), score ρ T Y ≤ score ρ S W

lemma Saturates.maximizes (h : Saturates N ρ R Z) (hn : particles ρ = N) :
    Maximizes ρ R Z := by
  intro L T Y
  rw [score, score, hn]
  apply EReal.coe_le_coe_iff.mp
  rw [Saturates] at h
  rw [h, EReal.coe_sub, ← molecularTrialEnergy_nuclear]
  exact le_iSup (fun v : MolecularPotential N ↦
    molecularTrialEnergy v - ((∫ r, v.val r * ρ r : ℝ) : EReal)) (molecularNuclearField N T Y)

namespace Recovery

variable (h : Recovery ρ N R Z)

include h

theorem maximizes_iff (hs : Saturates N ρ R Z) :
    Maximizes ρ S W ↔ Saturates N ρ S W := by
  refine ⟨fun hm ↦ ?_, fun ha ↦ ha.maximizes h.count⟩
  have he := (hs.maximizes h.count J S W).antisymm (hm K R Z)
  rw [score, score, h.count] at he
  rwa [Saturates, he]

theorem score_lt (hs : Saturates N ρ R Z) {y : Kato.R3}
    (hne : chargeAt S W y ≠ chargeAt R Z y) : score ρ S W < score ρ R Z := by
  refine (hs.maximizes h.count J S W).lt_of_ne fun he ↦ ?_
  have hm : Maximizes ρ S W := fun L T Y ↦ (hs.maximizes h.count L T Y).trans_eq he.symm
  have ht := (h.maximizes_iff hs).mp hm
  have hx : chargeAt S W y ∈ candidates ρ y := ⟨J, S, W, h.count.symm ▸ ht, rfl⟩
  rw [h.singleton] at hx
  exact hne hx

end Recovery

theorem Ground.score_lt (h : Ground u R Z) (hN : 1 ≤ N) (hr : Function.Injective R)
    (he : u.density =ᵐ[volume] ρ) {y : Kato.R3} (hne : chargeAt S W y ≠ chargeAt R Z y) :
    score ρ S W < score ρ R Z :=
  (h.recovery hN hr he).score_lt (h.attains.congr he) hne

theorem Mixture.score_lt {L : ℕ} {m : Mixture N L}
    (hN : 1 ≤ N) (hr : Function.Injective R)
    (hg : ∀ i, 0 < m.weight i → Ground (m.trial i) R Z)
    (he : m.density =ᵐ[volume] ρ) {y : Kato.R3} (hne : chargeAt S W y ≠ chargeAt R Z y) :
    score ρ S W < score ρ R Z :=
  (recovery hN hr hg he).score_lt ((attains hg).1.congr he) hne

end DFT.Continuum.Coulomb.Reconstruction
