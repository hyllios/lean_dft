/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.Reconstruction.Recovery

/-!
# Identification of a fermionic molecule up to relabelling

## Main results

* `Ground.identify` compares two molecular ground densities equal almost everywhere.
* `recovery_under_binding` supplies ground states to which reconstruction applies.
-/

noncomputable section

namespace DFT.Continuum.Coulomb.Reconstruction

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato
open MeasureTheory Set Filter Topology

variable {N K J : ℕ} {R : Fin K → Kato.R3} {Z : Fin K → ℝ}
  {S : Fin J → Kato.R3} {W : Fin J → ℝ} {u : MolecularTrial N} {ρ : Kato.R3 → ℝ}

lemma Recovery.congr (h : Recovery ρ N R Z) {σ : Kato.R3 → ℝ} (he : ρ =ᵐ[volume] σ) :
    Recovery σ N R Z := by
  have hm := integral_congr_ae he.symm
  have hn : particles σ = particles ρ := by rw [particles, particles, hm]
  refine ⟨hm.trans h.mass, fun y ↦ ?_⟩
  rw [← h.singleton, candidates, candidates, hn]
  ext z
  exact ⟨fun ⟨j, r, w, hs, hz⟩ ↦ ⟨j, r, w, hs.congr he.symm, hz⟩,
    fun ⟨j, r, w, hs, hz⟩ ↦ ⟨j, r, w, hs.congr he, hz⟩⟩

theorem Recovery.identify {M : ℕ} (h : Recovery ρ N R Z) (g : Recovery ρ M S W)
    (hr : Function.Injective R) (hz : ∀ k, 0 < Z k)
    (hs : Function.Injective S) (hw : ∀ j, 0 < W j) :
    N = M ∧ ∃ e : Fin K ≃ Fin J, ∀ k, S (e k) = R k ∧ W (e k) = Z k := by
  refine ⟨h.count.symm.trans g.count, ?_⟩
  have he := (h.positions hr hz).symm.trans (g.positions hs hw)
  let e := (Equiv.ofInjective R hr).trans
    ((Equiv.subtypeEquivRight fun x ↦ by rw [he]).trans (Equiv.ofInjective S hs).symm)
  have he' (k : Fin K) : S (e k) = R k := by
    simp only [e, Equiv.trans_apply]
    rw [Equiv.apply_ofInjective_symm hs]
    simp
  refine ⟨e, fun k ↦ ⟨he' k, ?_⟩⟩
  rw [← chargeAt_position hs W, ← g.charge, he', h.charge, chargeAt_position hr]

theorem Ground.identify {M : ℕ} {v : MolecularTrial M}
    (h : Ground u R Z) (g : Ground v S W)
    (hn : 1 ≤ N) (hm : 1 ≤ M)
    (hr : Function.Injective R) (hz : ∀ k, 0 < Z k)
    (hs : Function.Injective S) (hw : ∀ j, 0 < W j)
    (he : u.density =ᵐ[volume] v.density) :
    N = M ∧ ∃ e : Fin K ≃ Fin J, ∀ k, S (e k) = R k ∧ W (e k) = Z k :=
  (h.recovery hn hr he).identify (g.recovery hm hs EventuallyEq.rfl) hr hz hs hw

theorem recovery_under_binding (n : ℕ) (hr : Function.Injective R) (Z : Fin K → ℝ)
    (hb : (n : ℝ) < ∑ k, Z k) :
    ∃ u : MolecularTrial (n + 1), Ground u R Z ∧ Recovery u.density (n + 1) R Z := by
  obtain ⟨u, hu, _⟩ := fermionic_ground_density_lieb R Z n hb
  exact ⟨u, hu, Ground.recovery hu (by omega) hr EventuallyEq.rfl⟩

end DFT.Continuum.Coulomb.Reconstruction
