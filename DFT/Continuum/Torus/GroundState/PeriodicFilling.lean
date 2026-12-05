/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.OrbitalSpectrum
import DFT.Continuum.Line.GroundState.Neumann.Orbitals.Free

/-!
# Fermionic filling inequality on smooth periodic configurations

## Main results

* `periodic_filling_smooth` bounds the energy of a real smooth antisymmetric
  wavefunction on a period cell by the sum of the lowest periodic orbital energies.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open Set MeasureTheory SturmLiouville Filter Topology
open DFT.Continuum.Line.GroundState DFT.Continuum.General QM.Finite QM.Spin
open scoped InnerProductSpace

/-- On the cube representative of a smooth real spinless state it suffices to
match the two faces in its first coordinate. Exchange symmetry handles the rest. -/
theorem periodic_filling_smooth {n : ℕ} (v : RingDual) (w : PotH)
    (hw : ∀ q : periodicSpace, w q.val = v q)
    (φ : ℕ → periodicSpace) (lam : ℕ → ℝ) (b : HilbertBasis ℕ ℝ HL)
    (hJ : ∀ k, JE (φ k).val = b k) (hm : Monotone lam)
    (hb : ∀ g : periodicSpace, ∑ j ∈ Finset.range (n + 1), lam j * ⟪b j, JE g.val⟫_ℝ ^ 2 +
      lam (n + 1) * (‖JE g.val‖ ^ 2 - ∑ j ∈ Finset.range (n + 1), ⟪b j, JE g.val⟫_ℝ ^ 2) ≤
        ‖g.val.snd‖ ^ 2 + v (periodicProduct g g))
    {X : Cfg n → ℝ} (hX : X ∈ DomC .fer n) (hXN : X ∈ DomN .fer n)
    (ht : ∀ y, X (Fin.insertNth 0 1 y) = X (Fin.insertNth 0 0 y)) :
    (∑ j ∈ Finset.range (n + 1), lam j) * ∫ x, X x * X x ∂μN n ≤
      kinN X + w (rhoE .fer X) := by
  apply lower_smooth_fer_of_slice_bound w hJ hm hX hXN
  intro y
  let g : periodicSpace := ⟨sE hX y, (periodic_iff _).2 (by
    rw [fnE_sE _ _ (right_mem_Icc.mpr zero_le_one), fnE_sE _ _ (left_mem_Icc.mpr zero_le_one), ht])⟩
  have H := hb g
  rw [← hw (periodicProduct g g)] at H
  simpa only [periodicProduct, dE2_self] using H

end DFT.Continuum.Torus.GroundState
