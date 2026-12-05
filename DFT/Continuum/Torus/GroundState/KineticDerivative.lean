/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.SpinlessRepresentability
import DFT.Continuum.Torus.GroundState.DualDerivative

/-!
# Fixed-mass derivative of the spinless kinetic functional on the ring

## Main results

* `spinless_kinetic_derivative` identifies the Gâteaux derivative of the extended-real
  Lieb functional at every strictly positive density of the prescribed mass.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open Set Filter Topology MeasureTheory ForMathlib SturmLiouville DFT.Continuum.Line.GroundState

/-- Spinless Lieb kinetic functional, with the supremum taken over all real periodic potentials. -/
def spinlessLieb (n : ℕ) (ρ : periodicSpace) : EReal :=
  ⨆ w : RingDual, ((spinlessGroundEnergy n w - w ρ : ℝ) : EReal)

theorem spinless_kinetic_derivative {n : ℕ} (ρ : periodicSpace)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t) (hm : ringIntegral ρ = (n + 1 : ℕ))
    (v : RingDual) (hv0 : v ringOne = 0) (hrep : SpinlessRep n ρ v)
    (h : periodicSpace) (hh : ringIntegral h = 0) :
    (∀ᶠ s : ℝ in 𝓝 0, ∃ T : ℝ, spinlessLieb n (ρ + s • h) = (T : EReal)) ∧
      HasDerivAt (fun s : ℝ => (spinlessLieb n (ρ + s • h)).toReal) (-v h) 0 := by
  classical
  obtain ⟨v₀, hg, hv⟩ := spinless_lieb_maximum n ρ hp hm
  have eq := (spinless_rep_of_maximum ρ hp hm v₀ hv).unique hrep hg hv0
  subst v₀
  obtain ⟨m, weights, states, _, h1, _⟩ := hrep
  have hmpos : 0 < m := by by_contra! h'; have := Nat.eq_zero_of_le_zero h'; subst m; simp at h1
  let : Nonempty (SpinlessState n) := ⟨states ⟨0, hmpos⟩⟩
  have shift (u : SpinlessState n) (w : RingDual) : u.energy w = u.energy 0 + w u.density := by
    simp [SpinlessState.energy]
  apply ring_lieb_derivative (spinlessGroundEnergy n) (fun u : SpinlessState n => u.energy 0)
    SpinlessState.density (fun w u => (spinlessGroundEnergy_le w u).trans_eq (shift u w))
    (fun w c hc => le_ciInf (fun u => (hc u).trans_eq (shift u w).symm)) ρ hp
    (spinless_local_trials n ρ hp hm) (fun q hq m => spinless_lieb_maximum n q hq (m.trans hm))
    v hv0 hv _ h hh
  intro w hw h0
  exact (spinless_rep_of_maximum ρ hp hm w hw).unique (spinless_rep_of_maximum ρ hp hm v hv) h0 hv0

end DFT.Continuum.Torus.GroundState
