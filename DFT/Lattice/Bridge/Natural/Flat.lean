/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Stationary

/-!
# Degenerate fields and the charge-transfer threshold

At zero hopping the central covalent ground state persists
up to a unit imbalance field. The crossing admits the entire
flat region. Beyond it only a single doublon remains.

## Main results

* `centre_iff`, `flat_iff` and `pole_iff` give all supporting fields on the flat regions.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate

variable {x z h k l : ℝ}

lemma face_bound (s : State) : |s.Z| ≤ s.cost := by
  have hp : 0 ≤ s.P := sq_nonneg _
  have hw : 0 ≤ s.W := sq_nonneg _
  unfold State.cost
  nlinarith [s.Z_bound,sq_abs s.Z,sq_nonneg (s.P-s.W),abs_nonneg s.Z]

lemma diagonal_bound (hl : 0 ≤ l) (hk : |k| ≤ 1 + l) : Lower 0 k l := by
  intro s
  have hc : 0 ≤ s.cost := by unfold State.cost State.P State.W; positivity
  have hv : 0 ≤ s.V := sq_nonneg _
  have he : k*s.Z ≤ (1+l)*s.cost := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hk (face_bound s) (abs_nonneg _) (by linarith)
  unfold energy State.mass
  unfold State.cost at he ⊢
  nlinarith [mul_nonneg hl hv]

theorem centre_iff : Supports 0 0 h k ↔ h = 0 ∧ |k| ≤ 1 := by
  have he : shift 0 0 h k = 0 := by simp [shift,ensembleCost,R,edge]
  unfold Supports
  rw [he]
  constructor
  · intro hs
    have hh := (stationary (a := 0) (b := 1) (c := 0) hs (by simp [Q])).2.2
    have hp := hs.real 1 0 1
    have hn := hs.real 1 0 (-1)
    unfold Q at hp hn
    exact ⟨by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  rintro ⟨rfl,hk⟩
  exact diagonal_bound le_rfl (by simpa using hk)

lemma flat_shift (he : R x z ≤ edge z) (hp : 0 < |z|) (hu : |z| < 1)
    (hs : Supports x z h k) : shift x z h k = 0 := by
  have hh := multiplier hs (flat_optimal he)
  have hn : 4*(|z|/2)*(1-2*(|z|/2)) ≠ 0 :=
    (show 0 < 4*(|z|/2)*(1-2*(|z|/2)) from
      mul_pos (by positivity) (by linarith)).ne'
  apply (mul_eq_zero.mp _).resolve_right hn
  linarith [sq_abs z]

theorem flat_iff (he : R x z ≤ edge z) (hp : 0 < |z|) (hu : |z| < 1) :
    Supports x z h k ↔ h = 0 ∧ k*|z| = z := by
  constructor
  · intro hs
    obtain ⟨ha,hb,_⟩ := equations hs (flat_optimal he)
    rw [flat_shift he hp hu hs] at ha hb
    refine ⟨mul_right_cancel₀ hp.ne' ?_,by linarith⟩
    linarith
  rintro ⟨rfl,hk⟩
  have hn : |k| = 1 := by
    apply mul_right_cancel₀ hp.ne'
    rw [one_mul]
    simpa [abs_mul] using congrArg abs hk
  have hz : k*z = |z| := by
    apply mul_right_cancel₀ hp.ne'
    nlinarith [congrArg (· * z) hk,sq_abs z]
  unfold Supports shift
  rw [ensembleCost,ite_eq_left he,zero_mul,zero_add,hz,sub_self]
  exact diagonal_bound le_rfl (by linarith)

theorem pole_iff (hz : |z| = 1) :
    Supports 0 z h k ↔ h = 0 ∧ 1 ≤ k*z := by
  have he : R 0 z ≤ edge z := by unfold R edge; nlinarith [sq_abs z]
  have hl : shift 0 z h k = k*z-1 := by
    rw [shift,ensembleCost,ite_eq_left he,hz]
    ring
  unfold Supports
  constructor
  · intro hs
    have hh := (equations hs (flat_optimal he)).1
    rw [hz] at hh
    exact ⟨by linarith,by linarith [hs.nonnegative]⟩
  rintro ⟨rfl,hk⟩
  rw [hl]
  apply diagonal_bound (by linarith)
  have hm := abs_of_pos (show 0 < k*z by linarith)
  rw [abs_mul,hz] at hm
  linarith

end

end DFT.Lattice.Bridge.Natural
