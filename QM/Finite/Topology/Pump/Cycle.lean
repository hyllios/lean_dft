/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Topology.Pump.Current
import QM.Finite.Topology.Pump.Winding

/-!
# Reflection of the driven pump

We match the two legs without any projection at the turn. Swapping the
two hopping amplitudes amounts to reflecting momentum and rephasing B.

## Main results

* `join` continues the actual state across the turn.
* `reflection` identifies both time-dependent sublattice occupations.
* `density_swap` gives the same densities for a filled band at any speed.
-/

namespace QM.Finite.Pump

noncomputable section
open Real ComplexConjugate

variable {L : ℕ} [NeZero L]

def incident (b : Bool) (k : ZMod L) (ε : ℝ) := phase b k * amp ε (duration ε)
def residual (c : Bool) (k : ZMod L) (ε : ℝ) := phase c k * mix ε (duration ε)

/-- Local time t starts at zero on each leg. -/
def state (back b c : Bool) (k : ZMod L) (ε t : ℝ) : Fin 2 → ℂ :=
  if back then wave true c k ε (incident b k ε) (residual c k ε) t
  else wave false b k ε 1 0 t

theorem join {ε : ℝ} (he : 0 < ε) (b c : Bool) (k : ZMod L) :
    state false b c k ε 0 = ![1, 0] ∧
    state false b c k ε (duration ε) = state true b c k ε 0 := by
  constructor
  · simp [state, wave]
  simp [state, wave, incident, residual, (finish he 1 0).1, (finish he 1 0).2, lo, hi,
    ← mul_assoc]

theorem phase_neg (b : Bool) (k : ZMod L) : phase b (-k) = conj (phase b k) := by
  have he := phase_add b k (-k)
  have hz : phase b (0 : ZMod L) = 1 := by cases b <;> simp [phase]
  rw [add_neg_cancel, hz] at he
  have hn : phase b k ≠ 0 := by intro h; simpa [h] using phase_norm b k
  apply mul_left_cancel₀ hn
  rw [← he, mul_comm, phase_unit]

theorem phase_flip (b : Bool) (k : ZMod L) :
    phase (!b) (-k) = conj (phase true k) * phase b k := by
  have h : phase false k = 1 := rfl
  cases b <;> rw [phase_neg] <;> simp [h]

theorem src_scale (ε t : ℝ) (u v z : ℂ) :
    src ε (z*u) (z*v) t = z * src ε u v t := by unfold src lo hi; ring

theorem dst_scale (ε t : ℝ) (u v z : ℂ) :
    dst ε (z*u) (z*v) t = z * dst ε u v t := by unfold dst lo hi; ring

theorem reflection (back b c : Bool) (k : ZMod L) (ε t : ℝ) :
    state back (!b) (!c) (-k) ε t 0 = state back b c k ε t 0 ∧
    state back (!b) (!c) (-k) ε t 1 = conj (phase true k) * state back b c k ε t 1 := by
  cases back
  · simp [state, wave, phase_flip, mul_assoc]
  have hi : incident (!b) (-k) ε = conj (phase true k) * incident b k ε := by
    rw [incident, phase_flip, incident, mul_assoc]
  have hr : residual (!c) (-k) ε = conj (phase true k) * residual c k ε := by
    rw [residual, phase_flip, residual, mul_assoc]
  simp only [state, wave, ↓reduceIte, hi, hr, phase_flip, src_scale, dst_scale,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul,
    starRingEnd_self_apply, and_true]
  linear_combination conj (phase c k) * dst ε (incident b k ε) (residual c k ε) t *
    phase_unit true k

def occupation (L : ℕ) [NeZero L] (back b c : Bool) (ε t : ℝ) (i : Fin 2) :=
  (∑ k : ZMod L, Complex.normSq (state back b c k ε t i)) / L

theorem density_swap (back b c : Bool) (ε t : ℝ) (i : Fin 2) :
    occupation L back (!b) (!c) ε t i = occupation L back b c ε t i := by
  unfold occupation
  refine congrArg (fun x : ℝ => x / L) ?_
  refine Fintype.sum_equiv (Equiv.neg (ZMod L)) _ _ ?_
  intro k
  have h := reflection back b c (-k) ε t
  rw [neg_neg] at h
  fin_cases i
  · exact congrArg Complex.normSq h.1
  · change Complex.normSq (state back (!b) (!c) k ε t 1) = _
    rw [h.2, map_mul, Complex.normSq_eq_norm_sq (conj _)]
    simp [phase_norm]

theorem instantaneous_swap (b : Bool) (k : ZMod L) (t : ℝ) (i : Fin 2) :
    ‖band (!b) t k i ()‖ = ‖band b t k i ()‖ := by
  fin_cases i <;> simp [band]

end

end QM.Finite.Pump
