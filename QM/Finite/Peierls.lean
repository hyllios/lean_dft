/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Peierls phases on a finite lattice

The matrix entry with row i and column j describes the hop from j to i.
The real link angle Aᵢⱼ includes the charge divided by ℏ. A site phase χ acts on
wave functions by multiplication by exp(iχ).

## Main results

* `peierlsHopping_gauge` and `spectrum_peierlsHopping_gauge` give unitary gauge covariance.
* `peierlsLoopPhase_gauge` and `peierlsPhase_eq_iff` give flux invariance modulo 2π.
-/

namespace QM.Finite

open Matrix

variable {V : Type*}

/-- Dimensionless Peierls angles transform by the phase at the target minus that at the source. -/
def gaugeShift (A : Matrix V V ℝ) (χ : V → ℝ) : Matrix V V ℝ :=
  fun i j => A i j + (χ i - χ j)

/-- Hopping amplitudes dressed by the Peierls phase. Missing links have zero hopping. -/
noncomputable def peierlsHopping (t : Matrix V V ℂ) (A : Matrix V V ℝ) : Matrix V V ℂ :=
  fun i j => t i j * (Circle.exp (A i j) : ℂ)

private lemma star_circle (u : Circle) : star (u : ℂ) = ↑u⁻¹ :=
  (Circle.coe_inv_eq_conj u).symm

/-- Hermitian bare hopping and opposite angles for opposite hops give a Hermitian Hamiltonian. -/
theorem peierlsHopping_isHermitian {t : Matrix V V ℂ} (ht : t.IsHermitian) {A : Matrix V V ℝ}
    (hA : ∀ i j, A j i = -A i j) : (peierlsHopping t A).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, peierlsHopping, star_mul', ht.apply i j, star_circle,
    hA i j, Circle.exp_neg, inv_inv]

section Sites

variable [Fintype V] [DecidableEq V]

/-- The diagonal unitary for a site-dependent phase rotation. -/
noncomputable def sitePhaseUnitary (χ : V → ℝ) : unitary (Matrix V V ℂ) :=
  ⟨diagonal (fun i => (Circle.exp (χ i) : ℂ)), by
    apply diagonal_mem_unitary.mpr
    apply Pi.mem_unitary_iff.mpr
    intro i
    rw [Unitary.mem_iff, star_circle, Circle.coe_inv]
    exact ⟨inv_mul_cancel₀ (Circle.coe_ne_zero _), mul_inv_cancel₀ (Circle.coe_ne_zero _)⟩⟩

/-- Shifting every link by the endpoint phase difference conjugates the Peierls Hamiltonian. -/
theorem peierlsHopping_gauge (t : Matrix V V ℂ) (A : Matrix V V ℝ) (χ : V → ℝ) :
    peierlsHopping t (gaugeShift A χ) =
      (sitePhaseUnitary χ : Matrix V V ℂ) * peierlsHopping t A * (sitePhaseUnitary χ).valᴴ := by
  ext i j
  simp only [sitePhaseUnitary, diagonal_conjTranspose, mul_diagonal, diagonal_mul, peierlsHopping,
    gaugeShift, Circle.exp_add, Circle.exp_sub, Circle.coe_mul, Pi.star_apply, star_circle,
    Circle.coe_inv, div_eq_mul_inv]
  ring

/-- Local phase rotations preserve the spectrum of the hopping Hamiltonian. -/
theorem spectrum_peierlsHopping_gauge (t : Matrix V V ℂ) (A : Matrix V V ℝ) (χ : V → ℝ) :
    spectrum ℂ (peierlsHopping t (gaugeShift A χ)) = spectrum ℂ (peierlsHopping t A) := by
  rw [peierlsHopping_gauge]
  exact Unitary.spectrum_star_right_conjugate

end Sites

variable {G : SimpleGraph V} {s t : V}

/-- Sum of the directed link angles along a lattice walk. -/
def peierlsWalkAngle (A : Matrix V V ℝ) (p : G.Walk s t) : ℝ :=
  (p.darts.map (fun d => A d.snd d.fst)).sum

/-- Product of link phases along a lattice walk, including the empty product. -/
noncomputable def peierlsWalkPhase (A : Matrix V V ℝ) (p : G.Walk s t) : Circle :=
  (p.darts.map (fun d => Circle.exp (A d.snd d.fst))).prod

theorem peierlsWalkPhase_eq_exp (A : Matrix V V ℝ) (p : G.Walk s t) :
    peierlsWalkPhase A p = Circle.exp (peierlsWalkAngle A p) := by
  induction p with
  | nil => simp [peierlsWalkPhase, peierlsWalkAngle, SimpleGraph.Walk.darts]
  | cons h p ih =>
    change _ * peierlsWalkPhase A p = Circle.exp (_ + peierlsWalkAngle A p)
    rw [Circle.exp_add, ih]

/-- On an open walk all interior site phases cancel. -/
theorem peierlsWalkAngle_gauge (A : Matrix V V ℝ) (χ : V → ℝ) (p : G.Walk s t) :
    peierlsWalkAngle (gaugeShift A χ) p = peierlsWalkAngle A p + (χ t - χ s) := by
  induction p with
  | nil => simp [peierlsWalkAngle, SimpleGraph.Walk.darts]
  | @cons u v w h p ih =>
    change A v u + (χ v - χ u) + peierlsWalkAngle (gaugeShift A χ) p =
      A v u + peierlsWalkAngle A p + (χ w - χ u)
    rw [ih]
    ring

/-- The unit-circle phase accumulated on any closed walk is gauge invariant. -/
theorem peierlsLoopPhase_gauge (A : Matrix V V ℝ) (χ : V → ℝ) (p : G.Walk s s) :
    peierlsWalkPhase (gaugeShift A χ) p = peierlsWalkPhase A p := by
  simp only [peierlsWalkPhase_eq_exp, peierlsWalkAngle_gauge, sub_self, add_zero]

/-- Two link fields give the same phase on a walk exactly when their angle sums differ by 2πk. -/
theorem peierlsPhase_eq_iff (A B : Matrix V V ℝ) (p : G.Walk s t) :
    peierlsWalkPhase A p = peierlsWalkPhase B p ↔
      ∃ k : ℤ, peierlsWalkAngle A p = peierlsWalkAngle B p + k * (2 * Real.pi) := by
  rw [peierlsWalkPhase_eq_exp, peierlsWalkPhase_eq_exp, Circle.exp_eq_exp]

end QM.Finite
