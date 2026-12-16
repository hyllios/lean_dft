/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Pairing
import DFT.Lattice.Bridge.BoseLattice.Phase

/-!
# Number rotations of a pair and of a Bose field

Use the same phase per particle in both theories. For the source
coupling we put the complex coefficient on the creation term.

## Main results

* `fermion_phase` gives the charge-two law in the entire Fock space.
* `boson_phase` gives the charge-one law on the full Bose ladder domain.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix QM.ManyBody Finset BoseLattice.Paired
open scoped InnerProductSpace ComplexConjugate

variable {M : ℕ} (z : Circle)

def gauge (M : ℕ) : FockOp M := diagonal fun s => (z : ℂ)^s.card

def turn (ρ : FockOp M) := gauge z M * ρ * (gauge z M)ᴴ

lemma gauge_iso (M : ℕ) : (gauge z M)ᴴ * gauge z M = 1 := by
  rw [gauge,diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext s
  simp [← Circle.coe_inv_eq_conj,Circle.coe_inv,Circle.coe_ne_zero]

lemma gauge_lower (i : Fin M) :
    ann i * gauge z M = (z : ℂ) • (gauge z M * ann i) := by
  ext s t
  rw [gauge,Matrix.mul_diagonal,Matrix.smul_apply,diagonal_mul,ann_apply,smul_eq_mul]
  split_ifs with h
  · rw [h.2,card_insert_of_notMem h.1,pow_succ]
    ring
  · ring

lemma turn_trace (ρ A : FockOp M) :
    (turn z ρ * A).trace = (ρ * ((gauge z M)ᴴ * (A * gauge z M))).trace := by
  rw [turn,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (gauge z M),Matrix.mul_assoc,
    Matrix.mul_assoc]

lemma normal_phase (ρ : FockOp M) (i j : Fin M) :
    (turn z ρ * ((ann i)ᴴ * ann j)).trace = (ρ * ((ann i)ᴴ * ann j)).trace := by
  rw [turn_trace,Matrix.mul_assoc (ann i)ᴴ,← Matrix.mul_assoc (gauge z M)ᴴ,← conjTranspose_mul,
    gauge_lower,gauge_lower,conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
    conjTranspose_mul,Matrix.mul_assoc (ann i)ᴴ,← Matrix.mul_assoc (gauge z M)ᴴ,gauge_iso,
    Matrix.one_mul]
  simp [← Circle.coe_inv_eq_conj,Circle.coe_inv,Circle.coe_ne_zero]

theorem fermion_phase (ρ : FockOp M) :
    pairingMatrix (turn z ρ) = (z : ℂ)^2 • pairingMatrix ρ := by
  ext i j
  change (turn z ρ * (ann i * ann j)).trace = (z : ℂ)^2 • (ρ * (ann i * ann j)).trace
  rw [turn_trace,Matrix.mul_assoc (ann i),
    gauge_lower,Matrix.mul_smul,← Matrix.mul_assoc (ann i),gauge_lower,Matrix.smul_mul,
    Matrix.mul_assoc (gauge z M),smul_smul,Matrix.mul_smul,← Matrix.mul_assoc (gauge z M)ᴴ,
    gauge_iso,Matrix.one_mul,Matrix.mul_smul,trace_smul,pow_two]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem boson_phase (v : State ι) (i j : ι) :
    let w := Gauge.rotate (fun _ => z) v
    ⟪w.x,w.y i⟫_ℂ = (z : ℂ) * ⟪v.x,v.y i⟫_ℂ ∧
    ⟪w.y i,w.y j⟫_ℂ = ⟪v.y i,v.y j⟫_ℂ := by
  simp [Gauge.rotate,inner_smul_left,inner_smul_right,Gauge.lift_inner,
    ← Circle.coe_inv_eq_conj,Circle.coe_inv,Circle.coe_ne_zero]

/-- Linear coupling to a complex expectation. -/
def linearEnergy (c p : ℂ) := 2 * (conj c * p).re

theorem source_turn (c p : ℂ) (d : ℕ) :
    linearEnergy ((z : ℂ)^d*c) ((z : ℂ)^d*p) = linearEnergy c p := by
  unfold linearEnergy
  simp only [map_mul,map_pow,← Circle.coe_inv_eq_conj,Circle.coe_inv]
  congr 2
  rw [inv_pow]
  field_simp [Circle.coe_ne_zero]

end

end DFT.Lattice.Bridge.Collective
