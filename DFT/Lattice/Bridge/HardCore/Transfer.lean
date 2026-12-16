/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HardCore.Operators
import DFT.Scope.Basic

/-!
# Transporting mixed states through the paired subspace

Compression is an inverse on density matrices supported on configurations
with equal up and down subsets. Transport preserves the complex expectation
of every intertwined operator, including the onsite pair amplitude.

## Main results

* `bijection` maps hard-core ensembles onto the paired fermion ensembles.
* `expectation` preserves matrix elements under the same change of space.
-/

namespace DFT.Lattice.Bridge.HardCore

noncomputable section
open Matrix QM.ManyBody DFT.Scope
open scoped ComplexOrder

variable {L : ℕ}

def liftState (ρ : FockOp L) : FockOp (L + L) := embed L * ρ * (embed L)ᴴ

def compress (Γ : FockOp (L + L)) : FockOp L := (embed L)ᴴ * Γ * embed L

def restricted (L : ℕ) : Set (FockOp (L + L)) :=
  {Γ | Γ ∈ densMats ∧ paired L * Γ * paired L = Γ}

lemma compress_lift (ρ : FockOp L) : compress (liftState ρ) = ρ := by
  rw [compress, liftState, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    isometry, one_mul, Matrix.mul_assoc, isometry, mul_one]

lemma lift_compress (Γ : FockOp (L + L)) :
    liftState (compress Γ) = paired L * Γ * paired L := by
  rw [liftState, compress, ← projector]
  simp only [Matrix.mul_assoc]

lemma trace_lift (ρ : FockOp L) : (liftState ρ).trace = ρ.trace := by
  rw [liftState, trace_mul_comm, ← Matrix.mul_assoc, isometry, one_mul]

theorem lift_mem {ρ : FockOp L} (h : ρ ∈ densMats) : liftState ρ ∈ restricted L := by
  refine ⟨⟨h.1.mul_mul_conjTranspose_same _, (trace_lift _).trans h.2⟩,?_⟩
  rw [← lift_compress, compress_lift]

theorem bijection (L : ℕ) : Set.BijOn (liftState (L := L)) densMats (restricted L) := by
  refine ⟨fun _ h => lift_mem h, ?_, ?_⟩
  · intro ρ _ σ _ he
    simpa only [compress_lift] using congrArg (compress (L := L)) he
  intro Γ h
  have he := (lift_compress Γ).trans h.2
  exact ⟨compress Γ, ⟨h.1.1.conjTranspose_mul_mul_same _,
    by rw [← trace_lift, he, h.1.2]⟩, he⟩

def Matches (A : FockOp (L + L)) (B : FockOp L) := A * embed L = embed L * B

variable {A C : FockOp (L + L)} {B D : FockOp L}

theorem expectation (h : Matches A B) (ρ : FockOp L) :
    (liftState ρ * A).trace = (ρ * B).trace := by
  rw [trace_mul_comm, liftState, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h,
    Matrix.mul_assoc (embed L) B ρ]
  exact (trace_lift _).trans (trace_mul_comm _ _)

lemma Matches.add (h : Matches A B) (k : Matches C D) : Matches (A+C) (B+D) := by
  unfold Matches at *
  rw [Matrix.add_mul, Matrix.mul_add, h, k]

lemma Matches.mul (h : Matches A B) (k : Matches C D) : Matches (A*C) (B*D) := by
  unfold Matches at *
  rw [Matrix.mul_assoc, k, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

lemma Matches.smul (h : Matches A B) (z : ℂ) : Matches (z • A) (z • B) := by
  unfold Matches at *
  rw [Matrix.smul_mul, Matrix.mul_smul, h]

lemma Matches.sum {ι : Type*} [Fintype ι] {F : ι → FockOp (L + L)} {G : ι → FockOp L}
    (h : ∀ i, Matches (F i) (G i)) : Matches (∑ i, F i) (∑ i, G i) := by
  unfold Matches at *
  rw [Matrix.sum_mul, Matrix.mul_sum]
  simp_rw [h]

lemma match_pair (i : Fin L) : Matches (pair i) (lower i) := destroy i

lemma match_create (i : Fin L) : Matches (pair i)ᴴ (lower i)ᴴ := by
  simpa only [Matches, pair, ann, conjTranspose_mul, conjTranspose_conjTranspose] using create i

lemma match_density (i : Fin L) :
    Matches ((1/2 : ℂ) • charge i) (occupation i) := by
  have h : Matches (charge i) ((2 : ℂ) • occupation i) := charge_eq i
  simpa [smul_smul] using h.smul (1/2)

end

end DFT.Lattice.Bridge.HardCore
