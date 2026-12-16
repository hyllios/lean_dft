/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.LocalData

/-!
# Local mode phases preserve completion

Rephase the four fermion modes separately. In doubled space the
particle and hole phases must be conjugate. On each site it suffices
to rotate the down spin to recover the phase of a measured amplitude.

## Main results

* `Projector.rephase` gives the conjugated generalized projector.
* `LocalData.rephase` transforms both onsite amplitudes.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Matrix QM.ManyBody ComplexConjugate

abbrev Phases := Fin 4 → ℂ

def rotateN (s : Phases) (γ : Mat) : Mat :=
  Matrix.of fun i j => conj (s i) * γ i j * s j

def rotateA (s : Phases) (α : Mat) : Mat :=
  Matrix.of fun i j => s i * α i j * s j

def gauge (s : Phases) : Doubled := diagonal (Sum.elim (fun i => conj (s i)) s)

variable {s : Phases} {γ α : Mat}

lemma unit_phase (u : ℂ) (h : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

lemma gauge_unit (hs : ∀ i, ‖s i‖ = 1) : (gauge s)ᴴ * gauge s = 1 := by
  rw [gauge, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    cases i <;> simp [unit_phase _ (hs _), mul_comm]
  · simp [h]

lemma gauge_action (hs : ∀ i, ‖s i‖ = 1) (γ α : Mat) :
    nambuMatrix (rotateN s γ) (rotateA s α) =
      gauge s * nambuMatrix γ α * (gauge s)ᴴ := by
  ext i j
  rw [gauge, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  cases i <;> cases j <;> norm_num [nambuMatrix, rotateN, rotateA, Matrix.one_apply]
  all_goals try ring1
  split
  · subst_vars
    rw [mul_sub, sub_mul, mul_one, unit_phase _ (hs _)]
    ring
  · ring

theorem Projector.rephase (h : Projector γ α) (hs : ∀ i, ‖s i‖ = 1) :
    Projector (rotateN s γ) (rotateA s α) := by
  refine ⟨?_,?_,?_⟩
  · ext i j
    have hc : conj (γ j i) = γ i j := h.herm.apply i j
    simp [rotateN, hc]
    ring
  · ext i j
    simp [rotateA, h.antisymm i j]
    ring
  rw [gauge_action hs]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (gauge s)ᴴ, gauge_unit hs, Matrix.one_mul,
    ← Matrix.mul_assoc (nambuMatrix γ α), h.idem]

theorem LocalData.rephase {p q : ℝ} {a b : ℂ} (h : LocalData γ α p q a b)
    (hs : ∀ i, ‖s i‖ = 1) :
    LocalData (rotateN s γ) (rotateA s α) p q (s 1 * a * s 0) (s 3 * b * s 2) := by
  have he (i : Fin 4) (x : ℂ) : conj (s i) * x * s i = x := by
    rw [mul_comm (conj (s i)), mul_assoc, mul_comm (conj (s i)), unit_phase _ (hs _), mul_one]
  constructor <;> simp [rotateN, rotateA, h.a₀, h.a₁, h.a₂, h.b₀, h.b₁, h.b₂,
    h.siteA,h.siteB,he]

end

end DFT.Lattice.Bridge.Onsite
