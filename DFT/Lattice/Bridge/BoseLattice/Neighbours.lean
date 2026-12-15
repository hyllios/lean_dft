/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.BigOperators.Fin

/-!
# An undepleted site constrains its neighbours

## Main results

* `cancellation` excludes a net fluctuation from adjacent sites at a site with zero depletion.
* `dimer` and `square` specialize the obstruction to one and two neighbours.

The centered operators act on a common invariant domain containing the eigenvector.
No completeness of the domain or simplicity of the eigenvalue is assumed.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Onsite

open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Centered annihilation and creation operators on their common invariant domain.
Only the two displayed commutators enter the obstruction. -/
structure Modes (ι E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  b : ι → Module.End ℂ E
  c : ι → Module.End ℂ E
  commute : ∀ i j x, b i (b j x) = b j (b i x)
  same : ∀ i x, b i (c i x) = c i (b i x) + x
  other : ∀ i j, i ≠ j → ∀ x, b i (c j x) = c j (b i x)

variable (M : Modes ι E) (h : Matrix ι ι ℂ) (z s : ι → ℂ) (ψ : E)

/-- Onsite pair and source terms after centering. The pair coefficient includes the half. -/
def localTerm (j : ι) :=
  z j • M.c j (M.c j ψ) + conj (z j) • M.b j (M.b j ψ) +
    s j • M.c j ψ + conj (s j) • M.b j ψ

variable [Fintype ι]

/-- Row of the normal field applied to the fluctuation vectors. -/
def row (i : ι) := ∑ j, h i j • M.b j ψ

/-- Centered quadratic Hamiltonian, omitting a scalar. -/
def ham := ∑ j, (M.c j (row M h ψ j) + localTerm M z s ψ j)

lemma kill_row {i : ι} (hi : M.b i ψ = 0) (j : ι) :
    M.b i (row M h ψ j) = 0 := by
  simp [row, map_sum, M.commute i, hi]

lemma kill_ham {i : ι} (hi : M.b i ψ = 0) :
    M.b i (ham M h z s ψ) =
      row M h ψ i + (z i • (M.c i ψ + M.c i ψ) + s i • ψ) := by
  rw [ham, map_sum, Finset.sum_eq_single i]
  · simp [localTerm, M.same, kill_row M h ψ hi, hi]
  · intro j _ hj
    simp [localTerm, M.other i j hj.symm, M.commute i, kill_row M h ψ hi, hi]
  · simp

/-- Centering is in the state under test, and the shifted energy can be arbitrary. -/
structure Stationary : Prop where
  unit : ‖ψ‖ = 1
  centered : ∀ j, ⟪ψ, M.b j ψ⟫_ℂ = 0
  eigen : ∃ a : ℂ, ham M h z s ψ = a • ψ

variable {M h z s ψ}

/-- With onsite pairing, fluctuations entering an undepleted site must cancel. -/
theorem cancellation (hs : Stationary M h z s ψ) {i : ι} (hd : ‖M.b i ψ‖ ^ 2 = 0) :
    z i = 0 ∧ s i = 0 ∧ row M h ψ i = 0 := by
  have hi : M.b i ψ = 0 := by simpa using hd
  have hn : ψ ≠ 0 := norm_ne_zero_iff.mp (by rw [hs.unit]; exact one_ne_zero)
  obtain ⟨a, ha⟩ := hs.eigen
  have hv := (kill_ham M h z s ψ hi).symm
  rw [ha, map_smul, hi, smul_zero] at hv
  have hz : z i = 0 := by
    have hh := congrArg (M.b i) hv
    simp only [map_add, kill_row M h ψ hi, map_smul, M.same, hi, map_zero,
      zero_add, smul_zero, add_zero, smul_add, ← add_smul] at hh
    simpa [hn, ← two_mul] using hh
  rw [hz, zero_smul, zero_add] at hv
  have he : s i = 0 := by
    have hh := congrArg (fun x ↦ ⟪ψ, x⟫_ℂ) hv
    simpa [row, inner_add_right, inner_sum, inner_smul_right, hs.centered,
      inner_self_eq_norm_sq_to_K, hs.unit] using hh
  exact ⟨hz, he, by simpa [he] using hv⟩

/-- A nonzero bond propagates zero depletion on a dimer. -/
theorem dimer {M : Modes (Fin 2) E} {h : Matrix (Fin 2) (Fin 2) ℂ} {z s : Fin 2 → ℂ}
    (hs : Stationary M h z s ψ) (ht : h 0 1 ≠ 0) (hd : ‖M.b 0 ψ‖ ^ 2 = 0) :
    ‖M.b 1 ψ‖ ^ 2 = 0 := by
  have hi : M.b 0 ψ = 0 := by simpa using hd
  simpa [row, Fin.sum_univ_two, hi, ht] using (cancellation hs hd).2.2

/-- For a square only the two bonds from the undepleted site are needed. -/
theorem square {M : Modes (Fin 4) E} {h : Matrix (Fin 4) (Fin 4) ℂ} {z s : Fin 4 → ℂ}
    (hs : Stationary M h z s ψ) (ht : h 0 1 ≠ 0) (he : h 0 3 = h 0 1)
    (ho : h 0 2 = 0) (hd : ‖M.b 0 ψ‖ ^ 2 = 0) :
    ‖M.b 1 ψ‖ ^ 2 = ‖M.b 3 ψ‖ ^ 2 := by
  have hi : M.b 0 ψ = 0 := by simpa using hd
  have hv : M.b 1 ψ + M.b 3 ψ = 0 := by
    simpa [row, Fin.sum_univ_four, hi, he, ho, ← smul_add, ht] using (cancellation hs hd).2.2
  rw [eq_neg_of_add_eq_zero_left hv, norm_neg]

end

end DFT.Lattice.Bridge.BoseLattice.Onsite
