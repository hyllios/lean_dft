/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.SCF.Roothaan

/-!
# A Roothaan two-cycle at the gap bound

## Main results

* `roothaan_two_cycle_at_gap` exhibits a repulsive two-particle system where
  the Fock Lipschitz bound equals the gap and the two parity limits differ.
-/

namespace QM.ManyBody
noncomputable section

open Matrix
open scoped ComplexOrder Matrix.Norms.Frobenius
local notation "Orb" => Fin 4
local notation "Mat4" => Matrix Orb Orb ℂ

namespace RoothaanCycle

-- The two pairs of orbitals are {0, 2} and {1, 3}.
private def partner (i : Orb) := i + 2
private lemma inv : ∀ i, partner (partner i) = i := by decide
private lemma ne : ∀ i, partner i ≠ i := by decide

private def repulsion : Matrix (Orb × Orb) (Orb × Orb) ℂ :=
  diagonal fun ij => if ij.1 = partner ij.2 then 1 else 0

private lemma entry (i a k b : Orb) :
    repulsion (i, a) (k, b) = if i = k then if a = b then
      (if i = partner a then 1 else 0) else 0 else 0 := by
  by_cases h : i = k <;> simp [repulsion, diagonal_apply, h]

private lemma symmetry (i a k b : Orb) : repulsion (a, i) (b, k) = repulsion (i, a) (k, b) := by
  have he : b = partner k ↔ k = partner b := by
    constructor <;> rintro rfl <;> rw [inv]
  by_cases hi : i = k <;> by_cases ha : a = b <;> simp [entry, he, hi, ha]

private lemma fock_entry (D : Mat4) (a b : Orb) :
    fockMat 0 repulsion D a b =
      (if a = b then D (partner a) (partner a) else 0) -
      (if b = partner a then D b a else 0) := by
  have h (i k : Orb) :
      repulsion (i, a) (k, b) + repulsion (a, i) (b, k) -
        repulsion (i, a) (b, k) - repulsion (a, i) (k, b) =
          2 * (repulsion (i, a) (k, b) - repulsion (i, a) (b, k)) := by
    rw [symmetry i a k b, symmetry i a b k]
    ring
  simp only [fockMat, Matrix.of_apply, Matrix.zero_apply, zero_add, h, mul_assoc,
    ← Finset.mul_sum, inv_mul_cancel_left₀ (by norm_num : (2 : ℂ) ≠ 0)]
  simp only [sub_mul, Finset.sum_sub_distrib]
  by_cases hab : a = b <;>
    simp [entry, ite_mul, hab, Finset.sum_ite_eq, Finset.sum_ite_eq']

private lemma lipschitz (A B : Mat4) :
    ‖fockMat 0 repulsion A - fockMat 0 repulsion B‖ ≤ ‖A - B‖ := by
  let e : Equiv.Perm Orb := ⟨partner, partner, inv, inv⟩
  have bound (i j : Orb) :
      ‖(fockMat 0 repulsion A - fockMat 0 repulsion B) i j‖ ≤ ‖(A - B) (e i) (e j)‖ := by
    change _ ≤ ‖(A - B) (partner i) (partner j)‖
    by_cases h : i = j
    · subst j
      simp [fock_entry, (ne i).symm]
    by_cases h' : j = partner i
    · subst j
      simpa [fock_entry, h, inv, neg_add_eq_sub] using
        (norm_sub_rev (B (partner i) i) (A (partner i) i)).le
    simp [fock_entry, h, h']
  rw [frobenius_norm_def, frobenius_norm_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  simp only [Real.rpow_two]
  calc
    _ ≤ ∑ i, ∑ j, ‖(A - B) (e i) (e j)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (bound i j) 2
    _ = _ := by
      rw [← Equiv.sum_comp e (fun i => ∑ j, ‖(A - B) i j‖ ^ 2)]
      exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp e (fun j => ‖(A - B) (e i) j‖ ^ 2)

private def occupied (S : Finset Orb) : Mat4 :=
  diagonal fun i => if i ∈ S then 1 else 0

private lemma swap (S T : Finset Orb) (ht : T.card = 2)
    (hc : ∀ i, i ∈ T ↔ i ∉ S) (hp : ∀ i, partner i ∈ S ↔ i ∈ S) :
    RoothaanStep 0 repulsion 2 1 (occupied S) (occupied T) := by
  have he : fockMat 0 repulsion (occupied S) = occupied S := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [fock_entry, occupied, hp, (ne i).symm]
    · simp [fock_entry, occupied, h, Ne.symm h]
  refine ⟨1, fun i => if i ∈ S then 1 else 0, T, 0, ht, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [(hc i).mp hi]
  · intro i hi
    simp [hc] at hi
    simp [hi]
  · rw [he]
    simp [occupied, apply_ite Complex.ofReal]
  · change occupied T = Unitary.conjStarAlgAut ℂ Mat4 1 (occupied T)
    simp

end RoothaanCycle

open RoothaanCycle in
/-- A positive semidefinite interaction with Fock variation bounded by the gap
can produce a genuine two-cycle on rank-two projectors. -/
theorem roothaan_two_cycle_at_gap :
    ∃ (V : Matrix (Orb × Orb) (Orb × Orb) ℂ) (P Q : Mat4), V.PosSemidef ∧
      (∀ A B, ‖fockMat 0 V A - fockMat 0 V B‖ ≤ ‖A - B‖) ∧
      P ≠ Q ∧ RoothaanStep 0 V 2 1 P Q ∧ RoothaanStep 0 V 2 1 Q P := by
  refine ⟨repulsion, occupied {0, 2}, occupied {1, 3}, ?_, lipschitz, ?_,
    swap _ _ (by decide) (by decide) (by decide),
    swap _ _ (by decide) (by decide) (by decide)⟩
  · exact PosSemidef.diagonal fun ij => by split <;> simp
  · intro h
    have hh := congrArg (fun A : Mat4 => A 0 0) h
    simp [occupied] at hh

end
end QM.ManyBody
