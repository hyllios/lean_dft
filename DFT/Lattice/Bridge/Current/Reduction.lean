/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Peierls

/-!
# Congruence by a full-support one-electron orbital

The transformed Hamiltonian has the constant vector as
ground vector. Its bond entries carry the physical current
and the real bond energy.

## Main results

* `simple_iff` transfers simplicity and the eigenvalue equation.
* `realization` constructs the inverse for any chosen full-support orbital.
-/

namespace DFT.Lattice.Bridge.Current

noncomputable section
open Matrix
open scoped ComplexConjugate

variable {V : Type*} [Fintype V]

def form (H : Matrix V V ℂ) (u : V → ℂ) := (star u ⬝ᵥ H *ᵥ u).re

def Simple (H : Matrix V V ℂ) (u : V → ℂ) : Prop :=
  H.IsHermitian ∧ H *ᵥ u = 0 ∧ ∀ v, (¬ ∃ z : ℂ, v = z • u) → 0 < form H v

def Strict (K : Matrix V V ℂ) : Prop :=
  ∀ v, (¬ ∃ z : ℂ, ∀ i, v i = z) → 0 < form K v

def Valid (K : Matrix V V ℂ) : Prop :=
  K.IsHermitian ∧ K *ᵥ 1 = 0 ∧ Strict K

def weighted (H : Matrix V V ℂ) (u : V → ℂ) : Matrix V V ℂ :=
  fun i j => conj (u i) * H i j * u j

def realize (K : Matrix V V ℂ) (u : V → ℂ) : Matrix V V ℂ :=
  fun i j => K i j / (conj (u i) * u j)

variable {u : V → ℂ} (hu : ∀ i, u i ≠ 0) {H K : Matrix V V ℂ}

omit [Fintype V] in
lemma weighted_hermitian (h : H.IsHermitian) (u : V → ℂ) : (weighted H u).IsHermitian := by
  ext i j
  simp only [weighted, conjTranspose_apply, star_mul, starRingEnd_apply,
    star_star, h.apply i j]
  ring

omit [Fintype V] in
lemma realize_hermitian (h : K.IsHermitian) (u : V → ℂ) : (realize K u).IsHermitian := by
  ext i j
  simp only [realize, conjTranspose_apply, star_div₀, star_mul, starRingEnd_apply,
    star_star, h.apply i j]

lemma weighted_apply (H : Matrix V V ℂ) (u v : V → ℂ) (i : V) :
    (weighted H u *ᵥ v) i = conj (u i) * (H *ᵥ (u * v)) i := by
  simp only [mulVec, dotProduct, weighted, Pi.mul_apply, Finset.mul_sum, mul_assoc]

lemma weighted_form (H : Matrix V V ℂ) (u v : V → ℂ) :
    form (weighted H u) v = form H (u * v) := by
  simp only [form, dotProduct, Pi.star_apply, Pi.mul_apply, star_mul, weighted_apply,
    starRingEnd_apply, mul_assoc]

include hu

omit [Fintype V] in
lemma weighted_realize (K : Matrix V V ℂ) : weighted (realize K u) u = K := by
  ext i j
  simp only [weighted, realize]
  have hi := hu i
  have hj := hu j
  have hc : conj (u i) ≠ 0 := by simpa using hi
  field_simp

omit [Fintype V] in
lemma realize_weighted (H : Matrix V V ℂ) : realize (weighted H u) u = H := by
  ext i j
  simp only [weighted, realize]
  have hi := hu i
  have hj := hu j
  have hc : conj (u i) ≠ 0 := by simpa using hi
  field_simp

theorem simple_iff : Simple H u ↔ Valid (weighted H u) := by
  constructor
  · rintro ⟨hh,hz,hs⟩
    refine ⟨weighted_hermitian hh u, ?_, ?_⟩
    · ext i
      simp only [weighted_apply, mul_one, hz, Pi.zero_apply, mul_zero]
    intro v hv
    rw [weighted_form]
    apply hs
    rintro ⟨z, he⟩
    refine hv ⟨z, fun i => ?_⟩
    apply mul_left_cancel₀ (hu i)
    simpa only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_comm z] using congrFun he i
  rintro ⟨hh,hz,hs⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← realize_weighted hu H]
    exact realize_hermitian hh u
  · ext i
    have hc : conj (u i) ≠ 0 := by simpa using hu i
    have he := congrFun hz i
    rw [weighted_apply, mul_one, Pi.zero_apply] at he
    exact (mul_eq_zero.mp he).resolve_left hc
  intro v hv
  let w := fun i => v i / u i
  have he : u * w = v := funext fun i => mul_div_cancel₀ _ (hu i)
  rw [← he, ← weighted_form]
  apply hs
  rintro ⟨z, hw⟩
  refine hv ⟨z, ?_⟩
  rw [← he]
  ext i
  rw [Pi.mul_apply, hw, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem realization : Simple (realize K u) u ↔ Valid K := by
  rw [simple_iff hu, weighted_realize hu]

end

end DFT.Lattice.Bridge.Current
