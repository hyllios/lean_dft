/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Current.Reduction
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Response to a source and sink at two sites

For a Hermitian matrix with a simple constant ground mode,
pin one site to make the static linear solve invertible.

## Main results

* `solve` proves existence and uniqueness in the pinned gauge.
* `drop` proves positivity and reality of the response.
-/

namespace DFT.Lattice.Bridge.Current

noncomputable section
open Matrix
open scoped ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {p q : V} {K : Matrix V V ℂ} {x : V → ℂ}

def source (p q : V) : V → ℂ := Pi.single p 1 - Pi.single q 1

lemma source_left (p q : V) (v : V → ℂ) : source p q ⬝ᵥ v = v p - v q := by
  simp [source, sub_dotProduct]

lemma source_right (p q : V) (v : V → ℂ) : star v ⬝ᵥ source p q = conj (v p - v q) := by
  simp [source, dotProduct_sub]

omit [Fintype V] in
lemma source_real (p q : V) : star (source p q) = source p q := by
  ext i
  by_cases hi : i = p <;> by_cases hj : i = q <;> simp [source, Pi.single_apply, hi, hj]

omit [DecidableEq V] in
lemma duality (h : K.IsHermitian) (v w : V → ℂ) :
    star v ⬝ᵥ K *ᵥ w = star (K *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec, h.eq]

omit [DecidableEq V] in
lemma constant_form (h : Valid K) (z : ℂ) : form K (fun _ => z) = 0 := by
  have he : (fun _ : V => z) = z • (1 : V → ℂ) := by ext; simp
  rw [form, he, mulVec_smul, h.2.1, smul_zero, dotProduct_zero, Complex.zero_re]

omit [DecidableEq V] in
lemma nonnegative (h : Valid K) (v : V → ℂ) : 0 ≤ form K v := by
  by_cases hv : ∃ z, ∀ i, v i = z
  · obtain ⟨z,hz⟩ := hv
    rw [funext hz, constant_form h]
  exact (h.2.2 _ hv).le

def pin (K : Matrix V V ℂ) (p : V) : (V → ℂ) →ₗ[ℂ] (V → ℂ) where
  toFun v := K *ᵥ v + v p • Pi.single p 1
  map_add' v w := by rw [mulVec_add, Pi.add_apply, add_smul]; abel
  map_smul' z v := by simp [mulVec_smul, smul_add, smul_smul]

lemma pin_apply (K : Matrix V V ℂ) (p : V) (v : V → ℂ) :
    pin K p v = K *ᵥ v + v p • Pi.single p 1 := rfl

lemma pin_zero (h : Valid K) (p : V) (v : V → ℂ) :
    (1 : V → ℂ) ⬝ᵥ pin K p v = v p := by
  have he := duality h.1 1 v
  rw [star_one, h.2.1, star_zero, zero_dotProduct] at he
  rw [pin_apply]
  rw [dotProduct_add, he, zero_add, dotProduct_smul, dotProduct_single_one, Pi.one_apply,
    smul_eq_mul, mul_one]

theorem solve (h : Valid K) (p q : V) : ∃! x : V → ℂ, K *ᵥ x = source p q ∧ x p = 0 := by
  have hi : Function.Injective (pin K p) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro v hv
    have hz := pin_zero h p v
    rw [hv, dotProduct_zero] at hz
    rw [pin_apply] at hv
    rw [← hz, zero_smul, add_zero] at hv
    have he : ∃ z, ∀ i, v i = z := by
      by_contra hn
      have hh := h.2.2 v hn
      rw [form, hv, dotProduct_zero, Complex.zero_re] at hh
      exact lt_irrefl _ hh
    obtain ⟨z,he⟩ := he
    exact funext fun i => (he i).trans ((he p).symm.trans hz.symm)
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp hi (source p q)
  have he := pin_zero h p x
  rw [hx, dotProduct_comm, source_left, Pi.one_apply, Pi.one_apply, sub_self] at he
  refine ⟨x, ⟨?_,he.symm⟩, ?_⟩
  · rw [pin_apply] at hx
    rwa [← he, zero_smul, add_zero] at hx
  rintro y ⟨hy,hp⟩
  apply hi
  rw [hx]
  rw [pin_apply]
  rw [hp, zero_smul, add_zero, hy]

lemma nonconstant (h : Valid K) (hp : p ≠ q) (hx : K *ᵥ x = source p q) :
    ¬ ∃ z, ∀ i, x i = z := by
  rintro ⟨z,hz⟩
  have he : x = z • (1 : V → ℂ) := by ext i; simp [hz]
  rw [he, mulVec_smul, h.2.1, smul_zero] at hx
  have hh := congrFun hx p
  simp [source, hp] at hh

theorem drop (h : Valid K) (hp : p ≠ q) (hx : K *ᵥ x = source p q) :
    0 < form K x ∧ x p - x q = (form K x : ℂ) := by
  have he := duality h.1 x x
  rw [hx, source_right, source_real, source_left] at he
  refine ⟨h.2.2 _ (nonconstant h hp hx), ?_⟩
  rw [form, hx, source_right, he]
  apply Complex.ext
  · simp
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  rw [Complex.ofReal_im]
  linarith

end

end DFT.Lattice.Bridge.Current
