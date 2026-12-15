/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Pairing.ModeAlgebra

/-!
# Projecting onto the common kernel of fermionic modes

## Main results

* `empty_modes` computes the degeneracy of simultaneous empty modes by
  successively projecting out occupied states.
-/

namespace QM.ManyBody.Nambu
open Matrix
open scoped ComplexOrder
noncomputable section

variable {M : ℕ}
local notation "I" => Fin M ⊕ Fin M
local notation "Op" => FockOp M
local notation "Vec" => Finset (Fin M) → ℂ

variable {V : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ}
  (hu : V ∈ unitaryGroup (Fin M ⊕ Fin M) ℂ)

private lemma nil {A : Op} (h : A * A + A * A = 0) : A * A = 0 := by
  have he := congrArg (fun B => (2⁻¹ : ℂ) • B) h
  rw [← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0), smul_zero] at he
  exact he

private lemma comm {A B : Op} (ha : A * B + B * A = 0)
    (hb : Aᴴ * B + B * Aᴴ = 0) : Commute (Aᴴ * A) B := by
  change Aᴴ * A * B = B * (Aᴴ * A)
  rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_left ha, Matrix.mul_neg,
    ← Matrix.mul_assoc, eq_neg_of_add_eq_zero_left hb, Matrix.neg_mul, neg_neg,
    Matrix.mul_assoc]

private lemma halve {A P : Op} (ha : Aᴴ * A + A * Aᴴ = 1) (hp : Commute P A) :
    2 * (P * (A * Aᴴ)).trace = P.trace := by
  have he := congrArg (fun B : Op => trace (P * B)) ha
  rw [Matrix.mul_add, trace_add, Matrix.mul_one, ← Matrix.mul_assoc,
    trace_mul_comm _ A, ← Matrix.mul_assoc, ← hp.eq, Matrix.mul_assoc] at he
  exact (two_mul _).trans he

include hu in
lemma empty_induction (C : Finset (I) → Op → Prop) (h0 : C ∅ 1)
    (step : ∀ (i : I) (s : Finset (I)) (P : Op), i ∉ s → C s P →
      Commute P (mode V i) → C (insert i s) (P * (mode V i * (mode V i)ᴴ)))
    (s : Finset (I))
    (hs : ∀ i ∈ s, ∀ j ∈ s, overlap V i j = 0) :
    ∃ P : Op, C s P ∧ P.IsHermitian ∧ (2 : ℂ) ^ s.card * P.trace = 2 ^ M ∧
      (∀ i ∈ s, mode V i * P = 0) ∧
      (∀ x : Vec, (∀ i ∈ s, mode V i *ᵥ x = 0) → P *ᵥ x = x) ∧
      (∀ j ∉ s, (∀ i ∈ s, overlap V i j = 0) → Commute P (mode V j)) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, h0, isHermitian_one, by simp, by simp, by simp, fun _ _ _ => Commute.one_left _⟩
  | @insert i s hi ih =>
    obtain ⟨P, hC, hh, ht, hk, hf, hc⟩ := ih (fun a ha b hb =>
      hs a (by simp [ha]) b (by simp [hb]))
    let A := mode V i
    have hu' : Aᴴ * A + A * Aᴴ = 1 := by simpa [A] using mixed hu i i
    have hp : Commute P A := hc i hi (fun a ha => hs a (by simp [ha]) i (by simp))
    have hadd : A * Aᴴ = 1 - Aᴴ * A := by rw [← hu']; abel
    have hpa : Commute P Aᴴ := by
      have he : Commute Pᴴ Aᴴ := hp.star_star
      rwa [hh.eq] at he
    have he := hp.mul_right hpa
    refine ⟨P * (A * Aᴴ), step i s P hi hC hp, ?_, ?_, ?_, ?_, ?_⟩
    · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hh.eq, he.eq]
    · rw [Finset.card_insert_of_notMem hi, pow_succ, mul_assoc, halve hu' hp, ht]
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · change A * _ = 0
        have hn : A * A = 0 := nil (by
          rw [show A = mode V a from rfl, anticommutator, hs a (by simp) a (by simp), zero_smul])
        rw [← Matrix.mul_assoc, ← hp.eq, Matrix.mul_assoc, ← Matrix.mul_assoc A, hn,
          Matrix.zero_mul, Matrix.mul_zero]
      · rw [← Matrix.mul_assoc, hk a ha, Matrix.zero_mul]
    · intro x hx
      have hi' : A *ᵥ x = 0 := hx i (by simp)
      rw [← mulVec_mulVec, hadd, sub_mulVec, one_mulVec, ← mulVec_mulVec, hi',
        mulVec_zero, sub_zero, hf x (fun a ha => hx a (by simp [ha]))]
    · intro j hj hj'
      rw [Finset.mem_insert, not_or] at hj
      rw [hadd]
      apply Commute.mul_left (hc j hj.2 fun a ha => hj' a (by simp [ha]))
      apply Commute.sub_left (Commute.one_left _)
      apply comm
      · rw [show A = mode V i from rfl, anticommutator, hj' i (by simp), zero_smul]
      · simpa [A, Ne.symm hj.1] using mixed hu i j

include hu in
/-- Each extra independent annihilator halves the trace of the common kernel. -/
theorem empty_modes (s : Finset (I))
    (hs : ∀ i ∈ s, ∀ j ∈ s, overlap V i j = 0) :
    ∃ P : Op, P.IsHermitian ∧ P * P = P ∧ (2 : ℂ) ^ s.card * P.trace = 2 ^ M ∧
      (∀ i ∈ s, mode V i * P = 0) ∧
      (∀ x : Vec, (∀ i ∈ s, mode V i *ᵥ x = 0) → P *ᵥ x = x) := by
  obtain ⟨P, _, hh, ht, hk, hf, _⟩ :=
    empty_induction hu (fun _ _ => True) trivial (by intros; trivial) s hs
  refine ⟨P, hh, mulVec_injective ?_, ht, hk, hf⟩
  funext x
  rw [← mulVec_mulVec]
  exact hf _ fun i hi => by rw [mulVec_mulVec, hk i hi, zero_mulVec]

end
end QM.ManyBody.Nambu
