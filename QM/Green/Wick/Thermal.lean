/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.Wick.Pairings
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Wick expansion of an ordered thermal trace

A split field solves the matrix equation `ρ X = ρ Y + Y ρ`. Cyclicity of the trace then lets
one commute `Y` across the remaining fields using just their scalar anticommutators.

## Main results

* `trace_word_eq_diagramSum` expands every even field word into full fermionic pairings.
-/

namespace QM.Green.Wick

open Matrix

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Matrix product in the prescribed imaginary-time order. -/
noncomputable def word (X : ℕ → Matrix d d ℂ) (w : List ℕ) := (w.map X).prod

private def sign (s : Bool) : ℂ := if s then -1 else 1

private noncomputable def contract (C : ℕ → ℕ → ℂ) (E : List ℕ → ℂ) (i : ℕ) (js : List ℕ) :=
  ((partners i js).map fun (s, j, rest) => sign s * C i j * E rest).sum

private lemma sign_not (s : Bool) : sign (!s) = -sign s := by cases s <;> simp [sign]

private lemma contract_cons (C : ℕ → ℕ → ℂ) (E : List ℕ → ℂ) (i j : ℕ) (js : List ℕ)
    (hz : creator i = creator j → C i j = 0) :
    contract C E i (j :: js) = C i j * E js - contract C (fun rest => E (j :: rest)) i js := by
  have hn : ∀ l : List (Bool × ℕ × List ℕ),
      (l.map (fun (s, k, rest) => sign (!s) * C i k * E (j :: rest))).sum =
      -(l.map (fun (s, k, rest) => sign s * C i k * E (j :: rest))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
      rcases hd with ⟨s, k, rest⟩
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
      simp [sign_not, add_comm]
  by_cases h : creator i = creator j
  · simp [contract, partners, h, hz h, List.map_map, Function.comp_def, hn]
  · simp [contract, partners, h, List.map_map, Function.comp_def, hn,
      show sign false = 1 from rfl, sub_eq_add_neg]

private lemma word_cons (X : ℕ → Matrix d d ℂ) (i : ℕ) (js : List ℕ) :
    word X (i :: js) = X i * word X js := by simp [word]

private lemma commute_word (X Y : ℕ → Matrix d d ℂ) (C : ℕ → ℕ → ℂ)
    (car : ∀ i j, Y i * X j + X j * Y i = C i j • 1)
    (hz : ∀ i j, creator i = creator j → C i j = 0) (i : ℕ) (js : List ℕ)
    (P : Matrix d d ℂ) :
    trace (P * Y i * word X js) = contract C (fun l => trace (P * word X l)) i js +
      (-1 : ℂ) ^ js.length * trace (P * word X js * Y i) := by
  induction js generalizing P with
  | nil => simp [contract, partners, word]
  | cons j js ih =>
    have step : P * Y i * (X j * word X js) =
        C i j • (P * word X js) - P * X j * Y i * word X js := by
      rw [← mul_assoc, mul_assoc P, eq_sub_of_add_eq (car i j), Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← mul_assoc]
    rw [word_cons, step, trace_sub, trace_smul, ih (P * X j), contract_cons _ _ _ _ _ (hz i j)]
    simp only [word_cons, ← Matrix.mul_assoc, smul_eq_mul, List.length_cons, pow_succ]
    ring

private lemma partners_length {i : ℕ} {js : List ℕ} {a : Bool × ℕ × List ℕ}
    (h : a ∈ partners i js) : a.2.2.length + 1 = js.length := by
  induction js generalizing a with
  | nil => simp [partners] at h
  | cons j js ih =>
    rw [partners] at h
    split at h
    · obtain ⟨⟨s, k, rest⟩, hm, rfl⟩ := List.mem_map.mp h
      simpa using ih hm
    · rcases List.mem_cons.mp h with rfl | h
      · simp
      · obtain ⟨⟨s, k, rest⟩, hm, rfl⟩ := List.mem_map.mp h
        simpa using ih hm

private lemma sum_step (C : ℕ → ℕ → ℂ) (n i : ℕ) (js : List ℕ) :
    diagramSum C (pairings (n + 1) (i :: js)) =
      contract C (fun rest => diagramSum C (pairings n rest)) i js := by
  have hw (s : Bool) (j : ℕ) (p : Diagram) :
      (Diagram.mk (s ^^ p.odd) ((i, j) :: p.edges)).weight C =
      (sign s * C i j) * p.weight C := by
    rcases p with ⟨t, edges⟩
    cases s <;> cases t <;> simp [Diagram.weight, sign]
  unfold diagramSum contract
  rw [pairings]
  induction partners i js with
  | nil => simp
  | cons a l ih =>
    rcases a with ⟨s, j, rest⟩
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def, hw, List.sum_map_mul_left, ih]

/-- A normalized thermal trace with a KMS split and scalar CAR is the signed Wick pairing sum.
The empty word and arbitrary repeated orbital labels are included. -/
theorem trace_word_eq_diagramSum (ρ : Matrix d d ℂ) (hρ : trace ρ = 1)
    (X Y : ℕ → Matrix d d ℂ) (C : ℕ → ℕ → ℂ)
    (kms : ∀ i, ρ * X i = ρ * Y i + Y i * ρ)
    (car : ∀ i j, Y i * X j + X j * Y i = C i j • 1)
    (hz : ∀ i j, creator i = creator j → C i j = 0)
    (n : ℕ) (w : List ℕ) (len : w.length = 2 * n) :
    trace (ρ * word X w) = diagramSum C (pairings n w) := by
  induction n generalizing w with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp (by simpa using len)
    subst w
    simp [diagramSum, pairings, word, Diagram.weight, hρ]
  | succ n ih =>
    cases w with
    | nil => simp at len
    | cons i js =>
      have hp : js.length = 2 * n + 1 := by simp only [List.length_cons] at len; omega
      have he := commute_word X Y C car hz i js ρ
      rw [hp, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul] at he
      rw [word_cons, ← mul_assoc, kms, Matrix.add_mul, trace_add,
        ← trace_mul_cycle ρ (word X js) (Y i), he, ← sub_eq_add_neg, sub_add_cancel, sum_step]
      apply congrArg List.sum
      apply List.map_congr_left
      rintro ⟨s, j, rest⟩ hm
      have hlen := partners_length hm
      change rest.length + 1 = js.length at hlen
      exact congrArg (sign s * C i j * ·) (ih rest (by omega))

end QM.Green.Wick
