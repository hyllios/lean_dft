/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Polynomial.ParametricDivision
import ForMathlib.Analysis.Polynomial.TarskiQuery

/-!
# Sturm–Tarski queries with parameters

## Main results

* `Family.query` makes every real root sign query a finite decision tree
  of polynomial tests on the parameters.
-/

noncomputable section

namespace Semialgebraic.Family

open Polynomial Polynomial.RootIndex SignType

variable {E : Type} [AddCommGroup E] [Module ℝ E] {p q : E → ℝ[X]}

lemma bottom_simple (hp : Family p) : Simple (fun x => bottom (p x)) := by
  refine (hp.leading.sign_simple.map₂ hp.natDegree
    (fun s n => s * sign ((-1 : ℝ) ^ n))).congr ?_
  intro x
  rw [bottom, leadingCoeff_comp (by simp), sign_mul]
  simp

private lemma boundary (hp : Family p) :
    Simple (fun x => val (sign (p x).leadingCoeff) - val (bottom (p x))) :=
  hp.leading.sign_simple.map₂ hp.bottom_simple (fun a b => val a - val b)

private lemma partial_index (n : ℕ) (hp : Family p) (hq : Family q) :
    ∃ r : E → ℝ, Simple r ∧ ∀ x, (p x).degree < n → r x = index (p x) (q x) := by
  induction n generalizing p q with
  | zero =>
    refine ⟨_, .const 0, fun x hx => ?_⟩
    by_cases h : p x = 0
    · simp [index, h]
    have := (natDegree_lt_iff_degree_lt h).2 hx
    omega
  | succ n ih =>
    have hr := hq.remainder hp
    obtain ⟨f, hf, he⟩ := ih hr hp
    refine ⟨_, Simple.ite hp.zero_test (.const 0)
      ((hp.mul hr).boundary.map₂ hf (· - ·)), fun x hx => ?_⟩
    split
    · rename_i h
      simp [index, h]
    · rename_i h
      have hd : (p x).natDegree ≤ n :=
        Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).2 hx)
      have ht := (degree_mod_lt (q x) h).trans_le (natDegree_le_iff_degree_le.mp hd)
      rw [he x ht, index_mod (p x) (q x)]
      linarith [reciprocity (p x) (q x % p x)]

theorem index_simple (hp : Family p) (hq : Family q) :
    Simple (fun x => index (p x) (q x)) := by
  obtain ⟨n, hn⟩ := hp.bounded
  obtain ⟨r, hr, he⟩ := partial_index (n + 1) hp hq
  exact hr.congr fun x => he _ ((natDegree_le_iff_degree_le.mp (hn x)).trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)))

/-- The sum of test signs over distinct real roots is piecewise constant on a finite
partition described by polynomial inequalities in the parameters. -/
theorem query (hp : Family p) (hq : Family q) :
    Simple (fun x => ∑ y ∈ zeros (p x), val (sign ((q x).eval y))) := by
  refine ((hp.index_simple (hp.deriv.mul hq)).map (· / 2)).congr ?_
  intro x
  rw [sturm_tarski]
  ring

end Semialgebraic.Family
