/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Fin

/-!
# Spinless lattice fermions: configurations and occupations

`Conf M N`: `N`-element subsets of the sites `Fin M`; `occF i s`: occupation of site `i`.
-/

namespace QM.ManyBody

section


variable {M N : ℕ}

/-- Configurations of `N` spinless fermions on `M` sites. -/
abbrev Conf (M N : ℕ) := {s : Finset (Fin M) // s.card = N}

/-- Occupation numbers. -/
def occF (i : Fin M) (s : Conf M N) : ℝ := if i ∈ s.1 then 1 else 0

/-- The occupations of a configuration add up to `N`. -/
lemma sum_occF (s : Conf M N) : ∑ i, occF i s = (N : ℝ) := by
  simp [occF, Finset.sum_ite_mem, s.2]

end

end QM.ManyBody
