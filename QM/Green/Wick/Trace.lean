/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.Wick.Thermal
import QM.Green.Wick.Orbitals

/-!
# Thermal Wick theorem on finite fermionic Fock space

## Main results

* `free_trace_wick` evaluates the Gibbs trace of any even ordered word of time-evolved site
  fields in the free one-body Hamiltonian.
* `free_trace_wick_subword` applies it to the external line and any choice of quartic vertices.
-/

namespace QM.Green.Wick

open Matrix QM.ManyBody QM.Finite

variable {M : ℕ} {h : Matrix (Fin M) (Fin M) ℂ}

/-- The contraction kernel on the positions of a word of time-evolved site fields. -/
noncomputable def kernel (hh : h.IsHermitian) (β : ℝ) (i : ℕ → Fin M) (t : ℕ → ℝ)
    (p q : ℕ) := contraction hh β (creator p) (creator q) (i p) (i q) (t p) (t q)

/-- Field at a word position, in the interaction picture of the one-body Hamiltonian. -/
noncomputable def field (h : Matrix (Fin M) (Fin M) ℂ) (i : ℕ → Fin M) (t : ℕ → ℝ)
    (p : ℕ) := heisIm (oneBody h) (t p) (site (creator p) (i p))

/-- The ordered thermal Wick theorem for a physical free Gibbs state and site fields, including
equal-time fields in their specified order. -/
theorem free_trace_wick (hh : h.IsHermitian) (β : ℝ) (i : ℕ → Fin M) (t : ℕ → ℝ)
    (n : ℕ) (w : List ℕ) (len : w.length = 2 * n) :
    trace (gibbs (oneBody h) β * word (field h i t) w) =
      diagramSum (kernel hh β i t) (pairings n w) := by
  apply trace_word_eq_diagramSum _ (trace_gibbs (oneBody_isHermitian hh) β) _
    (fun p => splitField hh β (creator p) (i p) (t p)) _ _ _ _ n w len
  · intro p; exact site_gibbs_split hh β _ _ _
  · intro p q; exact site_split_car hh β _ _ _ _ _ _
  · intro p q he; simp [kernel, contraction, he]

/-- The Wick sum on an induced subword is the trace with precisely those vertices retained. -/
theorem free_trace_wick_subword (hh : h.IsHermitian) (β : ℝ) (i : ℕ → Fin M) (t : ℕ → ℝ)
    (w nodes : List ℕ) (len : Even (w.filter fun p => nodes.contains (vertex p)).length) :
    diagramSum (kernel hh β i t) (onVertices w nodes) =
      trace (gibbs (oneBody h) β * word (field h i t)
        (w.filter fun p => nodes.contains (vertex p))) :=
  (free_trace_wick hh β i t _ _ (by obtain ⟨k, hk⟩ := len; omega)).symm

end QM.Green.Wick
