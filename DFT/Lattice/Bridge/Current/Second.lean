/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Current.Reversal

/-!
# The second solution as a single linear-response test

Compare any other valid branch to the sign reversal at a
weakest edge. The two matrices must agree even before we
know that the sign reversal is stable.

## Main results

* `second_iff` characterizes the existence of another reduced Hamiltonian.
-/

namespace DFT.Lattice.Bridge.Current

noncomputable section
open Matrix
open scoped ComplexConjugate

namespace Ring

variable {n : ℕ} {K G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}

variable {p : Fin (n + 1)} {A J : Fin (n + 1) → ℝ}
    (hn : 2 ≤ n) (hk : Fits K A J) (hp : ∀ i, A p ≤ A i)
include hn hk hp

lemma alternative (hg : Fits G A J) (hne : G ≠ K) : G = reverse K p := by
  apply determined_by_edges (G := reverse K p) hg (subtract_hermitian hk.1.1 _ _ _)
    (subtract_zero hk.1 _ _ _) (reverse_sparse hk.2.1 p)
  · intro i
    rw [reverse_im, (hk.2.2 i).2]
  intro i
  rw [reverse_sign hn]
  split_ifs with he
  · subst i
    have hh : realBond G p = realBond K p ∨ realBond G p = -realBond K p :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by
        rw [← sq_abs, (hg.2.2 p).1, ← (hk.2.2 p).1, sq_abs])
    exact hh.resolve_left fun he => hne (fixed_sign hn hg hk hp he)
  exact (forced hn hg (hp i) (Ne.symm he)).trans (forced hn hk (hp i) (Ne.symm he)).symm

theorem second_iff {x : Fin (n + 1) → ℂ} (ha : 0 < realBond K p)
    (hx : K *ᵥ x = source p (finRotate _ p)) :
    (∃ G, Fits G A J ∧ G ≠ K) ↔ 2 * realBond K p * form K x < 1 := by
  have hh : Valid (reverse K p) ↔ 2 * realBond K p * form K x < 1 :=
    stability hk.1 (step_ne hn p) hx (by positivity)
  rw [← hh]
  constructor
  · rintro ⟨G,hg,hne⟩
    rw [← alternative hn hk hp hg hne]
    exact hg.1
  intro hv
  refine ⟨reverse K p, reverse_fits hn hk hv, ?_⟩
  intro he
  have hd := reverse_sign hn K p p
  rw [he, ite_eq_left rfl] at hd
  linarith

end Ring

end

end DFT.Lattice.Bridge.Current
