/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Lattice.SpinExchange
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# The antiferromagnetic spin-half Hamiltonian

For spin one-half, the bond operator is half the exchange permutation minus one quarter
of the identity. Its diagonal is +1/4 on parallel spins and -1/4 on antiparallel spins,
and only antiparallel spins can hop. Each undirected edge is counted from its endpoint
on the first sublattice.

## Main results

* `heisenberg_isSymm` proves symmetry in each magnetization sector.
* `marshall_offdiag` and `marshall_bond_neg` give the signs of the transformed matrix entries.
-/

namespace QM.ManyBody

open Finset Matrix Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

/-- Spin-one-half exchange in the Ising basis on one bond, including its diagonal part. -/
noncomputable def spinHalfBond (x y : V) : Matrix (SpinSector V r) (SpinSector V r) ℝ :=
  fun s t => (if t = swap x y • s then 1 / 2 else 0) - (if s = t then 1 / 4 else 0)

private lemma swap_twice (x y : V) (s : SpinSector V r) : swap x y • (swap x y • s) = s := by
  rw [← mul_smul, Equiv.swap_mul_self, one_smul]

private lemma bond_symm (x y : V) : (spinHalfBond (r := r) x y).IsSymm := by
  ext s t
  have he : s = swap x y • t ↔ t = swap x y • s := by
    constructor <;> rintro rfl <;> exact (swap_twice _ _ _).symm
  simp only [transpose_apply, spinHalfBond, he, (eq_comm : t = s ↔ s = t)]

/-- Edges oriented from the first sublattice so that each bond appears once. -/
noncomputable def spinBonds (G : SimpleGraph V) (A : Finset V) : Finset (V × V) := by
  classical
  exact univ.filter (fun p => p.1 ∈ A ∧ G.Adj p.1 p.2)

/-- The weighted Heisenberg Hamiltonian restricted to configurations with `r` down spins. -/
noncomputable def heisenberg (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) (r : ℕ) :
    Matrix (SpinSector V r) (SpinSector V r) ℝ := fun s t =>
  ∑ p ∈ spinBonds G A, J p.1 p.2 * spinHalfBond p.1 p.2 s t

theorem heisenberg_isSymm (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) :
    (heisenberg G A J r).IsSymm := by
  ext s t
  unfold heisenberg
  apply Finset.sum_congr rfl
  intro p _
  rw [(bond_symm p.1 p.2).apply s t]

variable {G : SimpleGraph V} {A : Finset V} {J : V → V → ℝ}

private lemma bond_pos {s t : SpinSector V r} (hst : s ≠ t)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) {p : V × V} (hp : p ∈ spinBonds G A)
    (ht : t = swap p.1 p.2 • s) : 0 < heisenberg G A J r s t := by
  classical
  have positive (q : V × V) (hq : q ∈ spinBonds G A) : 0 < J q.1 q.2 :=
    hJ _ _ ((Finset.mem_filter.mp hq).2.2)
  apply Finset.sum_pos'
  · intro q hq
    apply mul_nonneg (positive q hq).le
    simp [spinHalfBond, hst]
    split <;> norm_num
  · exact ⟨p, hp, mul_pos (positive p hp) (by simp only [spinHalfBond, if_neg hst, if_pos ht, sub_zero]; norm_num)⟩

/-- All off-diagonal entries are nonpositive after changing the basis by the Marshall sign. -/
theorem marshall_offdiag (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (s t : SpinSector V r) (hst : s ≠ t) :
    marshallSign A s * heisenberg G A J r s t * marshallSign A t ≤ 0 := by
  classical
  by_cases had : ∃ p ∈ spinBonds G A, t = swap p.1 p.2 • s
  · obtain ⟨p, hp, ht⟩ := had
    have hb := (Finset.mem_filter.mp hp).2
    have hflip : marshallSign A t = -marshallSign A s := by
      rw [ht]
      exact marshallSign_swap A hb.1 ((hAB _ _ hb.2).mp hb.1) s (ht ▸ hst.symm)
    have hpos := bond_pos hst hJ hp ht
    rw [hflip]
    nlinarith only [hpos, congrArg (· * heisenberg G A J r s t) (marshallSign_sq A s)]
  · have hn : heisenberg G A J r s t = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hh : t ≠ swap p.1 p.2 • s := fun h => had ⟨p, hp, h⟩
      simp [spinHalfBond, hst, hh]
    simp [hn]

/-- A nearest-neighbour exchange that changes the configuration has strictly negative
matrix element in the sign-changed basis. -/
theorem marshall_bond_neg (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) {x y : V} (hxy : G.Adj x y)
    (s : SpinSector V r) (hmove : swap x y • s ≠ s) :
    let t := swap x y • s
    marshallSign A s * heisenberg G A J r s t * marshallSign A t < 0 := by
  classical
  let t := swap x y • s
  have oriented : ∃ p ∈ spinBonds G A, t = swap p.1 p.2 • s := by
    by_cases hx : x ∈ A
    · exact ⟨(x,y), by simp [spinBonds, hx, hxy], rfl⟩
    · have hy : y ∈ A := (hAB y x hxy.symm).mpr hx
      exact ⟨(y,x), by simp [spinBonds, hy, hxy.symm], by simp [t, swap_comm y x]⟩
  obtain ⟨p, hp, ht⟩ := oriented
  have hb := (Finset.mem_filter.mp hp).2
  have hpos := bond_pos (A := A) (s := s) (t := t) hmove.symm hJ hp ht
  have hflip : marshallSign A t = -marshallSign A s := by
    rw [ht]
    exact marshallSign_swap A hb.1 ((hAB _ _ hb.2).mp hb.1) s (ht ▸ hmove)
  change marshallSign A s * heisenberg G A J r s t * marshallSign A t < 0
  rw [hflip]
  nlinarith only [hpos, congrArg (· * heisenberg G A J r s t) (marshallSign_sq A s)]

end QM.ManyBody
