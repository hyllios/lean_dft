/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Lattice.Basic.SingleParticle
import ForMathlib.LinearAlgebra.Matrix.Jacobi
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Nodes on the open chain

For `t > 0` the single-particle Hamiltonian `H(v) = diag v − t A` of the open chain of `n` sites
(`SimpleGraph.pathGraph n`) is a Jacobi matrix. Hence (`Matrix.IsJacobi`) its eigenvalues are
simple, the ground state is strictly positive, and the eigenvector of the `k`-th eigenvalue has
exactly `k` sign changes.

## Main results

* `DFT.Lattice.isJacobi_ham_pathGraph`.
-/

open QM.Finite

namespace DFT.Lattice

open Matrix

/-- For `t > 0` the open-chain Hamiltonian `diag v − t A` is a Jacobi matrix. -/
theorem isJacobi_ham_pathGraph {n : ℕ} {t : ℝ} (ht : 0 < t) (v : Fin n → ℝ) :
    (ham (SimpleGraph.pathGraph n) t v).IsJacobi where
  isSymm := ham_isSymm _ t v
  tridiagonal i j h := by
    have hij : i ≠ j := fun e => by subst e; omega
    unfold ham
    rw [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_ne _ hij,
      SimpleGraph.adjMatrix_apply, ite_eq_right (by rw [SimpleGraph.pathGraph_adj]; omega)]
    simp
  superdiag_neg i j h := by
    have hij : i ≠ j := fun e => by subst e; omega
    unfold ham
    rw [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_ne _ hij,
      SimpleGraph.adjMatrix_apply, ite_eq_left (by rw [SimpleGraph.pathGraph_adj]; omega)]
    simpa using ht

end DFT.Lattice
