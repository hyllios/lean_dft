/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.RDMFT.Coleman
import QM.Finite.SpinDensity

/-!
# Local charge and magnetization of a fermion ensemble

Each site has two spin modes. The local matrix is indexed by the annihilated
spin first, so it is a principal block of the transpose of `rdm1Ens`.

## Main results

* `spin_pauli` tests both the electron and the hole matrix.
* `local_spin_ensemble` proves sufficiency at fixed total particle number.
-/

namespace DFT.Lattice.RDMFT

open Matrix QM.ManyBody QM.Finite.SpinDensity
open scoped ComplexOrder MatrixOrder

private lemma spin_det (n x y z : ℝ) :
    (spinDensity n x y z).det.re = (n^2 - (x^2 + y^2 + z^2)) / 4 := by
  simp [spinDensity, det_fin_two, Complex.mul_re]
  ring

theorem spin_positive (n x y z : ℝ) :
    (spinDensity n x y z).PosSemidef ↔ √(x^2 + y^2 + z^2) ≤ n := by
  have hh := spinDensity_isHermitian n x y z
  have hs := congrArg Complex.re hh.trace_eq_sum_eigenvalues
  rw [trace_spinDensity, Fin.sum_univ_two] at hs
  have hp := congrArg Complex.re hh.det_eq_prod_eigenvalues
  rw [spin_det, Fin.prod_univ_two] at hp
  change n = ((hh.eigenvalues 0 : ℂ) + (hh.eigenvalues 1 : ℂ)).re at hs
  change _ = ((hh.eigenvalues 0 : ℂ) * (hh.eigenvalues 1 : ℂ)).re at hp
  simp only [Complex.ofReal_re, Complex.add_re, ← Complex.ofReal_mul] at hs hp
  rw [hh.posSemidef_iff_eigenvalues_nonneg, Real.sqrt_le_iff]
  constructor
  · intro h
    constructor
    · rw [hs]; exact add_nonneg (h 0) (h 1)
    · linarith [mul_nonneg (h 0) (h 1)]
  rintro ⟨hn, hr⟩ i
  have h : 0 ≤ hh.eigenvalues 0 * hh.eigenvalues 1 := by linarith
  fin_cases i
  · change 0 ≤ hh.eigenvalues 0
    by_contra! h0
    exact (not_lt.mpr h) (mul_neg_of_neg_of_pos h0 (by linarith))
  · change 0 ≤ hh.eigenvalues 1
    by_contra! h1
    exact (not_lt.mpr h) (mul_neg_of_pos_of_neg (by linarith) h1)

theorem spin_pauli (n x y z : ℝ) :
    (spinDensity n x y z).PosSemidef ∧ (1 - spinDensity n x y z).PosSemidef ↔
    √(x^2 + y^2 + z^2) ≤ min n (2 - n) := by
  have he : 1 - spinDensity n x y z = spinDensity (2 - n) (-x) (-y) (-z) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spinDensity] <;> ring
  rw [he, spin_positive, spin_positive, le_min_iff, neg_sq, neg_sq, neg_sq]

variable {M N : ℕ}

private lemma direct_sum (R : Fin M → SpinMatrix) (h : ∀ i, (R i).PosSemidef) :
    (blockDiagonal R).PosSemidef := by
  let S := fun i => CFC.sqrt (R i)
  have he (i : Fin M) : (S i)ᴴ * S i = R i := by
    have hh : (S i).IsHermitian := (CFC.sqrt_nonneg (R i)).posSemidef.isHermitian
    rw [hh.eq]
    exact CFC.sqrt_mul_sqrt_self _ (h i).nonneg
  have hs := posSemidef_conjTranspose_mul_self (blockDiagonal S)
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul] at hs
  simpa only [he] using hs

private lemma restrict_holes {m : Type} [DecidableEq m] (G : Matrix m m ℂ)
    (e : Fin 2 → m) (h : Function.Injective e) :
    (1 - G).submatrix e e = 1 - G.submatrix e e := by
  simp only [submatrix_sub, Pi.sub_apply, submatrix_one e h]

private lemma blocks_trace (G : Matrix (Fin 2 × Fin M) (Fin 2 × Fin M) ℂ) :
    G.trace = ∑ i : Fin M, (G.submatrix (fun j => (j,i)) (fun j => (j,i))).trace := by
  simp [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm (γ := Fin 2)]

theorem local_spin_ensemble (e : (Fin 2 × Fin M) ≃ Fin (2*M)) (n x y z : Fin M → ℝ) :
    (∃ (k : ℕ) (w : Fin k → ℝ) (Ψ : Fin k → Fock (2*M)), IsNEnsemble N w Ψ ∧
      ∀ i, (rdm1Ens w Ψ)ᵀ.submatrix (fun j => e (j,i)) (fun j => e (j,i)) =
        spinDensity (n i) (x i) (y i) (z i)) ↔
    (∑ i, n i) = N ∧ ∀ i, √(x i ^ 2 + y i ^ 2 + z i ^ 2) ≤ min (n i) (2 - n i) := by
  let R := fun i => spinDensity (n i) (x i) (y i) (z i)
  constructor
  · rintro ⟨k,w,Ψ,hE,hR⟩
    constructor
    · have h := blocks_trace ((rdm1Ens w Ψ)ᵀ.submatrix e e)
      rw [trace_submatrix, trace_transpose, trace_rdm1Ens hE] at h
      simp only [submatrix_submatrix, Function.comp_def, hR, trace_spinDensity] at h
      exact_mod_cast h.symm
    intro i
    rw [← spin_pauli, ← hR i]
    refine ⟨(rdm1Ens_posSemidef hE.1 Ψ).transpose.submatrix _, ?_⟩
    have hp := (one_sub_rdm1Ens_posSemidef hE).transpose
    rw [transpose_sub, transpose_one] at hp
    rw [← restrict_holes _ _ (fun j l h => (Prod.mk.inj (e.injective h)).1)]
    exact hp.submatrix _
  rintro ⟨hn, hs⟩
  have hr (i : Fin M) : (R i).PosSemidef ∧ (1 - R i).PosSemidef :=
    (spin_pauli ..).mpr (hs i)
  let G := (blockDiagonal R).submatrix e.symm e.symm
  have hp : G.PosSemidef := (direct_sum R (fun i => (hr i).1)).submatrix _
  have hh : (1 - G).PosSemidef := by
    have h := (direct_sum (1 - R) (fun i => (hr i).2)).submatrix e.symm
    rw [blockDiagonal_sub, blockDiagonal_one] at h
    simpa only [submatrix_sub, Pi.sub_apply, submatrix_one_equiv] using h
  have ht : G.trace = N := by
    unfold G
    rw [trace_submatrix, trace_blockDiagonal]
    simp only [R, trace_spinDensity, ← Complex.ofReal_sum, hn, Complex.ofReal_natCast]
  obtain ⟨k,w,Ψ,hE,hG⟩ := (coleman (N := N) Gᵀ).mpr
    ⟨hp.transpose.isHermitian, hp.transpose, by simpa using hh.transpose, by simpa using ht⟩
  refine ⟨k,w,Ψ,hE,fun i => ?_⟩
  rw [hG, transpose_transpose]
  ext j l
  simp [G, R]

end DFT.Lattice.RDMFT
