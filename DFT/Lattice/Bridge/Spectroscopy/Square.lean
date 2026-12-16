/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.TDDFT.Counterexample
import DFT.Lattice.HK.SquareWall
import QM.Finite.Spectroscopy.Moments

/-!
# The hidden field in the square's linear response

The zero of energy is the common eigenvalue 3/2. All identities hold for
the same prepared state, regardless of crossings with other levels.

## Main results

* `stationary` annihilates the normalized pure state at every field.
* `site_moments` determines the first three odd moments.
* `fifth` evaluates the first field-sensitive response derivative.
-/

namespace DFT.Lattice.Bridge.Square.Spectroscopy

open DFT.Lattice.HK DFT.Lattice.TDDFT QM.Finite QM.Finite.Spectroscopy Matrix

noncomputable section

abbrev Op := Matrix (Fin 6) (Fin 6) ℂ
abbrev Vec := Fin 6 → ℂ

def ket : Vec := fun i => (ψsq i : ℂ) / 5

def state : Op := vecMulVec ket ket

def site (i : Fin 4) : Op := diagonal fun j => (occ4 i j : ℂ)

def shifted (a : ℝ) : Op :=
  (hamN H0sq occ4 (vsq0 + a • wsq) - (3 / 2 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ)).map
    Complex.ofReal

lemma symmetric (a : ℝ) : (shifted a)ᵀ = shifted a := by
  have hh := hamN_isSymm H0sq_isSymm occ4 (vsq0 + a • wsq)
  rw [shifted, ← Matrix.transpose_map, transpose_sub, hh.eq, transpose_smul, transpose_one]

lemma hermitian (a : ℝ) : (shifted a).IsHermitian := by
  ext i j
  rw [conjTranspose_apply, show shifted a j i = shifted a i j from
    congrArg (fun M => M i j) (symmetric a)]
  simp [shifted]

lemma rows (a : ℝ) (x : Vec) : shifted a *ᵥ x =
    ![(5/2 + 2 * a) * x 0 - x 1 + x 4, -x 0 + 5/2 * x 1 - x 2 - x 3 + x 5,
      -x 1 + 4 * x 2 - x 4, -x 1 + x 3 - x 4,
      x 0 - x 2 - x 3 + 5/2 * x 4 - x 5, x 1 - x 4 + (5/2 - 2 * a) * x 5] := by
  funext i
  fin_cases i <;>
    norm_num [shifted, hamN, H0sq, occ4, vsq0, wsq, mulVec, dotProduct, Fin.sum_univ_succ,
      Matrix.one_apply] <;> ring

lemma normalized : stateᴴ = state ∧ trace state = 1 := by
  constructor
  · ext i j
    simp [state, vecMulVec_apply, ket, mul_comm]
  rw [state, trace_vecMulVec]
  norm_num [ket, ψsq, dotProduct, Fin.sum_univ_succ]

lemma eigen (a : ℝ) : shifted a *ᵥ ket = 0 := by
  rw [rows]
  funext i
  fin_cases i <;> norm_num [ket, ψsq]

theorem stationary (a : ℝ) : state * shifted a = 0 ∧ shifted a * state = 0 := by
  rw [state, vecMulVec_mul, mul_vecMulVec, ← mulVec_transpose, symmetric, eigen]
  constructor <;> ext <;> simp

lemma average (A : Op) : expect state A = ket ⬝ᵥ A *ᵥ ket := by
  rw [expect, state, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

lemma move (A : Op) (h : Aᵀ = A) (u v : Vec) :
    u ⬝ᵥ A *ᵥ v = (A *ᵥ u) ⬝ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose, h]

def seed : Vec := site 0 *ᵥ ket
def once : Vec := ![-2/5, 4/5, 2/5, -2/5, -1/5, 2/5]
def twice (a : ℝ) : Vec := ![(-10-4*a)/5, 14/5, 1, -1, -13/10, (10-4*a)/5]

lemma start : seed = ![0, 2/5, 1/5, 0, 0, 0] := by
  funext i
  rw [seed, site, mulVec_diagonal]
  fin_cases i <;> norm_num [occ4, ket, ψsq]

lemma first_step (a : ℝ) : shifted a *ᵥ seed = once := by
  rw [rows, start]
  funext i
  fin_cases i <;> norm_num [once]

lemma second_step (a : ℝ) : shifted a *ᵥ once = twice a := by
  rw [rows]
  funext i
  fin_cases i <;> norm_num [once, twice] <;> ring

lemma odd_form (a : ℝ) (n : ℕ) :
    moment (shifted a) state (site 0) (2 * n + 1) =
      let v := (shifted a ^ n) *ᵥ seed
      v ⬝ᵥ shifted a *ᵥ v := by
  have h : (shifted a ^ n)ᵀ = shifted a ^ n := by rw [transpose_pow, symmetric]
  have hs : (site 0)ᵀ = site 0 := diagonal_transpose _
  rw [moment, average, ← mulVec_mulVec, ← mulVec_mulVec, move _ hs,
    show 2 * n + 1 = n + (1 + n) by omega, pow_add, pow_add, pow_one, ← mulVec_mulVec,
    ← mulVec_mulVec, move _ h]
  rfl

theorem site_moments (a : ℝ) :
    moment (shifted a) state (site 0) 1 = 2/5 ∧
    moment (shifted a) state (site 0) 3 = 49/10 ∧
    moment (shifted a) state (site 0) 5 = 653/8 + 16 * (a : ℂ)^2 := by
  have h0 := odd_form a 0
  have h1 := odd_form a 1
  have h2 := odd_form a 2
  norm_num only [pow_zero, pow_one, pow_two (shifted a), one_mulVec, ← mulVec_mulVec,
    first_step, second_step] at h0 h1 h2
  refine ⟨h0.trans ?_, h1.trans ?_, h2.trans ?_⟩
  · norm_num [start, once, dotProduct, Fin.sum_univ_succ]
  · norm_num [once, twice, dotProduct, Fin.sum_univ_succ]
    ring
  · rw [rows]
    simp [twice, dotProduct, Fin.sum_univ_succ]
    ring

theorem fifth (a : ℝ) :
    iteratedDeriv 5 (signal (shifted a) state (site 0) (site 0)) 0 =
      -2 * (653/8 + 16 * (a : ℂ)^2) := by
  have h := odd_derivative (stationary a).1 (stationary a).2 (site 0) 2
  norm_num at h
  rw [h, (site_moments a).2.2, neg_mul]

theorem fifth_iff (a b : ℝ) :
    iteratedDeriv 5 (signal (shifted a) state (site 0) (site 0)) 0 =
      iteratedDeriv 5 (signal (shifted b) state (site 0) (site 0)) 0 ↔ |a| = |b| := by
  rw [fifth, fifth, mul_right_inj' (by norm_num : (-2 : ℂ) ≠ 0), add_right_inj,
    mul_right_inj' (by norm_num : (16 : ℂ) ≠ 0), ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    Complex.ofReal_inj, sq_eq_sq_iff_abs_eq_abs]

end

end DFT.Lattice.Bridge.Square.Spectroscopy
