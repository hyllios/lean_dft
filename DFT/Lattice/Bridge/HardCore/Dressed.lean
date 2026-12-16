/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HardCore.StrongCoupling

/-!
# An exact two-state Hamiltonian for the dressed pair

The dressed left and right states are the sum and difference of the
two low singlets divided by the square root of two. The middle bare
singlet coordinate counts configurations with one electron on each site.

## Main results

* `Attractive.leaves` shows why the bare subspace fails.
* `Attractive.effective` gives the exact pair Hamiltonian on the dressed states.
* `Attractive.leakage` bounds the broken-pair probability uniformly.
-/

namespace DFT.Lattice.Bridge.HardCore
namespace Attractive

noncomputable section
open Real Matrix Ensemble.Dimer HubbardDimer

abbrev PairKet := Fin 2 → ℂ

def evenPart (v : PairKet) := (halfRoot : ℂ) * (v 0 + v 1)
def oddPart (v : PairKet) := (halfRoot : ℂ) * (v 0 - v 1)

def pairH (t V : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let j := (hopping t V : ℂ)
  !![-V-j,-j; -j,-V-j]

variable {t V : ℝ}

def dress (ht : 0 < t) (V : ℝ) (v : PairKet) : EuclideanSpace ℂ (Fin 3) :=
  evenPart v • symBasis ht (-V) 0 + oddPart v • symBasis ht (-V) 1

theorem leaves (ht : 0 < t) (V : ℝ) : (symH t (-V) *ᵥ ![1,0,0]) 1 ≠ 0 := by
  simp [symH, ht.ne']

lemma parts (v : PairKet) :
    Complex.normSq (evenPart v) + Complex.normSq (oddPart v) =
      Complex.normSq (v 0) + Complex.normSq (v 1) := by
  have he : Complex.normSq (halfRoot : ℂ) = 1/2 := by
    rw [Complex.normSq_ofReal, ← sq, halfRoot_sq]
  rw [evenPart, oddPart, map_mul, map_mul, he, Complex.normSq_add, Complex.normSq_sub]
  ring

theorem norm_sq (ht : 0 < t) (V : ℝ) (v : PairKet) :
    ‖dress ht V v‖^2 = Complex.normSq (v 0) + Complex.normSq (v 1) := by
  rw [← parts]
  have he := orthonormal_iff_ite.mp (symBasis ht (-V)).orthonormal
  have hp : inner ℂ (dress ht V v) (dress ht V v) =
      ((Complex.normSq (evenPart v) + Complex.normSq (oddPart v) : ℝ) : ℂ) := by
    unfold dress
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, he]
    norm_num [Complex.normSq_eq_conj_mul_self, mul_comm]
  rw [inner_self_eq_norm_sq_to_K] at hp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact hp

theorem effective (ht : 0 < t) (hV : 0 < V) (v : PairKet) :
    symH t (-V) *ᵥ (dress ht V v).ofLp = (dress ht V (pairH t V *ᵥ v)).ofLp := by
  obtain ⟨_,h₀,h₁,_⟩ := levels ht hV
  simp only [dress, WithLp.ofLp_add, WithLp.ofLp_smul, mulVec_add, mulVec_smul,
    sym_eigen, smul_smul, h₀, h₁]
  congr 2 <;> simp [evenPart, oddPart, pairH, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem leakage (ht : 0 < t) (hV : 0 < V) (v : PairKet)
    (hv : Complex.normSq (v 0) + Complex.normSq (v 1) = 1) :
    Complex.normSq (dress ht V v 1) ≤ broken t V ∧
    Complex.normSq (symBasis ht (-V) 0 1) = broken t V := by
  have h₀ : Complex.normSq (symBasis ht (-V) 0 1) = broken t V := by
    rw [symBasis_eq]
    change Complex.normSq (covAmp t (-V) : ℂ) = _
    rw [Complex.normSq_ofReal, ← sq, (broken_bound ht hV).1]
  have h₁ : symBasis ht (-V) 1 1 = 0 := by rw [symBasis_eq]; simp [symVec, parityRows]
  have he : Complex.normSq (evenPart v) ≤ 1 := by
    linarith [parts v, Complex.normSq_nonneg (oddPart v)]
  refine ⟨?_,h₀⟩
  simp only [dress, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h₁, mul_zero, add_zero,
    map_mul]
  rw [← h₀]
  exact mul_le_of_le_one_left (Complex.normSq_nonneg _) he

end
end Attractive

end DFT.Lattice.Bridge.HardCore
