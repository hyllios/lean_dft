/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.PairDensity.Triple
import QM.ManyBody.ModeRotation

/-!
# Lower bounds for three fermions in two triples

## Main results

* `move_bound` tests the particle-hole condition on a group imbalance.
* `triple_bound` adds two diagonal T1 conditions.
* `physical_minimum` proves the exact energy in the full number sector.
-/

namespace QM.ManyBody.PairDensity
noncomputable section
open Matrix Finset
open scoped ComplexOrder

def price (D : Second 6) := three D 0 1 2 + three D 3 4 5

structure LinearData (γ : First 6) (D : Second 6) : Prop where
  trace : γ.trace = 3
  hermitian : γ.IsHermitian
  pairHermitian : D.IsHermitian
  swap : ∀ i j k l, D (j,i) (k,l) = -D (i,j) (k,l) ∧ D (i,j) (l,k) = -D (i,j) (k,l)
  contract : ∀ i j, ∑ k, D (i,k) (j,k) = 2 * γ i j

structure PQG (γ : First 6) (D : Second 6) : Prop extends LinearData γ D where
  particle : D.PosSemidef
  hole : (qMat γ D).PosSemidef
  move : (gMat γ D).PosSemidef

variable {γ : First 6} {D : Second 6}

lemma sum6 {R : Type*} [AddCommMonoid R] (f : Fin 6 → R) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ, add_assoc]

lemma trace_six (ht : γ.trace = 3) :
    (γ 0 0).re + (γ 1 1).re + (γ 2 2).re + (γ 3 3).re + (γ 4 4).re + (γ 5 5).re = 3 := by
  simpa [Matrix.trace, sum6] using congrArg Complex.re ht

def diff : Fin 6 → ℂ := ![1, 1, 1, -1, -1, -1]

lemma imbalance (A : First 6) (ha : A.PosSemidef)
    (ht : (∑ i, (A i i).re) = 3) (hs : (∑ i, ∑ j, (A i j).re) = 9) :
    3/4 ≤ (A 0 1).re + (A 0 2).re + (A 1 2).re +
      ((A 3 4).re + (A 3 5).re + (A 4 5).re) := by
  have sym (i j : Fin 6) : (A j i).re = (A i j).re := by
    simpa using congrArg Complex.re (ha.isHermitian.apply i j)
  have he := Complex.re_le_re (ha.dotProduct_mulVec_nonneg diff)
  simp only [Matrix.mulVec, dotProduct, sum6, Pi.star_apply] at he
  norm_num [diff] at he
  simp only [sum6] at ht hs
  linarith only [ht, hs, he, sym 0 1, sym 0 2, sym 1 2, sym 3 4, sym 3 5, sym 4 5]

theorem move_bound (h : LinearData γ D) (hg : (gMat γ D).PosSemidef) :
    3/4 ≤ price D := by
  let A := (gMat γ D).submatrix (fun i => (i,i)) (fun i => (i,i))
  have entry (i j : Fin 6) : A i j = (if i = j then γ i i else 0) + D (i,j) (i,j) := by
    change kd i j * γ i j - D (i,j) (j,i) = _
    rw [(h.swap i j i j).2, sub_neg_eq_add]
    by_cases hij : i = j <;> simp [kd, hij]
  have diag (i : Fin 6) : A i i = γ i i := by
    have hz : D (i,i) (i,i) = 0 := by
      have hh := (h.swap i i i i).2
      linear_combination hh / 2
    simp [entry, hz]
  have ht : ∑ i, (A i i).re = 3 := by
    simp only [diag, ← Complex.re_sum]
    simpa [Matrix.trace] using congrArg Complex.re h.trace
  have row (i : Fin 6) : ∑ j, (A i j).re = 3 * (A i i).re := by
    rw [diag, ← Complex.re_sum]
    simp only [entry, sum_add_distrib, h.contract]
    simp
    ring
  have hs : ∑ i, ∑ j, (A i j).re = 9 := by
    simp only [row, ← mul_sum, ht]
    norm_num
  have hh := imbalance A (hg.submatrix _) ht hs
  norm_num [entry, price, three, prob] at hh ⊢
  exact hh

theorem triple_bound (ht : γ.trace = 3)
    (ha : 0 ≤ slack γ D 0 1 2) (hb : 0 ≤ slack γ D 3 4 5) : 1 ≤ price D := by
  unfold slack at ha hb
  unfold price
  linarith [trace_six ht]

theorem ensemble_bound {ι : Type*} [Fintype ι] {w : ι → ℝ} {Ψ : ι → Fock 6}
    (h : IsNEnsemble 3 w Ψ) : 1 ≤ price (rdm2Ens w Ψ) :=
  triple_bound (by simpa using trace_rdm1Ens h)
    (triple_ensemble h (by decide) (by decide) (by decide))
    (triple_ensemble h (by decide) (by decide) (by decide))

def trial : Fock 6 := EuclideanSpace.single {0,1,3} 1

lemma trial_number : IsNState 3 trial :=
  isNState_single ({0,1,3} : Finset (Fin 6))

lemma trial_price : price (rdm2 trial) = 1 := by
  have he (i j : Fin 6) (h : i ≠ j) : prob (rdm2 trial) i j =
      if i ∈ ({0,1,3} : Finset (Fin 6)) ∧ j ∈ ({0,1,3} : Finset (Fin 6)) then 1 else 0 := by
    rw [pair_prob trial h, sum_eq_single ({0,1,3} : Finset (Fin 6))]
    · simp [trial]
    · intro s _ hs
      simp [trial, hs]
    · simp
  unfold price three
  rw [he 0 1 (by decide), he 0 2 (by decide), he 1 2 (by decide),
    he 3 4 (by decide), he 3 5 (by decide), he 4 5 (by decide)]
  norm_num

theorem physical_minimum :
    IsLeast {e | ∃ Ψ : Fock 6, IsNState 3 Ψ ∧ price (rdm2 Ψ) = e} 1 := by
  refine ⟨⟨trial, trial_number, trial_price⟩, ?_⟩
  rintro _ ⟨Ψ,h,rfl⟩
  exact triple_bound (by simpa using trace_rdm1 h)
    (triple h.1 (by decide) (by decide) (by decide))
    (triple h.1 (by decide) (by decide) (by decide))

end
end QM.ManyBody.PairDensity
