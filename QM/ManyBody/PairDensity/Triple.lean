/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.PairDensity.Diagonal

/-!
# Diagonal three-index conditions on the Fock space

## Main results

* `triple` is the diagonal T1 inequality on any three distinct modes.
* `triple_ensemble` gives the same inequality for an arbitrary fixed-number mixture.
-/

namespace QM.ManyBody.PairDensity
noncomputable section
open Matrix Finset

variable {m : ℕ}

abbrev First (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
abbrev Second (m : ℕ) := Matrix (Pair m) (Pair m) ℂ

def prob (D : Second m) (i j : Fin m) := (D (i,j) (i,j)).re

def three (D : Second m) (i j k : Fin m) := prob D i j + prob D i k + prob D j k

def slack (γ : First m) (D : Second m) (i j k : Fin m) :=
  1 + three D i j k - ((γ i i).re + (γ j j).re + (γ k k).re)

lemma pair_prob (Ψ : Fock m) {i j : Fin m} (h : i ≠ j) :
    prob (rdm2 Ψ) i j = ∑ s, if i ∈ s ∧ j ∈ s then ‖Ψ s‖ ^ 2 else 0 := by
  have he : cre i * (cre j * (ann j * ann i)) = num i * num j := by
    rw [← mul_assoc (cre j), ← show num j = cre j * ann j from rfl, num_mul_ann]
    simp only [Ne.symm h, ite_false, sub_zero, ← mul_assoc]
    rfl
  change (inner ℂ Ψ (WithLp.toLp 2 (cre i *ᵥ (cre j *ᵥ
    (ann j *ᵥ (ann i *ᵥ Ψ.ofLp)))))).re = _
  rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul_assoc (cre i * cre j), mul_assoc, he, ← mulVec_mulVec,
    PiLp.inner_apply, Complex.re_sum]
  refine sum_congr rfl fun s _ => ?_
  change (inner ℂ (Ψ s) ((num i *ᵥ (num j *ᵥ Ψ.ofLp)) s)).re = _
  rw [num_mulVec, num_mulVec]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [hi, hj, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

theorem triple {Ψ : Fock m} (h : ‖Ψ‖ = 1) {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 ≤ slack (rdm1 Ψ) (rdm2 Ψ) i j k := by
  have ht : (1 : ℝ) = ∑ s, ‖Ψ s‖ ^ 2 := by rw [← EuclideanSpace.norm_sq_eq, h, one_pow]
  unfold slack three
  rw [pair_prob Ψ hij, pair_prob Ψ hik, pair_prob Ψ hjk, rdm1_diag_re, rdm1_diag_re,
    rdm1_diag_re, ht]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_nonneg
  intro s _
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> by_cases hk : k ∈ s <;>
    simp [hi, hj, hk]

theorem triple_ensemble {ι : Type*} [Fintype ι] {N : ℕ} {w : ι → ℝ} {Ψ : ι → Fock m}
    (h : IsNEnsemble N w Ψ) {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 ≤ slack (rdm1Ens w Ψ) (rdm2Ens w Ψ) i j k := by
  have hs : slack (rdm1Ens w Ψ) (rdm2Ens w Ψ) i j k =
      ∑ a, w a * slack (rdm1 (Ψ a)) (rdm2 (Ψ a)) i j k := by
    simp only [slack, three, prob, rdm1Ens, rdm2Ens, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, mul_sub, mul_add, mul_one, sum_sub_distrib, sum_add_distrib, h.2.1]
  rw [hs]
  exact sum_nonneg fun a _ => mul_nonneg (h.1 a) (triple (h.2.2 a).1 hij hik hjk)

/-- The diagonal T2 test counts 110 and 001 on three distinct modes. -/
def moveSlack (γ : First m) (D : Second m) (i j k : Fin m) :=
  prob D i j + (γ k k).re - prob D i k - prob D j k

theorem diagonal_T2 {Ψ : Fock m} {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 ≤ moveSlack (rdm1 Ψ) (rdm2 Ψ) i j k := by
  unfold moveSlack
  rw [pair_prob Ψ hij, rdm1_diag_re, pair_prob Ψ hik, pair_prob Ψ hjk]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_nonneg
  intro s _
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> by_cases hk : k ∈ s <;>
    simp [hi, hj, hk]

end
end QM.ManyBody.PairDensity
