/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Algebra.MvPolynomial.Harmonic

/-!
# Orthogonal changes of variables for harmonic polynomials

## Main results

* `MvPolynomial.linearSubst_mem_harmonicSubmodule` proves that a linear substitution whose
  rows have identity Gram matrix preserves harmonic homogeneous polynomials of each degree.
-/

namespace MvPolynomial

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- Pull a polynomial back by the linear substitution with coefficient matrix `A`. -/
noncomputable def linearSubst (A : ι → ι → R) :
    MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
  aeval fun i => ∑ j, C (A i j) * X j

private lemma pderiv_linearSubst (A : ι → ι → R) (p : MvPolynomial ι R) (j : ι) :
    pderiv j (linearSubst A p) = ∑ i, C (A i j) * linearSubst A (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [linearSubst]
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    have hX : pderiv j (linearSubst A (X k)) = C (A k j) := by
      simp [linearSubst, Derivation.leibniz, pderiv_X, Pi.single_apply, mul_ite, smul_eq_mul]
    rw [map_mul, Derivation.leibniz, hX, hp]
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, apply_ite (linearSubst A), smul_eq_mul,
      mul_add, mul_ite, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm, mul_comm]

/-- Orthogonal linear substitutions preserve homogeneous harmonic polynomials. -/
theorem linearSubst_mem_harmonicSubmodule [DecidableEq ι] (A : ι → ι → R)
    (hA : ∀ i k, ∑ j, A i j * A k j = if i = k then 1 else 0)
    {l : ℕ} {p : MvPolynomial ι R} (hp : p ∈ harmonicSubmodule ι R l) :
    linearSubst A p ∈ harmonicSubmodule ι R l := by
  obtain ⟨hd, hh⟩ := mem_harmonicSubmodule.mp hp
  refine mem_harmonicSubmodule.mpr ⟨?_, ?_⟩
  · have hrow (i : ι) : (∑ j, C (A i j) * X j : MvPolynomial ι R).IsHomogeneous 1 := by
      apply (mem_homogeneousSubmodule _ _).mp
      exact Submodule.sum_mem _ fun j _ => (mem_homogeneousSubmodule _ _).mpr
        ((isHomogeneous_X R j).C_mul _)
    simpa [linearSubst] using hd.aeval _ hrow
  · have term (j : ι) :
        pderiv j (pderiv j (linearSubst A p)) =
          ∑ i, ∑ k, C (A i j * A k j) * linearSubst A (pderiv k (pderiv i p)) := by
      rw [pderiv_linearSubst, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [Derivation.leibniz, smul_eq_mul, pderiv_linearSubst, Finset.mul_sum, mul_assoc]
    rw [laplacian_apply, Finset.sum_congr rfl (fun j _ => term j), Finset.sum_comm]
    have row (i : ι) :
        (∑ j, ∑ k, C (A i j * A k j) * linearSubst A (pderiv k (pderiv i p))) =
        linearSubst A (pderiv i (pderiv i p)) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← map_sum, hA]
      simp [apply_ite C, ite_mul]
    simp_rw [row]
    rw [← map_sum, ← laplacian_apply, hh, map_zero]

end MvPolynomial
