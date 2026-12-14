/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Identification

/-!
# Rotation bound for the free XXZ Gibbs trace

## Main results

* Identification of the longitudinal Gibbs expectation at each site.
* The rotation bound controls the spatial average in the free box.
-/
namespace QM.ManyBody.XXZ.Half
open QM.ManyBody.Ising QM.ManyBody.MerminWagner Matrix Finset QM.Finite NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section
variable {N : ℕ}

private lemma scalar (A : Matrix (Basis N) (Basis N) ℝ) (t : ℝ) :
    liftC (t • A) = (t : ℂ) • liftC A := by
  ext i j
  change ((t * A i j : ℝ) : ℂ) = (t : ℂ) * (A i j : ℂ)
  exact Complex.ofReal_mul _ _

private lemma tr (A : Matrix (Basis N) (Basis N) ℝ) :
    trace (liftC A) = ((trace A : ℝ) : ℂ) := by
  change (∑ i, (A i i : ℂ)) = ((∑ i, A i i : ℝ) : ℂ)
  simp

private lemma site (x : Vertex N) :
    (spins N).Z x = liftC (longitudinalSpin N x.val) := by
  ext i j
  change half (Z x) i j = ((longitudinalSpin N x.val i j : ℝ) : ℂ)
  by_cases h : i = j
  · subst j; by_cases hx : x.val ∈ i.val <;> norm_num [half, Z, sign, hx, longitudinalSpin]
  · simp [half, Z, h, longitudinalSpin]

theorem measurement (x : Vertex N) (Δ h β : ℝ) :
    QM.Finite.expect (gibbs (hamiltonian (spins N) J Δ h) β) ((spins N).Z x) =
      let E := exp ((-β) • freeHamiltonian N Δ h)
      ((trace (longitudinalSpin N x.val * E) / trace E : ℝ) : ℂ) := by
  let c := Real.exp (-(-β * shiftEnergy N Δ))
  let E := exp ((-β) • freeHamiltonian N Δ h)
  have he : boltzmann (hamiltonian (spins N) J Δ h) β = (c : ℂ) • liftC E := by
    rw [boltzmann_eq_exp (hermitian _ _ _ _), identify, ← scalar, ← exp_lift]
    exact (congrArg liftC (HeatTrace.heat_shift (freeHamiltonian N Δ h)
      (shiftEnergy N Δ) (-β))).trans (scalar E c)
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  simp only [QM.Finite.expect, gibbs, partitionFn, he, site, Matrix.smul_mul, trace_smul,
    smul_eq_mul, tr, ← map_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [trace_mul_comm]
  rw [div_eq_mul_inv, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hc, one_mul, mul_comm]

lemma average_le (N : ℕ) (Δ h β m : ℝ)
    (hu : ∀ x : Vertex N, localMoment (spins N) J Δ h β x ≤ m) :
    |freeMoment N β Δ h| ≤ m := by
  rw [freeMoment_eq, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Ising.box N).card)]
  apply (div_le_iff₀ (by rw [sites]; positivity : 0 < ((Ising.box N).card : ℝ))).mpr
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro p hp
  have ht := hu ⟨p, hp⟩
  rw [localMoment, measurement] at ht
  simp only [Complex.norm_real, Real.norm_eq_abs] at ht
  exact ht

end
end QM.ManyBody.XXZ.Half
